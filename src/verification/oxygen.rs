//! Domain and range contracts for the actual CNS table lookup/interpolation.
use super::float;
use crate::{
    Bar,
    oxygen::{CNS_LIMITS, cns_limit_minutes},
};

#[kani::proof]
#[kani::unwind(12)]
fn cns_limit_domain_and_range() {
    let pressure = float();
    let result = cns_limit_minutes(Bar::new(pressure));
    assert_eq!(result.is_some(), pressure.is_finite() && pressure >= 0.5);
    if let Some(limit) = result {
        let minutes = limit.get();
        assert!(minutes.is_finite() && (45.0..=720.0).contains(&minutes));
        if pressure <= 0.6 {
            assert_eq!(minutes, 720.0);
        }
        if pressure >= 1.6 {
            assert_eq!(minutes, 45.0);
        }
    }
    kani::cover!(pressure == 0.5, "CNS table threshold");
    kani::cover!(
        pressure > 0.6 && pressure < 1.6,
        "interpolated table interval"
    );
    kani::cover!(pressure == f64::MAX, "finite pressure beyond table");
    kani::cover!(
        pressure.is_subnormal(),
        "subnormal pressure below threshold"
    );
    kani::cover!(pressure.is_nan(), "NaN has no table limit");
}

/// Every table node returns its published limit exactly, so per-segment
/// monotonicity below composes across segments by transitivity at the nodes.
#[kani::proof]
#[kani::unwind(12)]
fn cns_limit_nodes_are_exact() {
    let index: usize = kani::any();
    kani::assume(index < CNS_LIMITS.len());
    let (pressure, minutes) = CNS_LIMITS[index];
    assert_eq!(
        cns_limit_minutes(Bar::new(pressure)).map(|limit| limit.get()),
        Some(minutes)
    );
    kani::cover!(index == 0, "first node");
    kani::cover!(index == CNS_LIMITS.len() - 1, "last node");
}

/// Within one table segment, a higher pressure never yields a longer limit.
/// Two symbolic divisions exceed the default 5-minute harness timeout.
/// Opt in with RUSTFLAGS="--cfg kani_expensive".
macro_rules! cns_segment_monotone {
    ($name:ident, $segment:expr) => {
        #[cfg(kani_expensive)]
        #[kani::proof]
        #[kani::unwind(12)]
        fn $name() {
            let low = CNS_LIMITS[$segment].0;
            let high = CNS_LIMITS[$segment + 1].0;
            let p = float();
            let q = float();
            kani::assume(low <= p && p <= q && q <= high);
            let at_p = cns_limit_minutes(Bar::new(p)).unwrap().get();
            let at_q = cns_limit_minutes(Bar::new(q)).unwrap().get();
            assert!(at_q <= at_p);
            kani::cover!(low < p && q < high && p < q, "interior pair");
            kani::cover!(p == low && q == high, "segment endpoints");
        }
    };
}

cns_segment_monotone!(cns_limit_monotone_segment_0, 0);
cns_segment_monotone!(cns_limit_monotone_segment_1, 1);
cns_segment_monotone!(cns_limit_monotone_segment_2, 2);
cns_segment_monotone!(cns_limit_monotone_segment_3, 3);
cns_segment_monotone!(cns_limit_monotone_segment_4, 4);
cns_segment_monotone!(cns_limit_monotone_segment_5, 5);
cns_segment_monotone!(cns_limit_monotone_segment_6, 6);
cns_segment_monotone!(cns_limit_monotone_segment_7, 7);
cns_segment_monotone!(cns_limit_monotone_segment_8, 8);
cns_segment_monotone!(cns_limit_monotone_segment_9, 9);

/// A depth change is charged to the oxygen clocks in a bounded number of
/// slices, whatever the two oxygen pressures are.
#[kani::proof]
fn oxygen_slices_are_bounded() {
    let from = float();
    let to = float();
    // Oxygen pressures are a fraction of a validated ambient pressure.
    kani::assume(from.is_finite() && to.is_finite());
    let slices = crate::model::oxygen_slices(Bar::new(from), Bar::new(to));
    assert!((1..=64).contains(&slices));
    if from == to {
        assert_eq!(slices, 1);
    }
    kani::cover!(slices == 1, "one slice");
    kani::cover!(slices == 64, "the cap");
    kani::cover!(slices > 1 && slices < 64, "in between");
    kani::cover!(from == f64::MAX && to == f64::MIN, "the widest range");
}

/// How a loop loads the tissues at any pressure: the open-circuit equivalent
/// is pure oxygen, the plain diluent, or the diluent's inert gas breathed at
/// the ambient pressure less the setpoint, and each only in its own band.
#[kani::proof]
fn loop_drive_has_three_regimes() {
    use crate::{Gas, Rebreather};
    let ccr = Rebreather::new(Bar::new(1.3), Gas::AIR).unwrap();
    let ambient = float();
    kani::assume(ambient.is_finite());
    let (shift, gas) = ccr.drive_at(ambient);
    let oxygen_only = 1.3 + Bar::WATER_VAPOUR.get();
    let diluent_only = 1.3 / 0.21 + Bar::WATER_VAPOUR.get();
    if ambient <= oxygen_only {
        assert!(shift == 0.0 && gas == Gas::OXYGEN);
    } else if ambient >= diluent_only {
        assert!(shift == 0.0 && gas == Gas::AIR);
    } else {
        // Inside the band the setpoint is held and no oxygen is inspired
        // beyond it: an oxygen-free mix at the pressure left over.
        assert!(shift == 1.3 && gas.o2() == 0.0 && gas.he() == 0.0);
        assert!(ambient - shift > Bar::WATER_VAPOUR.get());
    }
    kani::cover!(ambient <= oxygen_only, "oxygen");
    kani::cover!(ambient >= diluent_only, "diluent");
    kani::cover!(shift == 1.3, "setpoint held");
}

/// The limit the CNS clock runs against is positive and no longer than the
/// table's longest, at any pressure that has one.
///
/// Past the table the limit goes through `libm::pow` on a symbolic exponent,
/// and this exceeds the 15-minute harness timeout. Opt in with
/// RUSTFLAGS="--cfg kani_expensive". The integration tests check the same
/// bounds over a sweep of pressures.
#[cfg(kani_expensive)]
#[kani::proof]
#[kani::unwind(12)]
fn cns_clock_limit_is_positive_and_bounded() {
    let pressure = float();
    let limit = crate::oxygen::cns_clock_limit_minutes(Bar::new(pressure));
    assert_eq!(limit.is_some(), pressure.is_finite() && pressure >= 0.5);
    if let Some(limit) = limit {
        let minutes = limit.get();
        assert!(minutes >= 1.0 / 60.0 && minutes <= 720.0);
        if pressure <= 1.6 {
            assert!(minutes >= 45.0);
        }
    }
    kani::cover!(pressure > 1.6 && pressure < 2.0, "past the table");
    kani::cover!(pressure == f64::MAX, "far past the table");
    kani::cover!(pressure == 1.6, "the last node");
}
