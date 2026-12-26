//! Domain and range contracts for the CNS limits and the loop's regimes.
use crate::oxygen::{CNS_LIMITS, cns_clock_limit_minutes, cns_limit_minutes};
use crate::{Bar, Gas, Minutes, Rebreather};

const fn mbar(value: i64) -> Bar {
    Bar::from_millibar(value)
}

fn any_share(_: u64, _: u64) -> u64 {
    kani::any()
}

/// `2^power` for a power that is not positive: at most one, with 32
/// fractional bits, as `numerical::exp2_of_nonpositive_is_at_most_one` proves.
fn any_decay(power: i64) -> u64 {
    assert!(power <= 0);
    let value: u64 = kani::any();
    kani::assume(value <= 1 << 32);
    value
}

/// The limit exists from half a bar up, and lies within the table's.
#[kani::proof]
#[kani::unwind(12)]
#[kani::stub(crate::fixed::share, any_share)]
#[kani::stub_verified(crate::fixed::scale)]
fn cns_limit_domain_and_range() {
    let pressure: Bar = kani::any();
    let result = cns_limit_minutes(pressure);
    assert_eq!(result.is_some(), pressure >= mbar(500));
    if let Some(limit) = result {
        assert!(limit >= Minutes::new(45) && limit <= Minutes::new(720));
        if pressure <= mbar(600) {
            assert_eq!(limit, Minutes::new(720));
        }
        if pressure > mbar(1600) {
            assert_eq!(limit, Minutes::new(45));
        }
    }
    kani::cover!(pressure == mbar(500), "CNS table threshold");
    kani::cover!(
        pressure > mbar(600) && pressure < mbar(1600),
        "interpolated table interval"
    );
    kani::cover!(pressure == Bar::from_bits(i64::MAX), "far beyond table");
}

/// Every table node returns its published limit exactly.
#[kani::proof]
#[kani::unwind(12)]
fn cns_limit_nodes_are_exact() {
    let index: usize = kani::any();
    kani::assume(index < CNS_LIMITS.len());
    let (pressure, limit) = CNS_LIMITS[index];
    assert_eq!(cns_limit_minutes(pressure), Some(limit));
    kani::cover!(index == 0, "first node");
    kani::cover!(index == CNS_LIMITS.len() - 1, "last node");
}

/// A depth change is charged to the oxygen clocks in a bounded number of
/// slices, whatever the two oxygen pressures are.
#[kani::proof]
fn oxygen_slices_are_bounded() {
    let from: Bar = kani::any();
    let to: Bar = kani::any();
    let slices = crate::model::oxygen_slices(from, to);
    assert!((1..=64).contains(&slices));
    if from == to {
        assert_eq!(slices, 1);
    }
    kani::cover!(slices == 1, "one slice");
    kani::cover!(slices == 64, "the cap");
    kani::cover!(slices > 1 && slices < 64, "in between");
}

/// How a loop loads the tissues at any pressure: the open-circuit equivalent
/// is pure oxygen, the plain diluent, or the diluent's inert gas breathed at
/// the ambient pressure less the setpoint, and each only in its own band.
#[kani::proof]
fn loop_drive_has_three_regimes() {
    let setpoint = mbar(1300);
    let ccr = Rebreather::new(setpoint, Gas::AIR).unwrap();
    let ambient: Bar = kani::any();
    let (shift, gas) = ccr.drive_at(ambient);
    let (oxygen_only, diluent_only) = (ccr.oxygen_only_below(), ccr.diluent_only_above());
    // 1.3 bar over 21%, and water vapour: 6.2532 bar.
    assert!((6_253_175..=6_253_177).contains(&diluent_only.as_microbar()));
    if ambient <= oxygen_only {
        assert!(shift == Bar::ZERO && gas == Gas::OXYGEN);
    } else if ambient >= diluent_only {
        assert!(shift == Bar::ZERO && gas == Gas::AIR);
    } else {
        // Inside the band the setpoint is held and no oxygen is inspired
        // beyond it: an oxygen-free mix at the pressure left over.
        assert!(shift == setpoint);
        assert!(gas.o2() == crate::Fraction::ZERO && gas.he() == crate::Fraction::ZERO);
        assert!(ambient - shift > Bar::WATER_VAPOUR);
    }
    kani::cover!(ambient <= oxygen_only, "oxygen");
    kani::cover!(ambient >= diluent_only, "diluent");
    kani::cover!(shift == setpoint, "setpoint held");
}

/// The limit the CNS clock runs against is positive and no longer than the
/// table's longest, at any pressure that has one.
#[kani::proof]
#[kani::unwind(12)]
#[kani::stub(crate::fixed::share, any_share)]
#[kani::stub(crate::fixed::exp2, any_decay)]
#[kani::stub_verified(crate::fixed::scale)]
fn cns_clock_limit_is_positive_and_bounded() {
    let pressure: Bar = kani::any();
    let limit = cns_clock_limit_minutes(pressure);
    assert_eq!(limit.is_some(), pressure >= mbar(500));
    if let Some(limit) = limit {
        assert!(limit >= Minutes::from_secs(1) && limit <= Minutes::new(720));
        if pressure <= mbar(1600) {
            assert!(limit >= Minutes::new(45));
        } else {
            assert!(limit <= Minutes::new(45));
        }
    }
    kani::cover!(
        pressure > mbar(1600) && pressure < mbar(2000),
        "past the table"
    );
    kani::cover!(pressure == Bar::from_bits(i64::MAX), "far past the table");
    kani::cover!(pressure == mbar(1600), "the last node");
}
