//! Domain and range contracts for the actual CNS table lookup/interpolation.
use super::float;
use crate::{
    oxygen::{cns_limit_minutes, CNS_LIMITS},
    Bar,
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
