//! Contracts of the gas helpers.
use crate::{Bar, Fraction, Gas, Meters, Narcotic};

fn any_share(_: u64, _: u64) -> u64 {
    kani::any()
}

fn any_water(_: Meters, _: Meters) -> Bar {
    kani::any()
}

/// Whatever the numbers come to, a best mix is a gas, and there is one exactly
/// when the inputs make sense.
#[kani::proof]
#[kani::stub(crate::fixed::share, any_share)]
#[kani::stub(crate::environment::water_pressure, any_water)]
#[kani::stub_verified(crate::fixed::scale)]
fn best_mix_is_a_gas() {
    let (depth, target, water): (Meters, Meters, Meters) = kani::any();
    let limit: Bar = kani::any();
    let narcotic = if kani::any() {
        Narcotic::Nitrogen
    } else {
        Narcotic::NitrogenAndOxygen
    };
    let mix = Gas::best_mix(depth, limit, target, narcotic, water);
    let sensible = depth >= Meters::ZERO
        && target >= Meters::ZERO
        && limit > Bar::ZERO
        && water > Meters::ZERO;
    assert_eq!(mix.is_some(), sensible);
    if let Some(mix) = mix {
        let total = u64::from(mix.o2().to_bits()) + u64::from(mix.he().to_bits());
        assert!(total <= u64::from(Fraction::ONE.to_bits()));
        kani::cover!(mix.he() > Fraction::ZERO, "a mix with helium");
        kani::cover!(mix.he() == Fraction::ZERO, "a mix without helium");
        kani::cover!(mix.n2() == Fraction::ZERO, "a mix without nitrogen");
    }
}
