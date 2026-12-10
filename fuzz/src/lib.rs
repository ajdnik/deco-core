use deco_core::*;

/// A compact, stable byte format makes seed inputs easy to inspect and reproduce.
/// Missing bytes are zero; every sequence is also explicitly bounded by its caller.
pub struct Input<'a> {
    bytes: &'a [u8],
}

impl<'a> Input<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes }
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    pub fn byte(&mut self) -> u8 {
        match self.bytes.split_first() {
            Some((&byte, rest)) => {
                self.bytes = rest;
                byte
            }
            None => 0,
        }
    }

    pub fn word(&mut self) -> u16 {
        u16::from_le_bytes([self.byte(), self.byte()])
    }

    /// Preserve all IEEE-754 bit patterns, including NaNs and subnormals.
    pub fn float(&mut self) -> f64 {
        f64::from_bits(u64::from_le_bytes(std::array::from_fn(|_| self.byte())))
    }

    /// Mix ordinary settings with zero and arbitrary floating-point boundaries.
    pub fn setting(&mut self, default: f64, maximum: f64) -> f64 {
        match self.byte() % 4 {
            0 => self.float(),
            1 => f64::from(self.word()) / 65535.0 * maximum,
            2 => 0.0,
            _ => default,
        }
    }

    pub fn gas(&mut self) -> Gas {
        match self.byte() % 6 {
            0 => Gas::AIR,
            1 => Gas::EAN50,
            2 => Gas::OXYGEN,
            3 => Gas::trimix(0.15, 0.45).unwrap(),
            4 => Gas::trimix(0.21, 0.35).unwrap(),
            _ => {
                // Binary fractions keep o2 + he <= 1 exactly, even at the boundary.
                let o2 = u16::from(self.byte());
                let he = u16::from(self.byte()) * (256 - o2) / 256;
                Gas::new(f64::from(o2) / 256.0, f64::from(he) / 256.0).unwrap()
            }
        }
    }

    pub fn model(&mut self) -> DecoModel {
        let variant = if self.byte().is_multiple_of(2) {
            Variant::A
        } else {
            Variant::C
        };
        let low = f64::from(self.byte() % 101) / 100.0;
        let high = f64::from(self.byte() % 101) / 100.0;
        let altitude = Meters::new(f64::from(self.word() % 3001));
        DecoModel::new(
            Environment::fresh_at_altitude(altitude).unwrap(),
            variant,
            GradientFactors::new(low, high).unwrap(),
        )
    }

    pub fn depth(&mut self) -> Meters {
        Meters::new(f64::from(self.word() % 12001) / 100.0)
    }

    pub fn duration(&mut self) -> Minutes {
        Minutes::new(f64::from(self.word() % 18001) / 100.0)
    }
}

pub fn assert_gas(gas: Gas) {
    assert!(gas.o2().is_finite() && gas.o2() >= 0.0);
    assert!(gas.he().is_finite() && gas.he() >= 0.0);
    assert!(gas.n2().is_finite() && gas.n2() >= 0.0);
    assert!(gas.o2() + gas.he() <= 1.0);
}

pub fn assert_tissues(tissues: &Tissues) {
    for i in 0..COMPARTMENTS {
        for value in [
            tissues.nitrogen()[i],
            tissues.helium()[i],
            tissues.tension(i).unwrap(),
        ] {
            assert!(value.is_finite() && value >= 0.0);
        }
    }
}

pub fn assert_oxygen(oxygen: &OxygenExposure) {
    assert!(oxygen.cns_percent().is_finite() && oxygen.cns_percent() >= 0.0);
    assert!(oxygen.otu().is_finite() && oxygen.otu() >= 0.0);
}

pub fn assert_model(model: &DecoModel) {
    assert_tissues(model.tissues());
    assert_oxygen(model.oxygen());
    assert!(model.ceiling_pressure().is_finite());
    assert!(model.ceiling().is_finite() && model.ceiling().get() >= 0.0);
    let snapshot = model.snapshot();
    if let Some(reference) = snapshot.gradient_reference {
        assert!(reference.is_finite());
        assert!(reference >= model.environment().surface_pressure());
    }
    assert_eq!(DecoModel::restore(snapshot).unwrap(), *model);
}
