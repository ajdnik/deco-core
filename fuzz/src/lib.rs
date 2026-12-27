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

    /// The raw steps of any quantity, over the whole range of its type.
    pub fn raw(&mut self) -> i64 {
        i64::from_le_bytes(std::array::from_fn(|_| self.byte()))
    }

    /// Mix ordinary settings, in raw steps, with zero and arbitrary values.
    pub fn setting(&mut self, default: i64, maximum: i64) -> i64 {
        match self.byte() % 4 {
            0 => self.raw(),
            1 => maximum / 65535 * i64::from(self.word()),
            2 => 0,
            _ => default,
        }
    }

    /// A distance, or a rate as the distance covered in a minute.
    pub fn meters(&mut self, default: Meters, maximum: Meters) -> Meters {
        Meters::from_bits(self.setting(default.to_bits(), maximum.to_bits()))
    }

    pub fn bar(&mut self, default: Bar, maximum: Bar) -> Bar {
        Bar::from_bits(self.setting(default.to_bits(), maximum.to_bits()))
    }

    pub fn gas(&mut self) -> Gas {
        match self.byte() % 6 {
            0 => Gas::AIR,
            1 => Gas::EAN50,
            2 => Gas::OXYGEN,
            3 => Gas::from_percent(15, 45).unwrap(),
            4 => Gas::from_percent(21, 35).unwrap(),
            _ => {
                // In 256ths of the whole, so that the boundary is reached exactly.
                let o2 = u16::from(self.byte());
                let he = u16::from(self.byte()) * (256 - o2) / 256;
                let part = |of_256: u16| Fraction::from_bits(u32::from(of_256) << 23);
                Gas::new(part(o2), part(he)).unwrap()
            }
        }
    }

    pub fn model(&mut self) -> DecoModel {
        let variant = match self.byte() % 3 {
            0 => Variant::A,
            1 => Variant::C,
            _ => Variant::B,
        };
        let low = u32::from(self.byte() % 101);
        let high = u32::from(self.byte() % 101);
        let altitude = Meters::new(i64::from(self.word() % 3001));
        DecoModel::new(
            Environment::fresh_at_altitude(altitude).unwrap(),
            variant,
            GradientFactors::from_percent(low, high).unwrap(),
        )
    }

    pub fn depth(&mut self) -> Meters {
        Meters::from_cm(i64::from(self.word() % 12001))
    }

    pub fn duration(&mut self) -> Minutes {
        Minutes::from_millis(i64::from(self.word() % 18001) * 600)
    }
}

pub fn assert_gas(gas: Gas) {
    let whole = Fraction::ONE.to_bits();
    assert_eq!(
        gas.o2().to_bits() + gas.he().to_bits() + gas.n2().to_bits(),
        whole
    );
}

pub fn assert_tissues(tissues: &Tissues) {
    for i in 0..COMPARTMENTS {
        for value in [
            tissues.nitrogen()[i],
            tissues.helium()[i],
            tissues.tension(i).unwrap(),
        ] {
            assert!((Bar::ZERO..=Bar::MAX).contains(&value));
        }
    }
}

pub fn assert_oxygen(oxygen: &OxygenExposure) {
    assert!(oxygen.cns_percent() >= Scalar::ZERO);
    assert!(oxygen.otu() >= Scalar::ZERO);
}

pub fn assert_model(model: &DecoModel) {
    assert_tissues(model.tissues());
    assert_oxygen(model.oxygen());
    assert!((Bar::ZERO..=Bar::MAX).contains(&model.ceiling_pressure()));
    assert!(model.ceiling() >= Meters::ZERO);
    let snapshot = model.snapshot();
    if let Some(reference) = snapshot.gradient_reference {
        assert!(reference >= model.environment().surface_pressure() && reference <= Bar::MAX);
    }
    assert_eq!(DecoModel::restore(snapshot).unwrap(), *model);
}
