# Rebreather

> Closed-circuit loop gas from a setpoint and diluent

## Overview

On open circuit the oxygen fraction is fixed and its partial pressure climbs
with depth. A closed-circuit rebreather inverts that: a controller holds the
partial pressure at a *setpoint* by injecting oxygen, so it is the *fraction*
that changes with depth.

Nothing in the decompression model needs to know about any of this. A
`Rebreather` produces a [`Gas`](gas) like any other, and `DecoModel::record`
cannot tell whether the fractions came from a cylinder valve or a solenoid.

```rust
use deco_core::prelude::*;
use deco_core::Rebreather;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let ccr = Rebreather::new(Bar::new(1.3), Gas::AIR)?;

    // Each sample: work out the loop gas at this depth, then record it.
    let depth = Meters::new(30.0);
    let ambient = model.environment().ambient_at(depth);
    let loop_gas = ccr.loop_gas(ambient)?;
    model.record(depth, Minutes::new(1.0), loop_gas)?;

    // The loop holds 1.3 bar of oxygen at 30 m.
    assert!((loop_gas.ppo2(ambient).get() - 1.3).abs() < 1e-9);
    Ok(())
}
```

## Rebreather

| Method | Returns | Description |
|---|---|---|
| `Rebreather::new(setpoint, diluent)` | `Result<Rebreather, Error>` | A loop running `diluent` at `setpoint`. |
| `setpoint()` | `Bar` | The oxygen partial pressure the controller is holding. |
| `diluent()` | `Gas` | The diluent in use. |
| `set_setpoint(setpoint)` | `Result<(), Error>` | Raise or lower the setpoint, which is what a diver does on ascent to speed up off-gassing. |
| `loop_gas(ambient)` | `Result<Gas, Error>` | The gas actually in the loop at an ambient pressure. |
| `can_hold_setpoint(ambient)` | `Result<bool, Error>` | Whether the loop can hold its setpoint at this pressure. |

**Errors**

- `Error::InvalidInput(Field::Setpoint)` if a setpoint is not a finite positive
  pressure. `set_setpoint` leaves the loop unchanged.
- `Error::InvalidInput(Field::AmbientPressure)` if `ambient` is not a finite
  positive pressure.
- `Error::NumericalFailure` from `loop_gas` if the computed mix is not a valid
  gas.

## Loop gas

The oxygen fraction is `setpoint / ambient`, clamped at both ends:

- **Near the surface** the setpoint can ask for more oxygen than exists, so the
  fraction caps at pure oxygen. That is genuinely what a loop looks like sitting
  at the surface.
- **At depth** the fraction cannot fall below what the diluent already contains,
  because there is nothing left to dilute with. When this clamp engages the loop
  can no longer hold the setpoint, and the diver has taken a diluent past its
  usable depth.

Whatever is not oxygen is inert, split between nitrogen and helium in the
diluent's own ratio.

```rust
use deco_core::{Bar, Gas, Rebreather};

fn main() -> Result<(), deco_core::Error> {
    let ccr = Rebreather::new(Bar::new(1.3), Gas::trimix(0.10, 0.50)?)?;

    // At the surface 1.3 bar is unreachable: the loop is pure oxygen.
    let shallow = ccr.loop_gas(Bar::new(1.0))?;
    assert_eq!(shallow.o2(), 1.0);
    assert!(!ccr.can_hold_setpoint(Bar::new(1.0))?);

    // At 6.5 bar the loop is 20% oxygen, the rest in the diluent's He:N2 ratio.
    let deep = ccr.loop_gas(Bar::new(6.5))?;
    assert!((deep.o2() - 0.20).abs() < 1e-12);
    assert!((deep.he() / deep.n2() - 0.50 / 0.40).abs() < 1e-9);
    assert!(ccr.can_hold_setpoint(Bar::new(6.5))?);
    Ok(())
}
```

## can_hold_setpoint

Returns `false` in two cases:

- ambient pressure is below the setpoint, so even pure oxygen falls short;
- the diluent's own oxygen partial pressure already exceeds the setpoint, and
  the diver needs a leaner diluent for this depth.

## Planning with a rebreather

`plan_ascent` plans open-circuit ascents: it picks from a list of fixed gases.
It does not model a setpoint. To project a closed-circuit ascent, step the model
yourself with `record_transit` and `record`, recomputing `loop_gas` at each
depth.

## Serialization

With the `serde` feature, `Rebreather` serializes its setpoint and diluent, and
deserialization runs the same validation as `Rebreather::new`.

## Related

- [Gas](gas) — the type a loop produces
- [Oxygen Toxicity](oxygen-toxicity) — choosing a setpoint
