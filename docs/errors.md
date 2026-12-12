# Errors

> What can go wrong, and how it is reported

## Overview

Every fallible operation returns `Result`. There are three error types:

| Type | Returned by |
|---|---|
| `Error` | Model updates, constructors, restoration and validation. |
| `GasError` | `Gas` constructors. |
| `PlanError` | `DecoModel::plan_ascent`. |

All three are `Copy`, implement `Display` and `core::error::Error` (no `std`
required), and are `#[non_exhaustive]`: match with a wildcard arm so new failure
modes can be added without a breaking release.

A failed update leaves state unchanged.

## Error

| Variant | Meaning |
|---|---|
| `InvalidInput(Field)` | An input is outside its supported domain. The `Field` says which. |
| `Gas(GasError)` | A gas mixture was rejected. |
| `NumericalFailure` | A calculation produced an invalid state: overflow or NaN. |
| `UnsupportedVersion` | The snapshot format version is unknown. |

```rust
use deco_core::prelude::*;
use deco_core::Field;

fn main() {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    match model.record(Meters::new(-1.0), Minutes::new(1.0), Gas::AIR) {
        Err(Error::InvalidInput(Field::Depth)) => println!("bad depth sample"),
        Err(other) => println!("update failed: {other}"),
        Ok(()) => {}
    }
}
```

### InvalidInput versus NumericalFailure

`InvalidInput` means the caller passed something out of range, and names it.
`NumericalFailure` means the inputs were individually acceptable but the state
computed from them was not, for example tensions so large that the ceiling
overflows. The field is deliberately not reported in that case: it would mislead
callers into blaming their input.

## Field

`Field` names the input or stored value an `Error::InvalidInput` refers to. It
is `#[non_exhaustive]`. `field.name()` and its `Display` give the human-readable
name used in error messages.

| Variant | Name | Refers to |
|---|---|---|
| `AmbientPressure` | ambient pressure | Ambient pressure for a tissue or loop calculation. |
| `AscentRate` | ascent rate | `AscentConfig` ascent rate. |
| `CnsExposure` | CNS exposure | CNS oxygen clock. |
| `Depth` | depth | A depth. |
| `Duration` | duration | A duration, or a zero-length move between two different depths. |
| `EndingPressure` | ending pressure | Pressure at the end of a transit. |
| `FromDepth` | from depth | Starting depth of a transit. |
| `GasSwitchTolerance` | gas switch tolerance | `AscentConfig` gas switch tolerance. |
| `GfHigh` | GF high | Gradient factor high. |
| `GfLow` | GF low | Gradient factor low. |
| `GradientReference` | gradient reference | Saved gradient factor reference pressure. |
| `HeliumTension` | helium tension | A helium tissue tension. |
| `LastStop` | last stop | `AscentConfig` last stop depth. |
| `MaxIterations` | iteration budget | `AscentConfig` iteration budget. |
| `MaxPpo2` | maximum oxygen pressure | `AscentConfig` oxygen partial pressure limit. |
| `MetersPerBar` | metres per bar | Water density, as metres per bar. |
| `NitrogenTension` | nitrogen tension | A nitrogen tissue tension. |
| `Otu` | OTU | Oxygen tolerance units. |
| `Ppo2` | oxygen pressure | Oxygen partial pressure. |
| `Setpoint` | setpoint | Rebreather setpoint. |
| `StartingDepth` | starting depth | Depth an ascent starts from. |
| `StartingPressure` | starting pressure | Pressure at the start of a transit. |
| `StopInterval` | stop interval | `AscentConfig` stop spacing. |
| `SurfacePressure` | surface pressure | Surface pressure of a dive site. |
| `ToDepth` | to depth | Destination depth of a transit. |
| `TotalTension` | total tension | Combined tissue tension of one compartment. |

## GasError

| Variant | Meaning |
|---|---|
| `ImpossibleMix` | A fraction was negative, or the oxygen and helium fractions summed to more than 1.0. |
| `NotFinite` | A fraction was NaN or infinite. |

`GasError` converts into `Error::Gas` with `?`, and `Error::source()` returns it.

```rust
use deco_core::{Error, Gas, GasError};

fn pick_gas(o2: f64, he: f64) -> Result<Gas, Error> {
    Ok(Gas::trimix(o2, he)?)
}

fn main() {
    assert_eq!(pick_gas(0.8, 0.5), Err(Error::Gas(GasError::ImpossibleMix)));
    assert_eq!(pick_gas(f64::NAN, 0.0), Err(Error::Gas(GasError::NotFinite)));
}
```

## PlanError

| Variant | Meaning |
|---|---|
| `Calculation(Error)` | Invalid input or numerical failure. |
| `AboveCeiling` | The starting depth is above the model's ceiling. |
| `NoGases` | The gas list was empty. |
| `NoGasWithinMod` | No gas in the set met the upper MOD limit at some ascent depth. |
| `BufferTooSmall` | The output slice was too short for the schedule. |
| `BudgetExceeded` | The total iteration budget was exhausted. |
| `StopTooLong` | A stop ran past the planner's cap of 600 minutes without the ceiling lifting. |
| `NoProgress` | Floating point arithmetic prevented progress. |

`Error` converts into `PlanError::Calculation` with `?`, and
`PlanError::source()` returns it.

See [Ascent Planning](ascent-planning) for how each arises and what to do.

## Messages

`Display` output is short, lowercase and has no trailing punctuation, suitable
for a log line or a small screen.

```rust
use deco_core::{Error, Field, GasError, PlanError};

fn main() {
    assert_eq!(Error::InvalidInput(Field::GfLow).to_string(), "invalid GF low");
    assert_eq!(Error::NumericalFailure.to_string(), "numerical calculation failed");
    assert_eq!(GasError::NotFinite.to_string(), "gas fraction was not a finite number");
    assert_eq!(PlanError::NoGases.to_string(), "no gases supplied");
}
```

## Related

- [Design](design) — atomic updates and panic-free paths
- [Persistence](persistence) — errors from restoring a snapshot
