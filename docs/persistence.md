Saving a model and resuming exactly where it left off.

## Overview

A dive computer can lose power mid-dive, and a diver's tissue loading outlives
any one session. `ModelSnapshot` captures everything a `DecoModel` needs to
resume identically: tissue tensions, oxygen clocks, environment, coefficient
variant, gradient factors and the gradient reference.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(40), Minutes::new(25), Gas::AIR)?;

    let saved = model.snapshot();
    let restored = DecoModel::restore(saved)?;

    assert_eq!(model, restored);
    assert_eq!(model.ceiling(), restored.ceiling());
    Ok(())
}
```

## Snapshot and restore

| Function | Returns | Description |
|---|---|---|
| `model.snapshot()` | `ModelSnapshot` | Capture all state required to resume exactly. |
| `DecoModel::restore(snapshot)` | `Result<DecoModel, Error>` | Rebuild a model from a complete, validated snapshot. |

`ModelSnapshot` is `Copy`, holds no references, and has public fields. See
[`ModelSnapshot`](crate::ModelSnapshot) for the field list.

A later release may add fields, so the struct is `#[non_exhaustive]`: read and set
its fields, but do not write it out as a literal. To fill one from your own storage
format, take the snapshot of a new model and set the fields you stored:

```rust
use deco_core::prelude::*;
use deco_core::{ModelSnapshot, Tissues};

/// What this program keeps between dives: tensions as raw steps.
struct Stored {
    nitrogen: [i64; 16],
    helium: [i64; 16],
}

fn load(stored: &Stored, new: &DecoModel) -> Result<DecoModel, Error> {
    let mut snapshot: ModelSnapshot = new.snapshot();
    snapshot.tissues = Tissues::from_tensions(
        stored.nitrogen.map(Bar::from_bits),
        stored.helium.map(Bar::from_bits),
    )?;
    DecoModel::restore(snapshot)
}

fn main() -> Result<(), Error> {
    let new = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let mut dived = new;
    dived.record(Meters::new(40), Minutes::new(25), Gas::AIR)?;

    let stored = Stored {
        nitrogen: dived.tissues().nitrogen().map(Bar::to_bits),
        helium: dived.tissues().helium().map(Bar::to_bits),
    };
    assert_eq!(load(&stored, &new)?.tissues(), dived.tissues());
    Ok(())
}
```

A field you leave alone keeps the new model's value. Here that resets the oxygen
clocks and the gradient reference, so this is no way to resume a dive. The clocks
can only be restored through the `serde` feature.

### Why the gradient reference matters

The snapshot includes the deep gradient reference, not just tissue loading.
Without it a model restored mid-ascent would compute different gradient factors
and a different ceiling from the one the diver was following. See
[Gradient Factors](crate::guide::gradient_factors).

## Validation on restore

Stored state is untrusted: flash wears out, writes get interrupted. `restore`
checks everything before returning a model.

| Problem | Error |
|---|---|
| `version` is not 2 | `Error::UnsupportedVersion` |
| Gradient reference over `Bar::MAX`, or shallower than the surface | `Error::InvalidInput(Field::GradientReference)` |
| Tissue tensions or oxygen clocks out of range | `Error::NumericalFailure` |

Corrupted values are rejected, never silently replaced with a default.

```rust
use deco_core::prelude::*;

fn main() {
    let model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    let mut snapshot = model.snapshot();
    snapshot.version = 99;

    assert_eq!(DecoModel::restore(snapshot), Err(Error::UnsupportedVersion));
}
```

## Serialization with serde

Enable the `serde` feature to derive `Serialize` and `Deserialize` on the
persistable types:

`ModelSnapshot`, `Tissues`, `OxygenExposure`, `Environment`, `Variant`,
`GradientFactors`, `Gas`, `Rebreather`, `Bar`, `Meters`, `Minutes`, `Fraction`
and `Scalar`.

`DecoModel` itself is not serializable; serialize its snapshot.

The feature does not add `std` or `alloc`. Pick any serde format that suits the
target: a compact binary format on a microcontroller, JSON on a host.

```rust
use deco_core::prelude::*;
use deco_core::ModelSnapshot;

# #[cfg(feature = "serde")]
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(40), Minutes::new(25), Gas::AIR)?;

    // Save.
    let json = serde_json::to_string(&model.snapshot())?;

    // Load.
    let snapshot: ModelSnapshot = serde_json::from_str(&json)?;
    let restored = DecoModel::restore(snapshot)?;

    assert_eq!(model, restored);
    Ok(())
}
# #[cfg(not(feature = "serde"))]
# fn main() {}
```

Every number is written as its raw integer step count, the value `to_bits`
returns, so any format that keeps 64-bit integers restores the model exactly.
Some JSON tools read every number as a double, which holds integers only up to
2^53. Do not pass a snapshot through one.

### Deserialization validates too

Types with a domain deserialize through their checked constructors, so invalid
data fails at the format boundary rather than producing an invalid value:

```rust
use deco_core::{Gas, GradientFactors};

# #[cfg(feature = "serde")]
fn main() {
    // Values are stored as raw steps, and a whole gas is 2^31 of them. These
    // two shares sum to more than the whole.
    let gas = r#"{"o2":1717986918,"he":1073741824}"#;
    assert!(serde_json::from_str::<Gas>(gas).is_err());

    // More than all of the allowed gradient.
    let factors = r#"{"low":858993459,"high":2147483649}"#;
    assert!(serde_json::from_str::<GradientFactors>(factors).is_err());
}
# #[cfg(not(feature = "serde"))]
# fn main() {}
```

`restore` then validates the snapshot as a whole. Always go through `restore`;
deserializing a `ModelSnapshot` alone does not give you a model.

## When to save

- **Periodically during a dive**, so a brown-out costs at most one save
  interval. After a restore, account for the time the device was off by
  recording it, at the best depth estimate available.
- **On surfacing and during the surface interval**, so residual loading is
  carried into the next dive. See [Repetitive Dives and Altitude](crate::guide::repetitive_dives).

Store a timestamp alongside the snapshot. The snapshot holds state, not the time
it was taken, and the elapsed time since is what the model needs to hear about.

## Format stability

`version` is 2. Version 1, written by releases before 0.4, held floating-point
values and is rejected. The snapshot format is not yet covered by a stability
promise: a breaking change to the layout will bump the version so that old data
is rejected with `UnsupportedVersion` instead of being misread.

## Related

- [`ModelSnapshot`](crate::ModelSnapshot) — the fields
- [`Error`](crate::Error)
- [Crate features](crate#features) — enabling `serde`
