# Tissues

> Compartment tensions and the coefficient tables behind them

## Overview

`Tissues` holds the nitrogen and helium tension of each of the 16 compartments.
It is the low-level state underneath [`DecoModel`](deco-model), which is the
type most programs should drive. Reach for `Tissues` directly to inspect
compartment loading, to build a display, or to experiment with the kinetics.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(30.0), Minutes::new(20.0), Gas::AIR)?;

    let tissues = model.tissues();
    for (i, tension) in tissues.nitrogen().iter().enumerate() {
        println!("compartment {}: {tension:.3} bar N2", i + 1);
    }

    // Fast compartments have loaded further than slow ones.
    assert!(tissues.nitrogen()[0] > tissues.nitrogen()[15]);
    Ok(())
}
```

Compartments are indexed from 0, fastest first. Per-compartment queries take an
index and return `Option`, which is `None` for an index of 16 or more.

## Construction

| Function | Returns | Description |
|---|---|---|
| `Tissues::equilibrated(surface_pressure, gas)` | `Result<Tissues, Error>` | A diver who has breathed `gas` at `surface_pressure` long enough to be at equilibrium. For air at sea level every compartment starts at about 0.75 bar of nitrogen. |
| `Tissues::from_tensions(n2, he)` | `Result<Tissues, Error>` | Restore tensions from two `[f64; 16]` arrays. Negative or non-finite values are rejected, naming `Field::NitrogenTension`, `Field::HeliumTension` or `Field::TotalTension`. |

## Reading tensions

| Method | Returns | Description |
|---|---|---|
| `nitrogen()` | `&[f64; 16]` | Nitrogen tensions in bar, fastest compartment first. |
| `helium()` | `&[f64; 16]` | Helium tensions in bar, fastest compartment first. |
| `tension(i)` | `Option<f64>` | Total inert gas tension in one compartment. |

## Kinetics

Both return `Result<(), Error>` and leave the tissues unchanged on error. They
take ambient pressure, not depth.

| Method | Description |
|---|---|
| `constant_depth(ambient, gas, duration, variant)` | Haldane's equation: `duration` at a fixed ambient pressure. |
| `transit(from, to, gas, duration, variant)` | Schreiner's equation: a constant-rate move between two ambient pressures. |

**Errors**

- `Error::InvalidInput` for a negative or non-finite duration, or an ambient
  pressure at or below water vapour pressure.
- `Error::NumericalFailure` if the update would produce invalid tensions.

Driving `Tissues` directly bypasses oxygen tracking and the gradient reference.
Use `DecoModel::record` and `DecoModel::record_transit` unless you want exactly
that.

```rust
use deco_core::{Bar, Gas, Minutes, Tissues, Variant};

fn main() -> Result<(), deco_core::Error> {
    let mut tissues = Tissues::equilibrated(Bar::STANDARD_ATMOSPHERE, Gas::AIR)?;
    let start = tissues.nitrogen()[0];

    // 5 minutes at 4 bar is one half-time for ZH-L16C compartment 1.
    tissues.constant_depth(Bar::new(4.0), Gas::AIR, Minutes::new(5.0), Variant::C)?;

    let inspired = 0.79 * (4.0 - Bar::WATER_VAPOUR.get());
    let halfway = start + (inspired - start) / 2.0;
    assert!((tissues.nitrogen()[0] - halfway).abs() < 1e-9);
    Ok(())
}
```

## M-values and ceilings

These are the raw Bühlmann quantities, before gradient factors.

| Method | Returns | Description |
|---|---|---|
| `blended_a(i, variant)` | `Option<f64>` | The `a` coefficient for one compartment, weighted by how much of each gas it holds. |
| `blended_b(i, variant)` | `Option<f64>` | The blended `b` coefficient. |
| `m_value(i, ambient, variant)` | `Option<Bar>` | The most inert gas the compartment may hold at `ambient`. |
| `ceiling_pressure(i, variant)` | `Option<Bar>` | The lowest ambient pressure at which the compartment sits on or below its raw M-value. |
| `controlling_pressure(variant)` | `Bar` | The highest ceiling pressure across all 16 compartments. May be below surface pressure, meaning no compartment constrains the ascent. |

See [The Decompression Model](decompression-model) for the formulas.

## Coefficient tables

`deco_core::tables` exposes the published coefficients.

### Variant

| Variant | Description |
|---|---|
| `Variant::A` | The original closed-form nitrogen set. Least conservative. |
| `Variant::C` | The set Bühlmann intended for dive computers. The `Default`. |

| Method | Returns | Description |
|---|---|---|
| `nitrogen()` | `&'static GasTable` | Nitrogen coefficients for this variant. |
| `helium()` | `&'static GasTable` | Helium coefficients, shared by both variants. |

### GasTable

Coefficients for one inert gas across all 16 compartments.

| Field | Type | Description |
|---|---|---|
| `half_times` | `[f64; 16]` | Half-times in minutes, fastest first. |
| `a` | `[f64; 16]` | The `a` intercept of each compartment's M-value line, in bar. |
| `b` | `[f64; 16]` | The `b` reciprocal slope of each compartment's M-value line. |

### Statics

| Item | Description |
|---|---|
| `tables::ZH_L16A_N2` | ZH-L16A nitrogen coefficients. |
| `tables::ZH_L16C_N2` | ZH-L16C nitrogen coefficients. |
| `tables::ZH_L16_HE` | Helium coefficients. |
| `COMPARTMENTS` | `16`. Also re-exported at the crate root. |

See [Coefficient Tables](coefficients) for which set to use and the notes on
the published values.

## Serialization

With the `serde` feature, `Tissues` and `Variant` serialize, and deserializing
`Tissues` rejects negative or non-finite tensions rather than replacing them.

## Related

- [DecoModel](deco-model) — the type that owns a `Tissues`
- [Persistence](persistence) — saving and restoring state
