# DecoModel

> The model a dive computer or planner drives

## Overview

`DecoModel` is a diver: their tissue loading, their oxygen exposure, and the
settings the model is running under. It is `Copy`, holds no references, and
every update either succeeds completely or leaves it unchanged.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    model.record(Meters::new(30.0), Minutes::new(20.0), Gas::AIR)?;
    println!("ceiling {:.1}", model.ceiling());
    Ok(())
}
```

## Construction

| Function | Returns | Description |
|---|---|---|
| `DecoModel::new(environment, variant, gradient_factors)` | `DecoModel` | A diver at the surface, equilibrated on air, with no oxygen exposure. |
| `DecoModel::restore(snapshot)` | `Result<DecoModel, Error>` | Rebuilds a model from a `ModelSnapshot`. See [Persistence](persistence). |

## Recording exposure

All three return `Result<(), Error>` and leave the model unchanged on error.

| Method | Description |
|---|---|
| `record(depth, duration, gas)` | Spend `duration` at a fixed depth breathing `gas`. Haldane's equation. The call a dive computer makes every sample tick. |
| `record_transit(from, to, duration, gas)` | Move between two depths at a constant rate. Schreiner's equation. For planners projecting a move. |
| `surface_interval(duration)` | Time at the surface breathing air. Also decays the CNS clock and clears the gradient reference. |

**Errors**

- `Error::InvalidInput(field)` for a negative or non-finite depth or duration.
  `field` is `Depth`, `FromDepth`, `ToDepth` or `Duration`.
- `Error::InvalidInput(Field::Duration)` from `record_transit` for a
  zero-duration move between two different depths.
- `Error::NumericalFailure` if the update would produce an invalid state.

A zero duration is otherwise accepted and does nothing.

See [The Decompression Model](decompression-model) for when to use `record`
versus `record_transit`.

## Ceilings

| Method | Returns | Description |
|---|---|---|
| `ceiling()` | `Meters` | The ceiling the diver must respect, with gradient factors applied. Zero means the diver may surface directly. |
| `raw_ceiling()` | `Meters` | The raw Bühlmann ceiling, ignoring gradient factors. |
| `ceiling_pressure()` | `Bar` | The gradient factor ceiling as an absolute pressure. Not clamped at the surface, so it can answer questions about going above it. |
| `in_decompression()` | `bool` | Whether the ceiling is below the surface. |
| `gradient_factor_at(pressure)` | `f64` | The gradient factor currently in force at an ambient pressure. |

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)?;

    // Gradient factors only ever make the ceiling deeper.
    assert!(model.ceiling() >= model.raw_ceiling());
    assert!(model.in_decompression());
    Ok(())
}
```

## No-decompression limit

`no_decompression_limit(depth, gas)` returns `Result<Ndl, Error>`: how much
longer the diver may stay at `depth` on `gas` before owing a stop. It does not
modify the model.

### Ndl

| Variant | Meaning |
|---|---|
| `Ndl::Limit(Minutes)` | The remaining no-stop time. |
| `Ndl::AlreadyInDecompression` | A decompression obligation already exists. |
| `Ndl::BeyondHorizon(Minutes)` | No limit was found within the six-hour search horizon. This is **not** unlimited time. |

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    let Ndl::Limit(at_30) = model.no_decompression_limit(Meters::new(30.0), Gas::AIR)? else {
        panic!("30 m on air has a no-stop limit");
    };
    let Ndl::Limit(at_40) = model.no_decompression_limit(Meters::new(40.0), Gas::AIR)? else {
        panic!("40 m on air has a no-stop limit");
    };
    assert!(at_40 < at_30);

    // Shallow enough, and six hours is not long enough to owe a stop.
    let shallow = model.no_decompression_limit(Meters::new(3.0), Gas::AIR)?;
    assert!(matches!(shallow, Ndl::BeyondHorizon(_)));
    Ok(())
}
```

## Planning

`plan_ascent(from_depth, gases, config, out)` computes a decompression schedule
without modifying the model. It has its own page: [Ascent Planning](ascent-planning).

## Altitude

`permits_altitude(altitude)` returns `bool`: whether the model's ceiling allows
ascending to `altitude`, for flying after diving or driving over a pass.

> [!WARNING]
> This answers what the *model* permits. It is not the same question as what is
> wise: agency guidance on flying after diving comes from chamber trials rather
> than from any dissolved gas model, and recommends waiting far longer than this
> will report. Do not use it to clear a flight.

## Settings and state

| Method | Returns | Description |
|---|---|---|
| `tissues()` | `&Tissues` | Current tissue loading. See [Tissues](tissues). |
| `oxygen()` | `&OxygenExposure` | Current oxygen exposure. See [Oxygen Exposure](oxygen-exposure). |
| `environment()` | `&Environment` | The dive site. |
| `variant()` | `Variant` | The coefficient set in use. |
| `gradient_factors()` | `GradientFactors` | The gradient factors in use. |
| `set_gradient_factors(gf)` | | Change gradient factors. The deep reference is left alone. |
| `reset_gradient_reference()` | | Forget the deep gradient reference. Call between dives. See [Gradient Factors](gradient-factors). |
| `snapshot()` | `ModelSnapshot` | Capture all state required to resume exactly. |

## ModelSnapshot

Complete restart state: plain `Copy` data with public fields.

| Field | Type | Description |
|---|---|---|
| `version` | `u32` | Format version; currently 1. |
| `tissues` | `Tissues` | All inert gas tensions. |
| `oxygen` | `OxygenExposure` | Oxygen clocks. |
| `environment` | `Environment` | Site settings. |
| `variant` | `Variant` | Coefficient table selection. |
| `gradient_factors` | `GradientFactors` | Gradient factors. |
| `gradient_reference` | `Option<Bar>` | Deep reference retained across the ascent. |

`DecoModel::restore` rejects an unknown `version` with
`Error::UnsupportedVersion`, and any field that fails validation with
`Error::InvalidInput` or `Error::NumericalFailure`. See
[Persistence](persistence).

## Related

- [Real-Time Use](real-time-use) — driving the model from depth samples
- [Ascent Planning](ascent-planning) — schedules
- [Errors](errors) — what can go wrong
