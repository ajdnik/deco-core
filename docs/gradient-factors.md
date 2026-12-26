How much of the M-value the model is allowed to spend.

## Overview

Bühlmann's raw M-values tolerate tissue tension right up to the theoretical
edge, with nothing held in reserve. A Gradient Factor shrinks that allowance to
a fraction, and lets the fraction slide from the first stop to the surface:

```text
M_gf(P) = P + GF(P) * (M(P) - P)
```

At `GF = 1.0` this is the raw M-value. At `GF = 0.0` it collapses to ambient
pressure, tolerating no supersaturation at all.

A setting is written as a pair, such as 40/85:

- **GF Low** (40%) applies at the first, deepest stop.
- **GF High** (85%) applies at the surface.
- Between the two the factor is interpolated linearly in pressure.

## GradientFactors

`GradientFactors` holds a GF Low / GF High pair as [`Fraction`](crate::Fraction)s, from zero to one.

```rust
use deco_core::{Fraction, GradientFactors};

fn main() -> Result<(), deco_core::Error> {
    let gf = GradientFactors::from_percent(40, 85)?;
    assert_eq!(gf.low(), Fraction::from_percent(40));
    assert_eq!(gf.high(), Fraction::from_percent(85));

    // More than all of the allowed gradient is rejected.
    assert!(GradientFactors::from_percent(40, 101).is_err());
    Ok(())
}
```

### Presets

| Constant | Pair | Notes |
|---|---|---|
| `GradientFactors::RAW` | 100/100 | Raw Bühlmann, no conservatism. For comparison, not for diving. |
| `GradientFactors::MODERATE` | 40/85 | A widely used moderate setting. The `Default`. |
| `GradientFactors::CONSERVATIVE` | 30/70 | A conservative setting. |

### Methods

| Method | Returns | Description |
|---|---|---|
| `GradientFactors::new(low, high)` | `GradientFactors` | Builds a pair from two `Fraction`s, which cannot be out of range. |
| `GradientFactors::from_percent(low, high)` | `Result<GradientFactors, Error>` | Builds a pair. Fails with `Error::InvalidInput(Field::GfLow)` or `Field::GfHigh` for a percentage over 100. |
| `low()` | `Fraction` | GF Low, applied at the first stop. |
| `high()` | `Fraction` | GF High, applied at the surface. |
| `at(pressure, first_stop, surface)` | `Fraction` | The factor in force at `pressure`. Returns `low` at or deeper than `first_stop`, `high` at or shallower than `surface`, and interpolates between. If `first_stop` is not deeper than `surface`, returns `high`. |

## The deep reference

GF Low is defined against the first stop of the ascent. `DecoModel` therefore
remembers a *gradient reference*: the deepest stop pressure the tissue loading
has demanded while the diver has owed decompression.

- It is `None` until a decompression obligation appears. Until then GF High
  governs the whole ascent.
- While the obligation lasts it only ever moves deeper.
- It is cleared as soon as the diver could surface, which is when no
  compartment exceeds what GF High allows at the surface. If the dive goes on
  and a new obligation builds, that one is anchored to its own first stop. A
  reference left over from a deeper, earlier part of the dive would open the
  factor up sooner than the current loading justifies.
- `surface_interval` clears it. So does `reset_gradient_reference`, which you
  should call between dives if you do not model the interval explicitly.

Carrying the reference into the next dive would bias every gradient factor on
that dive toward GF Low.

The reference is part of [`ModelSnapshot`](crate::guide::persistence), so a restored model
continues with the same factors.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::from_percent(40, 85)?,
    );
    let surface = model.environment().surface_pressure();

    // No obligation yet: GF High everywhere.
    assert_eq!(model.gradient_factor_at(surface), Fraction::from_percent(85));

    model.record(Meters::new(40), Minutes::new(25), Gas::AIR)?;

    // With an obligation, the factor slides from low at depth to high at the surface.
    let deep = model.environment().ambient_at(Meters::new(40));
    assert_eq!(model.gradient_factor_at(deep), Fraction::from_percent(40));
    assert_eq!(model.gradient_factor_at(surface), Fraction::from_percent(85));
    Ok(())
}
```

## Comparing with other planners

"GF 30/70" doesn't produce the same schedule in every planner. Two details vary
between implementations, and on deep dives they matter more than you would
expect.

**What is interpolated.** This crate follows Erik Baker's definition: the
*factor* slides linearly with pressure, and is applied to the M-value line as
in the formula above. Because both `GF(P)` and `M(P)` are linear in pressure,
the tolerated tension between the first stop and the surface is a curve.
Subsurface computes its ceiling in closed form by interpolating the *tolerated
tension* linearly between the two endpoints instead. That straight line lies
below Baker's curve everywhere between them, so it allows less, and its stops
are longer. Both agree at the first stop and at the surface, which is why
recreational and shallow decompression dives come out nearly the same. The gap
grows with the depth of the GF Low reference. Across a corpus of 1000 dives it
reached an hour on a five hour trimix dive. Here a schedule can be up to about
a quarter shorter than Subsurface's for the same pair.

**Where GF Low is anchored.** This crate anchors GF Low at the deepest stop the
loading has demanded (see [the deep reference](#the-deep-reference)), as
Subsurface does, though Subsurface never anchors shallower than 1 bar below the
surface. DecoTengu anchors at the first stop actually reached after off-gassing
on the way up, which is usually shallower on helium dives and opens the factor
up more slowly.

Neither choice is an error. They are different readings of the same idea, and
none has been validated against dive outcomes more than the others. If you
compare plans across tools, compare settings that mean the same thing, not
just the same pair of numbers. The measurements behind these figures are in
[Validation](crate::guide::validation).

## Changing factors mid-dive

`DecoModel::set_gradient_factors` swaps the pair and leaves the deep reference
alone. Because planning works on a copy, this is also how to compare settings:

```rust
use deco_core::prelude::*;

fn main() -> Result<(), PlanError> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(40), Minutes::new(25), Gas::AIR)?;

    let mut conservative = model;
    conservative.set_gradient_factors(GradientFactors::CONSERVATIVE);

    let (mut a, mut b) = ([Stop::default(); 24], [Stop::default(); 24]);
    let config = AscentConfig::default();
    let moderate = model.plan_ascent(Meters::new(40), &[Gas::AIR], &config, &mut a)?;
    let slower = conservative.plan_ascent(Meters::new(40), &[Gas::AIR], &config, &mut b)?;

    assert!(slower.time_to_surface > moderate.time_to_surface);
    Ok(())
}
```

## A word on GF Low

A low GF Low pushes the first stop deeper. That was the intent when Erik Baker
introduced the idea, to make a dissolved gas model behave more like the bubble
models that were popular at the time. The evidence has not been kind to that
half of it: a 2011 US Navy Experimental Diving Unit trial comparing schedules of
equal total length found that moving stop time deeper produced *more*
decompression sickness, not less. Recommended GF Low values have drifted upward
since.

This crate does not pick for you.

## Related

- [The Decompression Model](crate::guide::model) — where M-values come from
- [`DecoModel`](crate::DecoModel) — `ceiling`, `raw_ceiling` and `gradient_factor_at`
