# Environment

> Where the dive happens: surface pressure and water density

## Overview

An `Environment` describes the dive site with two numbers: how much atmosphere
is overhead, and how heavy the water is.

Both matter. Every M-value is anchored to the surface pressure, so a dive in a
mountain lake is a different problem from the same profile at sea level. And
denser water adds a bar in fewer metres, so the same depth gauge reading means a
different ambient pressure in the sea than in a lake.

```rust
use deco_core::{Environment, Meters};

fn main() {
    let sea = Environment::SEA_LEVEL_SALT;
    let ambient = sea.ambient_at(Meters::new(30.0));

    // 1.01325 bar of atmosphere plus 3 bar of water.
    assert!((ambient.get() - 4.01325).abs() < 1e-12);
}
```

## Constants

| Constant | Surface pressure | Metres per bar | Notes |
|---|---|---|---|
| `Environment::SEA_LEVEL_SALT` | 1.01325 bar | 10.0 | The common case. The `Default`. |
| `Environment::SEA_LEVEL_FRESH` | 1.01325 bar | 10.2 | A quarry or lake at no meaningful altitude. |

| Constant | Value | Description |
|---|---|---|
| `SALT_WATER_M_PER_BAR` | 10.0 | Metres of seawater per bar, rounded to the 10 m every diver is taught. |
| `FRESH_WATER_M_PER_BAR` | 10.2 | Metres of fresh water per bar, from a density of 1000 kg/m³. |

## Constructors

| Function | Returns | Description |
|---|---|---|
| `Environment::new(surface_pressure, meters_per_bar)` | `Result<Environment, Error>` | An arbitrary site. |
| `Environment::fresh_at_altitude(altitude)` | `Result<Environment, Error>` | A fresh water site at altitude: the mountain lake case. Surface pressure comes from the barometric formula. |

**Errors**

- `Error::InvalidInput(Field::SurfacePressure)` if the surface pressure does not
  exceed water vapour pressure (0.0627 bar), or is not finite.
- `Error::InvalidInput(Field::MetersPerBar)` if `meters_per_bar` is not finite
  and positive.

```rust
use deco_core::{Bar, Environment, Meters, meters_per_bar_from_density};

fn main() -> Result<(), deco_core::Error> {
    // A lake at 2000 m.
    let lake = Environment::fresh_at_altitude(Meters::new(2000.0))?;
    assert!(lake.surface_pressure() < Bar::STANDARD_ATMOSPHERE);

    // Seawater at a measured density, with a measured barometer reading.
    let site = Environment::new(Bar::new(1.013), meters_per_bar_from_density(1030.0))?;
    assert!((site.meters_per_bar() - 9.9).abs() < 0.01);
    Ok(())
}
```

## Methods

| Method | Returns | Description |
|---|---|---|
| `surface_pressure()` | `Bar` | Surface pressure at this site. |
| `meters_per_bar()` | `f64` | Metres of this water per bar. |
| `ambient_at(depth)` | `Bar` | Absolute ambient pressure at a depth. |
| `depth_at(pressure)` | `Meters` | The depth at which ambient pressure would equal `pressure`. |

`depth_at` can return a negative depth, which means the pressure is lower than
at this site's surface. That is meaningful: it is how far *above* the surface a
diver could go, which is what flying after diving asks about.

## Helper functions

| Function | Returns | Description |
|---|---|---|
| `meters_per_bar_from_density(density_kg_m3)` | `f64` | Metres of a fluid needed to produce one bar: `100_000 / (density * g)`. Fresh water gives 10.197, seawater at 1030 kg/m³ gives 9.900. |
| `atmospheric_pressure(altitude)` | `Bar` | Atmospheric pressure at altitude, by the standard barometric formula. 1.01325 bar at sea level, about 0.7563 bar at 2400 m, roughly what an airliner cabin is pressurised to. |

## Altitude diving

At altitude the surface pressure is lower, so the same tissue loading sits
closer to its limit on surfacing. Build the model with the right environment
and the ceilings, limits and schedules follow:

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let sea = DecoModel::new(Environment::SEA_LEVEL_FRESH, Variant::C, GradientFactors::MODERATE);
    let lake = DecoModel::new(
        Environment::fresh_at_altitude(Meters::new(2000.0))?,
        Variant::C,
        GradientFactors::MODERATE,
    );

    let depth = Meters::new(30.0);
    let (Ndl::Limit(at_sea), Ndl::Limit(at_altitude)) = (
        sea.no_decompression_limit(depth, Gas::AIR)?,
        lake.no_decompression_limit(depth, Gas::AIR)?,
    ) else {
        panic!("30 m on air has a no-stop limit");
    };

    // Less no-stop time in the mountain lake.
    assert!(at_altitude < at_sea);
    Ok(())
}
```

> [!NOTE]
> `DecoModel::new` starts the diver equilibrated with the site's surface
> pressure. A diver who has just driven up from sea level still carries extra
> nitrogen, which this starting state does not represent.

## Serialization

With the `serde` feature, `Environment` serializes its two fields and
deserialization runs the same validation as `Environment::new`.

## Related

- [Units](units) — `Bar` and `Meters`
- [Repetitive Dives and Altitude](repetitive-dives)
