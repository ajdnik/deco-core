Surface intervals, second dives, and going up after diving.

## Overview

A diver surfaces with more inert gas than they started with, and it takes many
hours to leave the slow compartments. A second dive starts from that loading.
The model handles this by simply continuing: keep the same `DecoModel`, tell it
about the time at the surface, and carry on.

## Surface intervals

`surface_interval(duration)` does three things:

1. Off-gasses the tissues at the surface, breathing air.
2. Decays the CNS oxygen clock with a 90 minute half-time.
3. Clears the gradient reference, so the next dive's GF Low is pinned to its
   own first stop.

```rust
use deco_core::prelude::*;

fn no_stop_time(model: &DecoModel, depth: Meters) -> Result<Minutes, Error> {
    match model.no_decompression_limit(depth, Gas::AIR)? {
        Ndl::Limit(time) | Ndl::BeyondHorizon(time) => Ok(time),
        Ndl::Unlimited => Ok(Minutes::from_millis(i64::MAX)),
        // Already in decompression, or an outcome added later.
        _ => Ok(Minutes::ZERO),
    }
}

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let second_dive = Meters::new(18);
    let fresh = no_stop_time(&model, second_dive)?;

    // First dive: 12 minutes at 30 m, then a direct ascent at 10 m/min.
    let first_dive = Meters::new(30);
    model.record(first_dive, Minutes::new(12), Gas::AIR)?;
    model.record_transit(first_dive, Meters::ZERO, Minutes::new(3), Gas::AIR)?;

    // One hour at the surface.
    model.surface_interval(Minutes::new(60))?;
    let after_one_hour = no_stop_time(&model, second_dive)?;

    // Two more hours.
    model.surface_interval(Minutes::new(120))?;
    let after_three_hours = no_stop_time(&model, second_dive)?;

    // Residual nitrogen shortens the second dive, less so as time passes.
    assert!(after_one_hour < after_three_hours);
    assert!(after_three_hours < fresh);
    Ok(())
}
```

Here the no-stop time at 18 m is about 43.6 minutes for a fresh diver, 41.8
after one hour at the surface, and within seconds of fresh after three. How much
a first dive costs depends on which compartments control the second: a short,
deep second dive is limited by fast compartments, which clear within the hour,
while a long, shallow one is limited by slower compartments that remember.

### What carries over

| State | Over a surface interval |
|---|---|
| Tissue tensions | Off-gas towards surface equilibrium at each compartment's half-time. The slowest takes days to clear fully. |
| CNS clock | Halves every 90 minutes. |
| OTU | Unchanged. It is a daily budget; tracking it across days is up to the caller. |
| Gradient reference | Cleared. |

### Breathing something other than air at the surface

`surface_interval` assumes air. `surface_interval_on(duration, gas)` takes the
gas: oxygen on the boat, or nitrox between dives. A gas that delivers more than
0.5 bar of oxygen at the surface charges the oxygen clocks for the interval,
which pure oxygen does; below that the CNS clock decays as it does on air.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut on_air = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    on_air.record(Meters::new(30), Minutes::new(20), Gas::AIR)?;
    let mut on_oxygen = on_air;

    let half_hour = Minutes::new(30);
    on_air.surface_interval(half_hour)?;
    on_oxygen.surface_interval_on(half_hour, Gas::OXYGEN)?;

    // Less nitrogen left, more oxygen exposure taken on.
    assert!(on_oxygen.tissues().nitrogen()[8] < on_air.tissues().nitrogen()[8]);
    assert!(on_oxygen.oxygen().cns_percent() > on_air.oxygen().cns_percent());
    Ok(())
}
```

### Time at another pressure

`surface_interval_at(ambient, duration, gas)` is an interval at an absolute
pressure other than the site's: a flight, at cabin pressure, or a drive over a
pass. The tissues off-gas towards that pressure. It records what happened; it
does not say the trip was permitted, for which see
[Altitude after diving](#altitude-after-diving).

## Between dives without an interval

If the device was off, or the interval is unknown, there are two honest options:

- Restore the last [snapshot](crate::guide::persistence) and apply the real elapsed time as a
  surface interval, if a clock kept running.
- If the elapsed time is genuinely unknown, do not guess a long one. Assuming
  less surface time than really passed is the conservative error.

Starting a fresh `DecoModel::new` for a second dive discards the residual
loading and is the wrong answer unless the interval was long enough to clear it.

## Altitude after diving

`permits_altitude(altitude)` reports whether the model's ceiling, as a pressure,
allows going to an altitude: flying, or driving over a pass on the way home.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    assert!(model.permits_altitude(Meters::new(2400)));

    model.record(Meters::new(30), Minutes::new(10), Gas::AIR)?;
    model.record_transit(Meters::new(30), Meters::ZERO, Minutes::new(3), Gas::AIR)?;

    // Clear to surface, but not to go straight up to cabin altitude.
    assert!(!model.in_decompression());
    assert!(!model.permits_altitude(Meters::new(2400)));

    // How long until the model would allow it.
    let wait = model.time_to_altitude(Meters::new(2400))?;
    assert!(wait.is_some_and(|wait| wait > Minutes::ZERO));
    Ok(())
}
```

`time_to_altitude` is the wait at the surface, on air, after which
`permits_altitude` says yes and goes on saying it. It is `None` where even a diver
settled at this surface would be refused.

<div class="warning">

Both answer what the *model* permits. That is not the same question as what is
wise: agency guidance on flying after diving comes from chamber trials rather
than from any dissolved gas model, and recommends waiting far longer than these
will report. **Do not use either to clear a flight.**

</div>

`ceiling_pressure()` gives the underlying figure: the lowest ambient pressure
the loading tolerates, not clamped at the surface. `atmospheric_pressure`
converts an altitude to a pressure for comparison.

## Diving at altitude

A dive in a mountain lake needs an [environment](crate::Environment) with the lower
surface pressure:

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let lake = Environment::fresh_at_altitude(Meters::new(1800))?;
    let model = DecoModel::new(lake, Variant::C, GradientFactors::MODERATE);

    assert!(model.environment().surface_pressure() < Bar::STANDARD_ATMOSPHERE);
    Ok(())
}
```

`DecoModel::new` starts the diver equilibrated with the site's surface pressure.
A diver who has just arrived from sea level still carries most of the nitrogen
they had there, and their no-stop times are shorter for it.
`DecoModel::arrived_from` starts them with that loading:

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let lake = Environment::fresh_at_altitude(Meters::new(2000))?;
    let (variant, gf) = (Variant::C, GradientFactors::MODERATE);

    // Drove up from the coast three hours ago.
    let arrived = DecoModel::arrived_from(
        lake,
        variant,
        gf,
        Bar::STANDARD_ATMOSPHERE,
        Minutes::new(180),
    )?;
    let local = DecoModel::new(lake, variant, gf);
    assert!(arrived.tissues().nitrogen()[15] > local.tissues().nitrogen()[15]);
    Ok(())
}
```

### Moving a loaded diver

`set_environment` moves the diver to another site and keeps their tissue
loading and oxygen exposure: a morning in the sea, then a mountain lake in the
afternoon. Depths and ceilings are reported against the new surface pressure
and water density from then on.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(25), Minutes::new(20), Gas::AIR)?;
    model.surface_interval(Minutes::new(90))?;
    let at_sea = model.surface_supersaturation();

    model.set_environment(Environment::fresh_at_altitude(Meters::new(1800))?)?;
    // The same loading is closer to its limits under less atmosphere.
    assert!(model.surface_supersaturation() > at_sea);
    Ok(())
}
```

A diver taken up too soon can owe decompression on arrival, with nowhere to
do it. `in_decompression` reports that, and `permits_altitude` asks the
question before the trip. Neither is advice on when to travel.

## Related

- [`DecoModel`](crate::DecoModel) — `surface_interval`, `surface_interval_on`,
  `surface_interval_at`, `set_environment`, `arrived_from`, `permits_altitude`,
  `time_to_altitude`
- [`Environment`](crate::Environment) — altitude and water density
- [Persistence](crate::guide::persistence) — keeping state between dives
