The loop a dive computer runs each sample.

<div class="warning">

**Not certified for use as life support.** This guide shows how the API is
meant to be driven. It is not a design for a device a diver depends on.

</div>

## The sample loop

A dive computer reads its pressure sensor on a fixed tick. Each tick it tells
the model where the diver just was and on what gas, then reads back what to
display.

```rust
use deco_core::prelude::*;

/// What the screen shows.
struct Display {
    ceiling: Meters,
    no_stop: Option<Minutes>,
    cns_percent: Scalar,
}

fn on_sample(
    model: &mut DecoModel,
    depth: Meters,
    elapsed: Minutes,
    gas: Gas,
) -> Result<Display, Error> {
    model.record(depth, elapsed, gas)?;

    let no_stop = match model.no_decompression_limit(depth, gas)? {
        Ndl::Limit(time) | Ndl::BeyondHorizon(time) => Some(time),
        // No limit, already in decompression, or an outcome added later.
        _ => None,
    };

    Ok(Display {
        ceiling: model.ceiling(),
        no_stop,
        cns_percent: model.oxygen().cns_percent(),
    })
}

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    // Ten minutes at 30 m, sampled every two seconds.
    let tick = Minutes::from_secs(2);
    let mut display = on_sample(&mut model, Meters::new(30), tick, Gas::AIR)?;
    for _ in 1..300 {
        display = on_sample(&mut model, Meters::new(30), tick, Gas::AIR)?;
    }

    assert_eq!(display.ceiling, Meters::ZERO);
    assert!(display.no_stop.is_some());
    assert!(display.cns_percent >= Scalar::ZERO);
    Ok(())
}
```

## Why `record` is enough

`record` applies Haldane's equation, which assumes pressure is constant across
the interval. A diver is rarely perfectly still, but at a sample interval of a
second or two the depth change within one tick is negligible, so the assumption
is harmless.

`record_transit` (Schreiner's equation) is for projecting a move that has not
happened yet. See [The Decompression Model](crate::guide::model).

## Use the measured interval

Pass the time that actually elapsed since the previous sample, not the nominal
tick. `Minutes::from_secs` converts from the unit a timer gives you.

If samples are missed, do not skip them: record the gap, at the best depth
estimate available. Time the model does not hear about is exposure it does not
account for.

A zero duration is accepted and does nothing.

## Handle errors without losing state

A failed update leaves the model exactly as it was. A bad sensor reading
therefore cannot corrupt the tissue state; the caller decides what to do about
the missing interval.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let tick = Minutes::from_secs(2);
    let mut last_good = Meters::ZERO;

    for centimetres in [1000, 1020, 999_999, 1050] {
        let depth = Meters::from_cm(centimetres);
        match model.record(depth, tick, Gas::AIR) {
            Ok(()) => last_good = depth,
            // Sensor glitch: charge the interval at the last good depth instead.
            Err(Error::InvalidInput(_)) => model.record(last_good, tick, Gas::AIR)?,
            Err(other) => return Err(other),
        }
    }

    assert_eq!(last_good, Meters::from_cm(1050));
    Ok(())
}
```

## Feeding pressure instead of depth

The sensor measures pressure, and a depth is only that pressure put through an
assumed water density. `record_pressure` and `record_transit_pressure` take the
absolute pressure as measured, so the tissues are charged at what the diver was
actually exposed to, whatever the water. Keep the depth for the display.
`no_decompression_limit_pressure` gives the no-stop time from the same reading.

```rust
use deco_core::prelude::*;

fn on_pressure_sample(
    model: &mut DecoModel,
    ambient: Bar,
    elapsed: Minutes,
    gas: Gas,
) -> Result<Meters, Error> {
    model.record_pressure(ambient, elapsed, gas)?;
    // Depth is derived, for showing to the diver.
    Ok(model.environment().depth_at(ambient).non_negative())
}

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let depth = on_pressure_sample(&mut model, Bar::from_microbar(4_013_250), Minutes::from_secs(2), Gas::AIR)?;
    assert_eq!(depth, Meters::new(30));
    Ok(())
}
```

The pressure may be lower than the site's surface pressure. That is a diver in
an aircraft cabin or on a mountain road after the dive, and the model
off-gasses accordingly.

## How close to the limit

`supersaturation(ambient)` says how far the leading compartment is into its
M-value gradient at a pressure, as a fraction: 0 with nothing supersaturated,
1.0 on the raw Bühlmann limit. It is the quantity gradient factors cap, so it
reads directly against the diver's own setting.

| Readout | Call | Meaning |
|---|---|---|
| GF99 | `supersaturation(current_pressure)` | Where the diver is now. |
| SurfGF | `surface_supersaturation()` | Where they would be if they surfaced now. |

A diver owes decompression exactly when `surface_supersaturation()` is above
`gradient_factors().high()`.

## Gas switches

The model has no notion of a "current gas". Pass whichever gas the diver is
breathing on each call. A switch is simply a different argument on the next
sample.

For a rebreather, call `record_loop` (or `record_loop_pressure`) each sample
with the [`Rebreather`](crate::Rebreather) in use. A computer that reads the
oxygen cells can build one from the measured partial pressure each sample in
place of the setpoint.

## Showing a schedule

Planning is separate from recording and never modifies the model, so it can run
at whatever rate the processor allows: every sample, every few seconds, or on
demand.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), PlanError> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let depth = Meters::new(40);
    model.record(depth, Minutes::new(25), Gas::AIR)?;
    let before = model;

    let mut stops = [Stop::default(); 16];
    let plan = model.plan_ascent(depth, &[Gas::AIR], &AscentConfig::default(), &mut stops)?;

    if let Some(first) = plan.stops.first() {
        println!("next stop {:.0}, TTS {:.0}", first.depth, plan.time_to_surface);
    }

    // The live model is untouched.
    assert_eq!(model, before);
    Ok(())
}
```

The cost of one plan is bounded by `AscentConfig::max_iterations`. See
[`DecoModel::plan_ascent`](crate::DecoModel::plan_ascent).

### Spreading a plan across ticks

A long schedule can take longer to plan than there is to spare between
samples. [`AscentPlanner`](crate::AscentPlanner) does the same work a step at a
time: each step plans one travel leg or tries one stop length, so its cost does
not depend on the length of the schedule. Run a few steps each tick and show
the schedule when it finishes.

```rust
use deco_core::prelude::*;
use deco_core::{AscentPlanner, AscentStep};

/// Run up to `steps` steps. Returns the time to surface once the plan is done.
fn advance(
    planner: &mut AscentPlanner,
    gases: &[Gas],
    steps: u32,
) -> Result<Option<Minutes>, PlanError> {
    for _ in 0..steps {
        if let AscentStep::Surfaced(totals) = planner.step(gases)? {
            return Ok(Some(totals.time_to_surface));
        }
    }
    Ok(None)
}

fn main() -> Result<(), PlanError> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let depth = Meters::new(40);
    model.record(depth, Minutes::new(25), Gas::AIR)?;

    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let mut planner = model.ascent_planner(depth, &gases, &AscentConfig::default())?;

    // Four steps a tick; the model goes on being updated in between.
    let mut ticks = 0;
    let time_to_surface = loop {
        ticks += 1;
        assert!(ticks < 100);
        model.record(depth, Minutes::from_secs(2), Gas::AIR)?;
        if let Some(done) = advance(&mut planner, &gases, 4)? {
            break done;
        }
    };
    assert!(time_to_surface > Minutes::new(10));
    Ok(())
}
```

The planner holds its own copy of the model, taken when it was started. The
plan it finishes is for that moment, a few ticks old by the time it is shown,
which is the trade for not blocking. Start a new one when it completes.

The planner does not count its own steps. Each is bounded, and the caller
decides how many to allow in total; `plan_ascent` allows
`AscentConfig::max_iterations`.

## Cost per sample

| Call | Work |
|---|---|
| `record` | 32 exponentials (16 compartments, two gases) plus a validation pass. |
| `ceiling` | A 31-step bisection for each of the 16 compartments, in 32-bit integers, with no division inside the loop. |
| `no_decompression_limit` | Up to 32 sampled bottom times, stopping at the first that owes a stop, then a bisection down to the millisecond; each is a trial `record` and ceiling on a copy. Deep, short limits are found in the first few samples. Worth running less often than every tick on a small processor. |
| `loop_no_decompression_limit`, and the `_pressure` versions | The same as `no_decompression_limit`. |
| `no_decompression_limit_within` | The same over a shorter horizon. A computer that displays at most 99 minutes can pass 99 and skip the long samples. |
| `time_to_altitude` | 32 sampled waits, always all of them, then a bisection down to the millisecond; each is a trial `surface_interval` and ceiling on a copy. |
| `plan_ascent` | Per stop, about `2 * log2(minutes)` trial holds, each one `record` and one ceiling on a copy. |
| `AscentPlanner::step` | One travel leg (a ceiling, a pass over the gas list, and up to 64 trial transits, usually one or two) or one trial hold. |
| `supersaturation` | 16 M-value evaluations. |

`cargo bench` measures these on the host. For instruction counts on a Cortex-M0,
see [`tools/mcu`](https://github.com/ajdnik/deco-core/tree/main/tools/mcu).

## Surviving a power cycle

Save `model.snapshot()` to non-volatile storage periodically and restore it on
start-up. See [Persistence](crate::guide::persistence).

## Related

- [`DecoModel`](crate::DecoModel) — the full API
- [Repetitive Dives and Altitude](crate::guide::repetitive_dives) — what to do at the surface
