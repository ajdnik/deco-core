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
    cns_percent: f64,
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
        Ndl::Unlimited | Ndl::AlreadyInDecompression => None,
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
    let tick = Minutes::from_secs(2.0);
    let mut display = on_sample(&mut model, Meters::new(30.0), tick, Gas::AIR)?;
    for _ in 1..300 {
        display = on_sample(&mut model, Meters::new(30.0), tick, Gas::AIR)?;
    }

    assert_eq!(display.ceiling, Meters::ZERO);
    assert!(display.no_stop.is_some());
    assert!(display.cns_percent >= 0.0);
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
    let tick = Minutes::from_secs(2.0);
    let mut last_good = Meters::ZERO;

    for reading in [10.0, 10.2, f64::NAN, 10.5] {
        let depth = Meters::new(reading);
        match model.record(depth, tick, Gas::AIR) {
            Ok(()) => last_good = depth,
            // Sensor glitch: charge the interval at the last good depth instead.
            Err(Error::InvalidInput(_)) => model.record(last_good, tick, Gas::AIR)?,
            Err(other) => return Err(other),
        }
    }

    assert_eq!(last_good, Meters::new(10.5));
    Ok(())
}
```

## Gas switches

The model has no notion of a "current gas". Pass whichever gas the diver is
breathing on each call. A switch is simply a different argument on the next
sample.

For a rebreather, compute the loop gas at the current depth each sample. See
[`Rebreather`](crate::Rebreather).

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
    let depth = Meters::new(40.0);
    model.record(depth, Minutes::new(25.0), Gas::AIR)?;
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

The cost of one plan is bounded by `AscentConfig::max_iterations`. On a slow
processor, lower it and treat `PlanError::BudgetExceeded` as "no schedule this
tick". See [`DecoModel::plan_ascent`](crate::DecoModel::plan_ascent).

## Cost per sample

| Call | Work |
|---|---|
| `record` | 32 exponentials (16 compartments, two gases) plus a validation pass. |
| `ceiling` | A 30-step bisection per compartment: under a thousand floating point operations. |
| `no_decompression_limit` | Up to 32 sampled bottom times, stopping at the first that owes a stop, then a 30-step bisection; each is a trial `record` and ceiling on a copy. Deep, short limits are found in the first few samples. Worth running less often than every tick on a small processor. |
| `no_decompression_limit_within` | The same over a shorter horizon. A computer that displays at most 99 minutes can pass 99 and skip the long samples. |
| `plan_ascent` | Per stop, about `2 * log2(minutes)` trial holds, each one `record` and one ceiling on a copy. |

`cargo bench` measures these on the host.

## Surviving a power cycle

Save `model.snapshot()` to non-volatile storage periodically and restore it on
start-up. See [Persistence](crate::guide::persistence).

## Related

- [`DecoModel`](crate::DecoModel) — the full API
- [Repetitive Dives and Altitude](crate::guide::repetitive_dives) — what to do at the surface
