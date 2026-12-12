# Ascent Planning

> Turning a ceiling into a schedule of stops

## Overview

`DecoModel::plan_ascent` computes the decompression schedule for surfacing from
a depth. It takes the model by shared reference and works on a copy, so a
planner running on a dive computer cannot corrupt the tissue state the diver is
relying on.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), PlanError> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)?;

    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let mut stops = [Stop::default(); 16];
    let plan = model.plan_ascent(
        Meters::new(40.0),
        &gases,
        &AscentConfig::default(),
        &mut stops,
    )?;

    for stop in plan.stops {
        println!("{:.0} for {:.0}", stop.depth, stop.duration);
    }
    println!("TTS {:.0}", plan.time_to_surface);
    Ok(())
}
```

## plan_ascent

`model.plan_ascent(from_depth, gases, config, out)` returns
`Result<AscentSummary, PlanError>`.

| Parameter | Type | Description |
|---|---|---|
| `from_depth` | `Meters` | The depth the ascent starts from. Must not be above the current ceiling. |
| `gases` | `&[Gas]` | Every gas the diver carries. Must not be empty. |
| `config` | `&AscentConfig` | Ascent settings. Validated before planning. |
| `out` | `&mut [Stop]` | Buffer the stops are written into. |

### How it works

1. Round the ceiling up to the next stop increment, never shallower than
   `last_stop` unless the surface is reachable.
2. Travel there at `ascent_rate`, on the richest gas usable at the depth being
   left. Travel is integrated with Schreiner's equation.
3. Switch to the richest gas usable at the stop, and hold one minute at a time
   until the ceiling lifts past the next increment. From the last stop the next
   move is the surface, so the whole remaining obligation is discharged there.
4. Repeat until the diver surfaces.

Stops that come out at zero minutes are not written. They are increments the
ceiling had already lifted past by the time the diver arrived, which is common
near the start of an ascent, and is why a schedule rarely begins at the depth
the ceiling predicted while the diver was still on the bottom.

### Gas selection

At each depth the planner picks the gas with the highest oxygen fraction whose
maximum operating depth, at `max_ppo2`, is not exceeded by more than
`gas_switch_tolerance`. This uses upper MOD only. It does not check minimum
oxygen pressure, so it will not stop you listing a hypoxic mix. See [Gas](gas).

### On error

Discard the output buffer. It may contain an incomplete prefix of the attempted
schedule. The model itself is never modified.

## AscentConfig

Settings for the ascent. Fields are private: start from
`AscentConfig::default()`, adjust with `with_*` methods, and read values back
with the same-named getter.

```rust
use deco_core::{AscentConfig, Meters};

fn main() {
    let config = AscentConfig::default()
        .with_ascent_rate(9.0)
        .with_last_stop(Meters::new(6.0));

    assert_eq!(config.last_stop(), Meters::new(6.0));
    assert!(config.validate().is_ok());
}
```

| Setting | Type | Default | Description |
|---|---|---|---|
| `stop_interval` | `Meters` | 3 m | Spacing between stops. |
| `last_stop` | `Meters` | 3 m | Shallowest stop the planner will schedule. Some divers prefer 6 m. |
| `ascent_rate` | `f64` | 10 | Metres per minute. 10 is the common technical figure; recreational training caps it at 18. |
| `max_ppo2` | `Bar` | 1.6 bar | Oxygen partial pressure limit used when choosing decompression gases. |
| `gas_switch_tolerance` | `Meters` | 0.3 m | How far past its MOD a gas may still be selected. |
| `max_iterations` | `u32` | 10 000 | Total loop iterations, including one-minute holds. |

Each setting has a getter (`config.stop_interval()`) and a builder
(`config.with_stop_interval(..)`).

### validate

`config.validate()` returns `Result<(), Error>`. `plan_ascent` calls it for you;
call it yourself to reject a user-edited configuration early.

It fails with `Error::InvalidInput(field)` naming the first setting out of
range:

| Field | Rejected when |
|---|---|
| `Field::StopInterval` | Not finite and positive. |
| `Field::AscentRate` | Not finite and positive. |
| `Field::MaxPpo2` | Not finite and positive. |
| `Field::LastStop` | Not finite and positive. |
| `Field::GasSwitchTolerance` | Negative or not finite. |
| `Field::MaxIterations` | Zero, or above `MAX_PLAN_ITERATIONS`. |

### Why a gas switch tolerance

With the conventional 10 m per bar, oxygen's MOD at 1.6 bar is exactly 6 m. With
a physically derived seawater density it is 5.94 m, so a strict comparison
rejects oxygen at the 6 m stop, pushes the switch to 3 m, and adds a great deal
of decompression. The tolerance, 10% of a stop increment by default, keeps
oxygen usable at 6 m. Subsurface applies the same allowance as a rounding rule.

Pass `Meters::ZERO` for a strict comparison.

## AscentSummary

What an ascent came to. `#[non_exhaustive]`.

| Field | Type | Description |
|---|---|---|
| `stops` | `&[Stop]` | The stops written, in ascent order: the filled prefix of `out`. |
| `time_to_surface` | `Minutes` | Total time from leaving the bottom to the surface, stops and travel together. The TTS a dive computer displays. |
| `stop_time` | `Minutes` | Time spent stopped, excluding travel. |

An ascent with no obligation returns an empty `stops` and a `time_to_surface`
that is travel only.

## Stop

One decompression stop. `#[non_exhaustive]`, so build buffers with
`Stop::default()`.

| Field | Type | Description |
|---|---|---|
| `depth` | `Meters` | Depth of the stop. |
| `duration` | `Minutes` | How long to remain there. Whole minutes. |
| `gas` | `Gas` | The gas the planner selected for this stop. |

## PlanError

| Variant | Meaning |
|---|---|
| `Calculation(Error)` | Invalid input or numerical failure. Includes an invalid `AscentConfig`. |
| `AboveCeiling` | `from_depth` is above the model's ceiling. |
| `NoGases` | The gas list was empty. |
| `NoGasWithinMod` | No gas in the set met the upper MOD limit at some ascent depth. |
| `BufferTooSmall` | The schedule needed more stops than `out` had room for. Retry with a larger buffer. |
| `BudgetExceeded` | The iteration budget was exhausted. |
| `StopTooLong` | A stop ran past the internal cap of 600 minutes without the ceiling lifting. |
| `NoProgress` | Floating point arithmetic prevented progress. |

`BudgetExceeded` and `StopTooLong` are computational limits, not physiological
conclusions.

`PlanError` implements `From<Error>`, so `?` works on model calls inside a
function returning `Result<_, PlanError>`.

## Sizing the buffer

The planner never allocates, so you choose the capacity. A stop every 3 m from
the first stop to the surface is the upper bound: 16 slots cover a first stop at
48 m. If the buffer is too small the call fails with `BufferTooSmall` rather
than truncating the schedule.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)?;

    let mut too_small = [Stop::default(); 1];
    let result = model.plan_ascent(
        Meters::new(40.0),
        &[Gas::AIR],
        &AscentConfig::default(),
        &mut too_small,
    );
    assert_eq!(result.unwrap_err(), PlanError::BufferTooSmall);
    Ok(())
}
```

## Bounded cost

Each iteration is one ceiling evaluation plus at most one minute of model time.
`max_iterations` caps the total, and `MAX_PLAN_ITERATIONS` (100 000) caps what
`max_iterations` may be set to, so one planning call has a fixed worst-case
cost regardless of configuration.

## next_stop_depth

`next_stop_depth(ceiling, interval)` returns `Meters`: a ceiling rounded up
(deeper) to the next stop increment.

```rust
use deco_core::{Meters, next_stop_depth};

fn main() {
    let stop = next_stop_depth(Meters::new(7.2), Meters::new(3.0));
    assert_eq!(stop, Meters::new(9.0));
}
```

## Related

- [Planning a Dive](planning-a-dive) — a worked example
- [Gas](gas) — maximum operating depth and gas selection
- [DecoModel](deco-model) — the model being planned from
