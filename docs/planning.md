A worked 45 m trimix dive, from gas plan to schedule.

<div class="warning">

**Not certified for use as life support.** The numbers on this page illustrate
the API. Do not plan or conduct a dive with them.

</div>

## The dive

A 45 m dive for 20 minutes on 21/35 trimix, with EAN50 and oxygen for
decompression, at gradient factors 40/85. This is the dive in the repository's
example:

```sh
cargo run --example plan_trimix_dive
```

The sections below build it up step by step.

## Step 1: Check the gases

Each gas has a maximum operating depth, which depends on the oxygen limit in
force: 1.4 bar while working, 1.6 bar while resting at a stop.

```rust
use deco_core::{Gas, MAX_PPO2_DECO, MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR};

fn main() -> Result<(), deco_core::GasError> {
    let bottom_mix = Gas::from_percent(21, 35)?;

    for gas in [bottom_mix, Gas::EAN50, Gas::OXYGEN] {
        let working = gas.max_operating_depth(MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR);
        let deco = gas.max_operating_depth(MAX_PPO2_DECO, SALT_WATER_M_PER_BAR);
        if let (Some(working), Some(deco)) = (working, deco) {
            println!(
                "{}/{}  MOD {working:.1} working, {deco:.1} at a stop",
                gas.o2().as_percent(),
                gas.he().as_percent(),
            );
        }
    }
    Ok(())
}
```

```text
21/35  MOD 56.7 m working, 66.2 m at a stop
50/0  MOD 18.0 m working, 22.0 m at a stop
100/0  MOD 4.0 m working, 6.0 m at a stop
```

The bottom mix is good to 56.7 m while working, comfortably past the 45 m
target. EAN50 becomes usable at 22 m and oxygen at 6 m.

Oxygen is one of three limits on a bottom mix. The other two are how narcotic it is
and how dense:

```rust
use deco_core::{Environment, Gas, MAX_PPO2_WORKING, Meters, Narcotic, SALT_WATER_M_PER_BAR};

fn main() -> Result<(), deco_core::GasError> {
    let bottom = Meters::new(45);
    let bottom_mix = Gas::from_percent(21, 35)?;
    // Authorities differ on whether oxygen counts, so say which you follow.
    let narcotic = Narcotic::NitrogenAndOxygen;

    let end = bottom_mix.equivalent_narcotic_depth(bottom, narcotic, SALT_WATER_M_PER_BAR);
    println!("as narcotic as air at {end:.1}");

    let density = bottom_mix.density(Environment::SEA_LEVEL_SALT.ambient_at(bottom));
    println!("{density} g/m³");

    // Or start from the limits and ask for the mix.
    let best = Gas::best_mix(
        bottom,
        MAX_PPO2_WORKING,
        Meters::new(30),
        narcotic,
        SALT_WATER_M_PER_BAR,
    );
    if let Some(best) = best {
        println!("best mix {}/{}", best.o2().as_percent(), best.he().as_percent());
    }
    Ok(())
}
```

```text
as narcotic as air at 25.8 m
4968 g/m³
best mix 25/27
```

Anthony and Mitchell recommend a density under 5.2 g/L, which is 5200 g/m³,
and never above 6.2 g/L.
`best_mix` does not look at density, so check the mix it gives.

## Step 2: Descend and spend the bottom time

A planner projects moves that have not happened yet, so the descent uses
`record_transit`. The bottom phase is at constant depth, so it uses `record`.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let bottom = Meters::new(45);
    let bottom_mix = Gas::from_percent(21, 35)?;

    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::from_percent(40, 85)?,
    );

    // Descend at 20 m/min.
    model.record_transit(Meters::ZERO, bottom, Minutes::from_secs(135), bottom_mix)?;
    assert!(!model.in_decompression());

    // Twenty minutes on the bottom.
    model.record(bottom, Minutes::new(20), bottom_mix)?;
    assert!(model.in_decompression());

    println!(
        "ceiling {:.1}, CNS {:.0}%, OTU {:.0}",
        model.ceiling(),
        model.oxygen().cns_percent(),
        model.oxygen().otu(),
    );
    Ok(())
}
```

On arrival there are about 3 minutes of no-stop time. After 20 minutes the
ceiling is at 18.3 m, with the CNS clock at 9% and 26 OTU.

This is the long way round, and what a dive computer has to do. To plan a dive from
start to finish, use [a whole dive in one call](#a-whole-dive-in-one-call).

## Step 3: Plan the ascent

Hand the planner every gas carried. It picks the richest usable one at each
depth.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let bottom = Meters::new(45);
    let bottom_mix = Gas::from_percent(21, 35)?;
    let gases = [bottom_mix, Gas::EAN50, Gas::OXYGEN];

    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::from_percent(40, 85)?,
    );
    model.record_transit(Meters::ZERO, bottom, Minutes::from_secs(135), bottom_mix)?;
    model.record(bottom, Minutes::new(20), bottom_mix)?;

    let mut stops = [Stop::default(); 24];
    let plan = model.plan_ascent(bottom, &gases, &AscentConfig::default(), &mut stops)?;

    for stop in plan.stops {
        println!(
            "{:>4.0}  {:>3.0}  on {}/{}",
            stop.depth,
            stop.duration,
            stop.gas.o2().as_percent(),
            stop.gas.he().as_percent(),
        );
    }
    println!("stop time {:.0}, time to surface {:.0}", plan.stop_time, plan.time_to_surface);

    assert_eq!(plan.stops.len(), 5);
    assert_eq!(plan.stops.last().map(|stop| stop.gas), Some(Gas::OXYGEN));
    Ok(())
}
```

```text
  15 m    1 min  on 50/0
  12 m    1 min  on 50/0
   9 m    2 min  on 50/0
   6 m    4 min  on 100/0
   3 m    6 min  on 100/0
stop time 14 min, time to surface 19 min
```

Two things to read off the schedule:

- **The first stop is at 15 m, not 18.3 m.** The ceiling was 18.3 m on the
  bottom, but the diver off-gasses on the way up. By the time they reach 21 m
  and 18 m the ceiling has already lifted, so those stops come out at zero
  minutes and are not written.
- **Gas switches happen by themselves.** EAN50 is picked from 21 m and oxygen
  from 6 m, because they are the richest gases within their MOD there. A
  switch does not wait for a stop: the diver passes 21 m on the way to the
  first stop at 15 m and is on EAN50 from there.

## Step 4: See what conservatism costs

Because the model is `Copy` and planning does not modify it, comparing settings
is a matter of copying the model and changing one thing.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let bottom = Meters::new(45);
    let bottom_mix = Gas::from_percent(21, 35)?;
    let gases = [bottom_mix, Gas::EAN50, Gas::OXYGEN];

    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record_transit(Meters::ZERO, bottom, Minutes::from_secs(135), bottom_mix)?;
    model.record(bottom, Minutes::new(20), bottom_mix)?;

    let mut previous = Minutes::ZERO;
    for gf in [
        GradientFactors::RAW,
        GradientFactors::MODERATE,
        GradientFactors::CONSERVATIVE,
    ] {
        let mut what_if = model;
        what_if.set_gradient_factors(gf);

        let mut stops = [Stop::default(); 24];
        let plan = what_if.plan_ascent(bottom, &gases, &AscentConfig::default(), &mut stops)?;
        println!(
            "GF {:.0}/{:.0}: {} stops, TTS {:.0}",
            gf.low().as_percent(),
            gf.high().as_percent(),
            plan.stops.len(),
            plan.time_to_surface,
        );

        assert!(plan.time_to_surface > previous);
        previous = plan.time_to_surface;
    }
    Ok(())
}
```

| Gradient factors | Stops | Stop time | Time to surface |
|---|---|---|---|
| 100/100 | 3 | 9 min | 14 min |
| 40/85 | 5 | 14 min | 19 min |
| 30/70 | 6 | 19 min | 24 min |

> **Note:** This comparison changes the factors after the bottom phase was recorded at
> 40/85, exactly as the example does. The [gradient reference](crate::guide::gradient_factors)
> therefore reflects the 40/85 loading. To compare whole dives at different
> settings, build a separate model for each and replay the dive.

## Variations

### A 6 m last stop

Many divers prefer to finish on oxygen at 6 m rather than 3 m.

```rust
use deco_core::{AscentConfig, Meters};

fn main() {
    let config = AscentConfig::default().with_last_stop(Meters::new(6));
    assert!(config.validate().is_ok());
}
```

The planner then discharges the whole remaining obligation at 6 m before
surfacing.

### A slower ascent

```rust
use deco_core::{AscentConfig, Meters};

fn main() {
    let config = AscentConfig::default().with_ascent_rate(Meters::new(9));
    assert_eq!(config.ascent_rate(), Meters::new(9));
}
```

### Lost decompression gas

To see the schedule without a gas, leave it out of the list. Planning on the
bottom mix alone shows the contingency.

### A whole dive in one call

[`DecoModel::plan_dive`](crate::DecoModel::plan_dive) takes the levels of a dive and
does steps 2 and 3 together:

```rust
use deco_core::prelude::*;
use deco_core::{DiveConfig, Level};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::from_percent(40, 85)?,
    );
    let bottom_mix = Gas::from_percent(21, 35)?;
    let levels = [
        Level::new(Meters::new(45), Minutes::new(20), bottom_mix),
        Level::new(Meters::new(30), Minutes::new(10), bottom_mix),
    ];
    let gases = [bottom_mix, Gas::EAN50, Gas::OXYGEN];
    let mut stops = [Stop::default(); 16];
    let dive = model.plan_dive(&levels, &gases, &DiveConfig::default(), &mut stops)?;

    println!(
        "{:.0} on the bottom, {:.0} in all, {:.0}% CNS",
        dive.bottom_time,
        dive.run_time,
        dive.after.oxygen().cns_percent(),
    );
    Ok(())
}
```

- The time at a level includes getting there, so 20 minutes at 45 m is a little less at
  depth than in step 2.
- Every gas is checked wherever it is breathed before the ascent, against 1.4 bar unless
  [`DiveConfig::with_max_ppo2`](crate::DiveConfig::with_max_ppo2) says otherwise. Step 2
  leaves that to you.
- `dive.after` is the diver at the surface. Record a surface interval on it and plan the
  next dive from there.

[`DecoModel::plan_loop_dive`](crate::DecoModel::plan_loop_dive) is the same for a
rebreather.

[`DecoModel::dive_gas`](crate::DecoModel::dive_gas) adds up the gas that dive takes, in
litres at 1 bar for each gas in the list. The gas of every level has to be in the list.
With the names from above:

```rust
# use deco_core::prelude::*;
# use deco_core::{DiveConfig, Level};
use deco_core::{BreathingRates, Liters};

# fn main() -> Result<(), Box<dyn std::error::Error>> {
# let model = DecoModel::new(
#     Environment::SEA_LEVEL_SALT,
#     Variant::C,
#     GradientFactors::from_percent(40, 85)?,
# );
# let bottom_mix = Gas::from_percent(21, 35)?;
# let levels = [
#     Level::new(Meters::new(45), Minutes::new(20), bottom_mix),
#     Level::new(Meters::new(30), Minutes::new(10), bottom_mix),
# ];
# let gases = [bottom_mix, Gas::EAN50, Gas::OXYGEN];
// 20 litres a minute until the ascent, and 15 on the way up.
let rates = BreathingRates::new(Liters::new(20), Liters::new(15));
let mut used = [Liters::ZERO; 3];
model.dive_gas(&levels, &gases, &DiveConfig::default(), &rates, &mut used)?;
# assert!(used.iter().all(|gas| *gas > Liters::ZERO));
# Ok(())
# }
```

That is the gas for a dive that goes to plan. It has no reserve in it, and nothing for a
second diver who has run out.

## Ascent policy

The defaults are the common technical ones. These settings change them:

| Setting | What it does |
|---|---|
| `with_ascent_rate_above` | A different rate shallower than a depth, up to three times over: 9 m/min at depth, 6 from 21 m, 3 from 9 m. A zone takes effect from the first stop depth at or below the depth given. |
| `with_surfacing_rate` | A different rate from the last stop to the surface. Many divers take the last few metres at 3 m/min or slower. |
| `with_gas_switch_minutes` | Holds at least this long wherever the breathing gas changes, even where the ceiling asks for no stop. |
| `with_min_ppo2` | The least oxygen a gas may deliver where it is breathed, 0.16 bar by default. |
| `with_oxygen_breaks` | Breaks from a rich stop gas onto a lean one: so many minutes on, so many off, in turn. |
| `with_require_below_ceiling` | Refuses a start above the ceiling instead of planning from it. |

### Oxygen breaks

Long stops on oxygen are commonly broken up, 12 minutes on and 6 off for
instance, to hold down the oxygen exposure. `with_oxygen_breaks(on, off)` plans
them.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let bottom = Meters::new(60);
    let mix = Gas::from_percent(18, 45)?;
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(bottom, Minutes::new(30), mix)?;

    let gases = [mix, Gas::EAN50, Gas::OXYGEN];
    let config = AscentConfig::default().with_oxygen_breaks(12, 6);
    let mut stops = [Stop::default(); 32];
    let plan = model.plan_ascent(bottom, &gases, &config, &mut stops)?;

    let last = plan.stops.last().ok_or("a stop")?;
    // One entry for the stop: its whole time, and how much of that is break.
    assert_eq!(last.gas, Gas::OXYGEN);
    assert_eq!(last.break_gas, Some(mix));
    assert!(last.break_minutes < last.duration);
    Ok(())
}
```

- **What the schedule shows.** A stop stays one entry. `duration` is all the
  time at that depth, `break_minutes` is how much of it is on the break gas,
  and `break_gas` names it. The stop starts on its own gas and alternates.
- **Break time is not free.** It is planned on the gas actually breathed, which
  clears inert gas more slowly. A stop with breaks is longer than the same stop
  without, and the planner finds that length, not the unbroken one plus the
  breaks.
- **Where breaks are taken.** At stops whose gas delivers at least
  `break_above_ppo2` there, 1.3 bar unless set, which covers oxygen at 6 m and
  3 m. The break gas is the leanest gas in the list usable at that depth; if
  there is none, that stop has no breaks. A stop no longer than the `on` period
  never reaches one.
- **Loop ascents** take no breaks: a loop holds its setpoint.

### Hypoxic mixes

A gas is only chosen where it delivers at least `min_ppo2` at the true ambient
pressure, and a travel gas has to stay breathable to the end of its leg. A
10/50 bottom mix delivers 0.16 bar at 6 m and 0.10 bar at the surface, so the
planner drops it for something richer by 6 m. If the list holds nothing
breathable at some depth the plan fails with `PlanError::NoBreathableGas`
rather than taking the diver somewhere they would pass out.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let bottom = Meters::new(60);
    let hypoxic = Gas::from_percent(10, 50)?;
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(bottom, Minutes::new(15), hypoxic)?;

    let config = AscentConfig::default();
    let mut stops = [Stop::default(); 32];
    let alone = model.plan_ascent(bottom, &[hypoxic], &config, &mut stops);
    assert_eq!(alone.unwrap_err(), PlanError::NoBreathableGas);

    let gases = [hypoxic, Gas::EAN50, Gas::OXYGEN];
    let plan = model.plan_ascent(bottom, &gases, &config, &mut stops)?;
    assert!(plan.stops.iter().all(|stop| stop.depth > Meters::new(6) || stop.gas != hypoxic));
    Ok(())
}
```

### A ceiling that deepens on the way up

The first stop is chosen from the ceiling at the moment the diver leaves, and
that is usually safe because the diver off-gasses on the way. On a slow ascent
from a short deep dive it is not: slower compartments are still loading, and
the ceiling on arrival can be deeper than the one the diver set off with. The
planner checks the ceiling at the end of every leg before committing to it,
and ends the leg at a deeper stop if it has to.

### Starting above the ceiling

A diver who has gone above their ceiling still needs a schedule, so by default
the planner provides one. It returns the diver to the first stop at
`ascent_rate`, carries on from there, and sets
`AscentSummary::started_above_ceiling`. The stops are what the model asks for
from that state. Nothing is added for the excursion, and procedures for omitted
decompression are outside the model. Use `with_require_below_ceiling(true)` to
get `PlanError::AboveCeiling` instead, which suits a planner where a start
above the ceiling means a wrong input.

## Closed circuit

A dive on a rebreather is recorded with `record_loop` and `record_loop_transit`
and its ascent planned with `plan_loop_ascent`. There is no gas list: the diver
breathes the loop at its setpoint all the way up, and each stop reports the mix
the loop holds at that depth.

```rust
use deco_core::prelude::*;
use deco_core::Rebreather;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    let diluent = Gas::from_percent(18, 45)?;
    let ccr = Rebreather::new(Bar::from_millibar(1300), diluent)?;
    let bottom = Meters::new(60);
    model.record_loop_transit(Meters::ZERO, bottom, Minutes::new(3), &ccr)?;
    model.record_loop(bottom, Minutes::new(25), &ccr)?;

    let config = AscentConfig::default();
    let mut stops = [Stop::default(); 24];
    let on_loop = model.plan_loop_ascent(bottom, &ccr, &config, &mut stops)?;
    let loop_time = on_loop.time_to_surface;

    // The bailout: the same tissues, surfaced on open circuit.
    let carried = [diluent, Gas::EAN50, Gas::OXYGEN];
    let bailout = model.plan_ascent(bottom, &carried, &config, &mut stops)?;
    assert!(loop_time > Minutes::ZERO && bailout.time_to_surface > Minutes::ZERO);
    Ok(())
}
```

`cargo run --example rebreather_dive` prints a dive like this one.

**Bailout.** The tissues do not care how they were loaded, so a bailout plan is
`plan_ascent` on the same model with the open-circuit gases carried. Run both
and the diver knows what each way up costs.

**Depth changes.** On a loop the oxygen fraction changes all the way along a
descent or ascent, so `record_transit` with one gas is wrong for it.
`record_loop_transit` is exact: while the setpoint is held the inert gas
pressure in the lungs is ambient less water vapour less the setpoint, which is
linear in ambient pressure and so has a closed-form solution. The leg is split
where the loop turns to pure oxygen near the surface, and where it turns to
plain diluent at depth.

**No-stop time.** `loop_no_decompression_limit(depth, &ccr)` is how much longer the
diver may stay on the loop at its present setpoint. A bailout usually has a shorter limit:
ask `no_decompression_limit` with the bailout gas.

**Raising the setpoint.** `with_setpoint_from(depth, setpoint)` runs the loop
at another setpoint at and shallower than a depth, up to three times over: 1.3
bar at depth and 1.6 from 6 m is `with_setpoint_from(Meters::new(6),
Bar::from_millibar(1600))`. The rebreather passed to the planner supplies the diluent and
the setpoint at depth. A change takes effect from the first stop depth at or
above the depth given, so the richer setpoint is never run deeper than asked.

**Limits.** The plan fails with `NoBreathableGas` if a setpoint is below
`min_ppo2`, and with `NoGasWithinMod` if the loop would hold more than
`max_ppo2` at the deepest depth a setpoint is run at: the starting depth for
the one in force there, and its own change depth for each one after. That
means a setpoint or the diluent is too rich for that depth.

**A step at a time.** `loop_ascent_planner` returns a `LoopAscentPlanner`,
whose `step()` takes no gas list.

## Long exposures

A stop is capped at 600 minutes by default, and a plan that needs a longer one
fails with `PlanError::StopTooLong`. Raise the cap for exposures of many hours:

```rust
use deco_core::prelude::*;

fn main() -> Result<(), PlanError> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    // Twenty-four hours at 30 m on air.
    model.record(Meters::new(30), Minutes::new(24 * 60), Gas::AIR)?;

    let config = AscentConfig::default().with_max_stop_minutes(deco_core::MAX_STOP_MINUTES);
    let mut stops = [Stop::default(); 16];
    let plan = model.plan_ascent(Meters::new(30), &[Gas::AIR], &config, &mut stops)?;
    assert!(plan.stop_time > Minutes::new(600));
    Ok(())
}
```

The cost of planning does not grow with the length of the schedule in any way
that matters: a stop's length is found by doubling and halving, not by stepping
a minute at a time.

That the planner returns a schedule is not evidence the schedule is sound.
ZH-L16's slowest compartment has a 635 minute half-time, and the dives its
limits were derived from lasted hours, not days. A diver who has spent a day at
depth is close to saturated, and saturation decompression is practised with
much slower ascents than any M-value model of this kind produces. Treat
schedules for exposures beyond a few hours as extrapolation.

## What the planner does not do

- It does not plan gas reserves or cylinders. `dive_gas` gives the litres that a dive
  takes when it goes to plan, and [`gas_used`](crate::gas_used) those for one pressure
  and time.
- It does not check narcotic depth or gas density. A mix is chosen on oxygen
  alone. [`Gas`](crate::Gas) works out both.

## Related

- [`DecoModel::plan_ascent`](crate::DecoModel::plan_ascent) — the API reference
- [`Gas`](crate::Gas) — maximum operating depth, narcotic depth, density and best mix
- [Gradient Factors](crate::guide::gradient_factors)
