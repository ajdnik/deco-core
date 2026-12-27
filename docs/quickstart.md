Record a dive and plan the ascent.

<div class="warning">

**Not certified for use as life support.** This crate is a tested
implementation of a published model, written to be read and reasoned about.
Do not plan or conduct a dive with it.

</div>

## Create a model

A `DecoModel` starts as a diver at the surface, equilibrated on air. It needs
three settings:

- an [`Environment`](crate::Environment): surface pressure and water density
- a [`Variant`](crate::Variant): which ZH-L16 coefficient set to use
- [`GradientFactors`](crate::guide::gradient_factors): how conservative to be

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::from_percent(40, 85)?,
    );

    assert!(!model.in_decompression());
    Ok(())
}
```

If you are unsure what to pick, `Environment::SEA_LEVEL_SALT`, `Variant::C` and
`GradientFactors::MODERATE` (40/85) are the common choices.

## Record a dive and plan the ascent

Twenty-five minutes at 40 m on air, then find the way up with EAN50 and oxygen
as decompression gases.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), PlanError> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::from_percent(40, 85)?,
    );

    // Spend 25 minutes at 40 m breathing air.
    model.record(Meters::new(40), Minutes::new(25), Gas::AIR)?;
    assert!(model.in_decompression());
    println!("ceiling: {:.1}", model.ceiling());

    // Plan the ascent. The planner writes stops into a buffer you own.
    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let mut stops = [Stop::default(); 16];
    let plan = model.plan_ascent(
        Meters::new(40),
        &gases,
        &AscentConfig::default(),
        &mut stops,
    )?;

    for stop in plan.stops {
        println!("{:.0} for {:.0}", stop.depth, stop.duration); // "15 m for 1 min"
    }
    println!("time to surface: {:.0}", plan.time_to_surface);
    Ok(())
}
```

Three things to notice:

- **Units are typed.** `Meters`, `Minutes` and `Bar` print with their unit, and
  format flags such as `{:.0}` apply to the number.
- **Planning does not move the diver.** `plan_ascent` takes `&self` and works on
  a copy. After the call the model is still at 40 m with the same loading.
- **Nothing allocates.** The schedule is written into `stops`; `plan.stops` is
  the filled part of that buffer.

## Ask how long you can stay

Before a decompression obligation exists, `no_decompression_limit` reports how
much longer the diver may stay at a depth.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );

    match model.no_decompression_limit(Meters::new(30), Gas::AIR)? {
        Ndl::Limit(time) => println!("{time:.0} of no-stop time left"),
        Ndl::BeyondHorizon(horizon) => println!("more than {horizon:.0}"),
        Ndl::Unlimited => println!("no limit at this depth"),
        Ndl::AlreadyInDecompression => println!("already owes a stop"),
        other => println!("no no-stop time known: {other:?}"),
    }
    Ok(())
}
```

The search runs out to equilibrium, about four and a half days, so the default
call answers `Limit` or `Unlimited`. `Unlimited` means a diver fully
equilibrated at that depth on that gas still owes nothing; it says nothing
about oxygen exposure or gas supply. `BeyondHorizon` comes from
`no_decompression_limit_within`, which searches a shorter horizon for less
work, and means only that no limit was found that far out.

`loop_no_decompression_limit` answers the same question on a rebreather, and both
have a version ending in `_pressure` for a program that has a pressure and no depth.

## Run the worked examples

The repository ships three fuller dives.

A nitrox dive the way a dive computer sees it, through the no-stop limit, up
along the stops and on to the next dive. [Real-Time Use](crate::guide::real_time)
has the background:

```sh
cargo run --example nitrox_dive_computer
```

A 45 m trimix dive with gas planning, a sampled bottom phase and a comparison of
gradient factor settings. [Planning a Dive](crate::guide::planning) walks through it:

```sh
cargo run --example plan_trimix_dive
```

A 60 m dive on a rebreather, with its bailout to open circuit:

```sh
cargo run --example rebreather_dive
```

## Next steps

- [Real-Time Use](crate::guide::real_time) — the loop a dive computer runs each sample
- [Planning a Dive](crate::guide::planning) — gases, stops and what conservatism costs
- [`DecoModel`](crate::DecoModel) — the full API of the central type
