<p align="center">
  <img src="assets/logo.png" alt="deco-core logo" width="240">
</p>

<h1 align="center">deco-core</h1>

<p align="center">
  <a href="https://github.com/ajdnik/deco-core/actions/workflows/ci.yml"><img src="https://github.com/ajdnik/deco-core/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="https://coveralls.io/github/ajdnik/deco-core?branch=main"><img src="https://coveralls.io/repos/github/ajdnik/deco-core/badge.svg?branch=main" alt="Coverage Status"></a>
  <a href="https://scorecard.dev/viewer/?uri=github.com/ajdnik/deco-core"><img src="https://api.scorecard.dev/projects/github.com/ajdnik/deco-core/badge" alt="OpenSSF Scorecard"></a>
  <a href="https://crates.io/crates/deco-core"><img src="https://img.shields.io/crates/v/deco-core.svg" alt="crates.io"></a>
  <a href="https://docs.rs/deco-core"><img src="https://docs.rs/deco-core/badge.svg" alt="docs.rs"></a>
  <a href="https://github.com/ajdnik/deco-core/blob/main/Cargo.toml"><img src="https://img.shields.io/badge/rust-1.85%2B-orange.svg" alt="Minimum supported Rust version 1.85"></a>
  <a href="https://github.com/ajdnik/deco-core/blob/main/docs/design.md"><img src="https://img.shields.io/badge/no__std-yes-blue.svg" alt="no_std"></a>
  <a href="https://github.com/ajdnik/deco-core/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-MIT-lightgrey.svg" alt="MIT license"></a>
</p>

Bühlmann ZH-L16 with Gradient Factors, as a `no_std`, allocation-free Rust
library. It computes in fixed point, so it runs on microcontrollers without a
floating-point unit, down to a Cortex-M0+.

> [!CAUTION]
> **Not certified for use as life support.** Decompression algorithms in real
> dive computers are developed, validated and certified by qualified
> professionals against experimental data and the standards governing
> life-support equipment. This crate is none of those things. It is a careful,
> tested implementation of a published model, written to be read and reasoned
> about. **Do not plan or conduct a dive with it.**

## What it does

- Tracks 16 tissue compartments with ZH-L16A, B or C, on air, nitrox, trimix or
  a rebreather, at sea level or at altitude.
- Gives the ceiling, the no-stop limit, and the CNS and OTU oxygen clocks in
  real time.
- Plans an ascent with gas switches, oxygen breaks and ascent rate zones, or a
  whole dive from its levels.
- Works out the gas a dive takes, the best mix for a depth, and a gas's density
  and narcotic depth.
- Covers repetitive dives, and the wait before an ascent to altitude.
- Saves and restores its whole state.

## Documentation

Everything lives in the crate documentation: the API reference, and a `guide`
module covering the concepts behind the model (compartments, M-values, gradient
factors, oxygen toxicity), real-time use on a dive computer, planning a dive,
repetitive dives, persistence, the design guarantees and how the implementation
is validated.

Read it online at [docs.rs/deco-core](https://docs.rs/deco-core), or build it
locally:

```sh
cargo doc --open --all-features
```

The guide pages are also readable as Markdown in [`docs/`](https://github.com/ajdnik/deco-core/tree/main/docs).

## Installing

Add the crate from [crates.io](https://crates.io/crates/deco-core):

```sh
cargo add deco-core
```

or in `Cargo.toml`:

<!-- x-release-please-start-version -->
```toml
[dependencies]
deco-core = "0.4.0"
```
<!-- x-release-please-end -->

| Feature | Effect |
|---|---|
| `serde` | Serializes the persistable state types. |
| `float` | Adds conversions between the unit types and `f64`. The model never uses them. |

Neither is on by default. Requires Rust 1.85 or newer. Upgrading from 0.3? See
the [migration notes](https://github.com/ajdnik/deco-core/blob/main/docs/migration.md).

## Quick Start

Twenty-five minutes at 40 m on air, then find the way up.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), PlanError> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::from_percent(40, 85)?,
    );

    model.record(Meters::new(40), Minutes::new(25), Gas::AIR)?;
    assert!(model.in_decompression());

    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let mut stops = [Stop::default(); 16];
    let plan = model.plan_ascent(Meters::new(40), &gases, &AscentConfig::default(), &mut stops)?;

    for stop in plan.stops {
        println!("{:.0} for {:.0}", stop.depth, stop.duration); // "15 m for 1 min"
    }
    println!("time to surface: {:.0}", plan.time_to_surface);
    Ok(())
}
```

Three fuller worked dives:

| Run | Shows |
|---|---|
| `cargo run --example nitrox_dive_computer` | The no-stop time running down, then the ceiling and time to surface, stop by stop to the next dive |
| `cargo run --example plan_trimix_dive` | Gas planning, a schedule, the gas used and what conservatism costs |
| `cargo run --example rebreather_dive` | What the loop holds, a plan on the loop, and bailing out to open circuit |
