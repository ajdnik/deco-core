<p align="center">
  <img src="assets/logo.png" alt="deco-core logo" width="240">
</p>

<h1 align="center">deco-core</h1>

<p align="center">
  <a href="https://github.com/ajdnik/deco-core/actions/workflows/ci.yml"><img src="https://github.com/ajdnik/deco-core/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="https://coveralls.io/github/ajdnik/deco-core?branch=main"><img src="https://coveralls.io/repos/github/ajdnik/deco-core/badge.svg?branch=main" alt="Coverage Status"></a>
  <a href="https://github.com/ajdnik/deco-core/blob/main/Cargo.toml"><img src="https://img.shields.io/badge/rust-1.85%2B-orange.svg" alt="Minimum supported Rust version 1.85"></a>
  <a href="https://github.com/ajdnik/deco-core/wiki/design"><img src="https://img.shields.io/badge/no__std-yes-blue.svg" alt="no_std"></a>
  <a href="https://github.com/ajdnik/deco-core/blob/main/LICENSE"><img src="https://img.shields.io/badge/license-MIT-lightgrey.svg" alt="MIT license"></a>
</p>

Bühlmann ZH-L16 with Gradient Factors, as a `no_std`, allocation-free Rust
library.

> [!CAUTION]
> **Not certified for use as life support.** Decompression algorithms in real
> dive computers are developed, validated and certified by qualified
> professionals against experimental data and the standards governing
> life-support equipment. This crate is none of those things. It is a careful,
> tested implementation of a published model, written to be read and reasoned
> about. **Do not plan or conduct a dive with it.**

## Documentation

Full documentation lives on the [wiki](https://github.com/ajdnik/deco-core/wiki).
It covers installation and a quick start, the concepts behind the model
(compartments, M-values, gradient factors, oxygen toxicity, the coefficient
tables), an API reference for every public type, guides for real-time use on a
dive computer, planning a dive, repetitive dives and persistence, the design
guarantees (`no_std`, no allocation, no `unsafe`, bounded work), and how the
implementation is validated: reference tests against Subsurface, fuzzing, Kani
proofs and a Lean specification.

## Installing

The crate is not yet published on crates.io. Depend on the repository:

```toml
[dependencies]
deco-core = { git = "https://github.com/ajdnik/deco-core" }
```

Add `features = ["serde"]` to serialize the persistable state types. Requires
Rust 1.85 or newer.

## Quick Start

Twenty-five minutes at 40 m on air, then find the way up.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), PlanError> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::new(0.40, 0.85)?,
    );

    model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)?;
    assert!(model.in_decompression());

    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let mut stops = [Stop::default(); 16];
    let plan = model.plan_ascent(Meters::new(40.0), &gases, &AscentConfig::default(), &mut stops)?;

    for stop in plan.stops {
        println!("{:.0} for {:.0}", stop.depth, stop.duration); // "15 m for 1 min"
    }
    println!("time to surface: {:.0}", plan.time_to_surface);
    Ok(())
}
```

A fuller worked dive, including gas planning and what conservatism costs:

```sh
cargo run --example plan_trimix_dive
```
