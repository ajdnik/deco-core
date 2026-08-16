# deco-core

Bühlmann ZH-L16 with Gradient Factors, as a `no_std`, allocation-free Rust
library.

> [!CAUTION]
> **Not certified for use as life support.** Decompression algorithms in real
> dive computers are developed, validated and certified by qualified
> professionals against experimental data and the standards governing
> life-support equipment. This crate is none of those things. It is a careful,
> tested implementation of a published model, written to be read and reasoned
> about. **Do not plan or conduct a dive with it.**

## What it does

ZH-L16 models the body as 16 theoretical compartments, each absorbing and
releasing inert gas at its own fixed rate. Every compartment has a limit on how
much it may hold at a given ambient pressure — its M-value — and the shallowest
depth at which no compartment exceeds its limit is the diver's *ceiling*.
Gradient Factors shrink those limits to a tunable fraction.

- Nitrogen and helium, blended M-values for trimix
- ZH-L16A and ZH-L16C coefficient sets
- Haldane's equation for constant depth, **Schreiner's** for ascents and descents
- Gradient Factors with a sliding deep-to-shallow reference
- Decompression schedules: stop depths, stop times and time-to-surface
- Automatic decompression gas selection by maximum operating depth
- No-decompression limits
- CNS oxygen clock and OTU tracking
- Salt and fresh water, altitude via the barometric formula
- Closed-circuit rebreather loop gas from a setpoint and diluent

## Design

Built to survive on a dive computer, not just in a test harness.

| Property | How |
|---|---|
| `no_std` | Always. `libm` supplies the transcendentals. Verified by building for `riscv32imac-unknown-none-elf`. |
| No allocation | No `alloc` dependency. The planner writes into a slice you own. |
| No `unsafe` | `#![forbid(unsafe_code)]`. |
| Panic-free paths | Checked accessors, guarded denominators, NaN routed to a defined branch rather than propagating. `clippy::indexing_slicing` is on. |
| Restartable | `Tissues` and `OxygenExposure` are `Copy` plain data. Save to NVRAM, restore after a power cut. |
| Planning is pure | `plan_ascent` takes `&DecoModel` and works on a copy, so a planner cannot corrupt the state the diver is relying on. |

## Usage

```toml
[dependencies]
deco-core = "0.1"
```

```rust
use deco_core::{
    plan_ascent, AscentConfig, DecoModel, Environment, Gas, GradientFactors,
    Meters, Minutes, Stop, Variant,
};

let mut model = DecoModel::new(
    Environment::SEA_LEVEL_SALT,
    Variant::C,
    GradientFactors::new(0.40, 0.85),
);

model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR);
assert!(model.in_decompression());

let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
let mut stops = [Stop::default(); 16];
let plan = plan_ascent(
    &model,
    Meters::new(40.0),
    &gases,
    &AscentConfig::default(),
    &mut stops,
)?;

for stop in &stops[..plan.stop_count] {
    println!("{:>4.0} m for {:>3.0} min", stop.depth.get(), stop.duration.get());
}
# Ok::<(), deco_core::PlanError>(())
```

A fuller worked dive, including gas planning and what conservatism costs:

```sh
cargo run --example plan_trimix_dive
```

### Real-time vs planning

A dive computer calls `record` every sample tick with the depth it just measured
and reads `ceiling` and `no_decompression_limit`. Sampling every second or two
makes the constant-pressure assumption in Haldane's equation harmless.

A planner projecting an ascent that has not happened yet should use
`record_transit`, which integrates properly across a changing pressure with
Schreiner's equation. `plan_ascent` does this for you.

## Features

| Feature | Effect |
|---|---|
| *(none)* | `no_std`, allocation-free. The default. |
| `std` | Adds `std::error::Error` impls. Nothing else changes. |
| `serde` | `Serialize`/`Deserialize` on the persistable state types. |

## Notes on the coefficients

Two decisions worth knowing about, both pinned by tests so they cannot be
"fixed" by accident:

**ZH-L16C compartment 4.** Every `b` in the published tables reproduces the
closed form `b = 1.005 - halftime^(-1/2)` to four decimal places, with one
exception: compartment 4 is published as `0.7825` where the formula gives
`0.7725`. That digit has propagated through the published tables and every major
implementation, Subsurface included. This crate ships the published value,
because agreeing with the schedules real computers produce matters more here
than agreeing with the regression.

**MOD uses a flat 1 bar.** Maximum operating depth is conventionally reckoned
against 1 bar rather than the true atmospheric pressure of the site. At a real
sea-level 1.01325 bar, oxygen at 6 m works out to 1.613 bar and would be
rejected by a hair, pushing the last stop to 3 m and adding minutes to every
technical dive. Gas *selection* therefore uses the convention; the CNS and OTU
clocks are charged against true ambient pressure, which is the right answer for
a physiological limit.

**ZH-L16B is not included.** It exists for generating printed tables, where
rounding supplies its own conservatism, and it is not the set Bühlmann intended
for a computer. It is also the variant with the least consistent agreement
between published sources.

## Validation

The test suite reproduces figures published in
[Algorithms of SCUBA Diving](https://rokajdnik.com/algorithms-of-scuba-diving/),
which were computed independently from a separate implementation. Coefficient
tables are cross-checked against Subsurface and against the closed-form
regression where one applies.

Where this crate deliberately diverges from that article, the tests say so and
explain why. The largest case: the article's planner charged ascent legs with
Haldane's equation at the shallower depth, which understates loading during the
ascent. This crate uses Schreiner across the leg, so its schedules come out
roughly 10–15% longer.

```sh
cargo test
cargo clippy --all-targets
cargo build --target riscv32imac-unknown-none-elf --release   # no_std proof
```

## License

MIT
