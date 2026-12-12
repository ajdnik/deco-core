<p align="center">
  <img src="assets/logo.png" alt="deco-core logo" width="240">
</p>

<h1 align="center">deco-core</h1>

<p align="center">
  <a href="https://github.com/ajdnik/deco-core/actions/workflows/ci.yml"><img src="https://github.com/ajdnik/deco-core/actions/workflows/ci.yml/badge.svg?branch=main" alt="CI"></a>
  <a href="https://coveralls.io/github/ajdnik/deco-core?branch=main"><img src="https://coveralls.io/repos/github/ajdnik/deco-core/badge.svg?branch=main" alt="Coverage Status"></a>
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
| No `unsafe` | `unsafe_code = "forbid"` in `[lints]`. |
| Panic-free paths | Checked accessors and explicit validation errors. Clippy's `indexing_slicing` and `arithmetic_side_effects` lints are on. |
| Bounded work | Every loop has a fixed bound; planning is capped at `MAX_PLAN_ITERATIONS`. |
| Restartable | `ModelSnapshot` preserves tissues, oxygen clocks, settings and the gradient reference. |
| Planning is pure | `DecoModel::plan_ascent` takes `&self` and works on a copy, so a planner cannot corrupt the state the diver is relying on. |

## Usage

```toml
[dependencies]
deco-core = "0.2"
```

```rust
use deco_core::prelude::*;

let mut model = DecoModel::new(
    Environment::SEA_LEVEL_SALT,
    Variant::C,
    GradientFactors::new(0.40, 0.85).unwrap(),
);

model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR).unwrap();
assert!(model.in_decompression());

let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
let mut stops = [Stop::default(); 16];
let plan = model.plan_ascent(Meters::new(40.0), &gases, &AscentConfig::default(), &mut stops)?;

for stop in plan.stops {
    println!("{:.0} for {:.0}", stop.depth, stop.duration); // "21 m for 1 min"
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

**MOD uses a flat 1 bar, plus a tolerance.** Maximum operating depth is
conventionally reckoned against 1 bar rather than the true atmospheric pressure
of the site. That alone is not enough to make the numbers divers actually use
come out: it lands oxygen on exactly 6 m only if the water model is also the
conventional 10 m per bar. Feed it a physically derived seawater density and
oxygen's MOD is 5.94 m, which is correct and pushes the last stop to 3 m.
`AscentConfig::gas_switch_tolerance` closes that last 1%, defaulting to 10% of
a stop increment. Subsurface needs the same allowance and applies it as a
rounding rule.

The CNS and OTU clocks are charged against true ambient pressure throughout,
with no convention and no tolerance, because those are physiological limits
rather than planning conventions.

**ZH-L16B is not included.** It exists for generating printed tables, where
rounding supplies its own conservatism, and it is not the set Bühlmann intended
for a computer. It is also the variant with the least consistent agreement
between published sources.

## Validation

The model is tested against Subsurface and against an independent reference
implementation, fuzzed, and backed by Kani proofs and a Lean specification. See
[docs/VALIDATION.md](docs/VALIDATION.md).

## Upgrading

See [CHANGELOG.md](CHANGELOG.md) and the [migration guide](docs/MIGRATION.md).

## License

MIT
