# Introduction

> Bühlmann ZH-L16 with Gradient Factors, as a `no_std`, allocation-free Rust library

> [!CAUTION]
> **Not certified for use as life support.** Decompression algorithms in real
> dive computers are developed, validated and certified by qualified
> professionals against experimental data and the standards governing
> life-support equipment. This crate is none of those things. It is a careful,
> tested implementation of a published model, written to be read and reasoned
> about. **Do not plan or conduct a dive with it.**

# Introduction to deco-core

deco-core is a decompression model for dive computers and dive planning
software. It tracks how much inert gas a diver's body is holding, works out how
shallow they may go right now, and turns that into a schedule of decompression
stops.

## What is ZH-L16?

ZH-L16 models the body as 16 theoretical compartments, each absorbing and
releasing inert gas at its own fixed rate. Every compartment has a limit on how
much it may hold at a given ambient pressure, its *M-value*, and the shallowest
depth at which no compartment exceeds its limit is the diver's *ceiling*.
Gradient Factors shrink those limits to a tunable fraction.

Read [The Decompression Model](decompression-model) for the full picture.

## Key Features

- **Nitrogen and helium** — blended M-values for trimix
- **ZH-L16A and ZH-L16C** coefficient sets
- **Haldane and Schreiner** — Haldane's equation at constant depth, Schreiner's for ascents and descents
- **Gradient Factors** with a sliding deep-to-shallow reference
- **Decompression schedules** — stop depths, stop times and time to surface
- **Automatic gas selection** by maximum operating depth
- **No-decompression limits**
- **Oxygen tracking** — CNS clock and OTU
- **Environments** — salt and fresh water, altitude via the barometric formula
- **Rebreathers** — closed-circuit loop gas from a setpoint and diluent

## Built for a dive computer

| Property | How |
|---|---|
| `no_std` | Always. `libm` supplies the transcendentals. |
| No allocation | No `alloc` dependency. The planner writes into a slice you own. |
| No `unsafe` | `unsafe_code = "forbid"`. |
| Panic-free paths | Checked accessors and explicit validation errors. |
| Bounded work | Every loop has a fixed bound. |
| Restartable | A snapshot preserves everything needed to resume after a power cycle. |
| Planning is pure | Planning works on a copy and cannot corrupt live state. |

See [Design](design) for how each property is enforced.

## Quick Start

- **[Installation](installation)** — Add deco-core to your project
- **[Quick Start Guide](quickstart)** — Record a dive and plan the ascent

## Core Concepts

### The model

`DecoModel` is the one type most programs drive. It holds the diver's tissue
loading, oxygen exposure and settings.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::new(0.40, 0.85)?,
    );

    model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)?;
    assert!(model.in_decompression());
    Ok(())
}
```

### Typed units

Pressure, depth and time are separate types (`Bar`, `Meters`, `Minutes`), so the
compiler catches the conversion you forgot. A ceiling is a *pressure*; turning
it into a depth needs the water density and surface pressure of the dive site.

### Checked boundaries

Every fallible operation returns `Result`. A failed update leaves the model
unchanged, so an error never leaves you with half-applied state.

## Where to go next

### Learn the model

- [The Decompression Model](decompression-model)
- [Gradient Factors](gradient-factors)
- [Oxygen Toxicity](oxygen-toxicity)
- [Coefficient Tables](coefficients)

### Use the library

- [Real-Time Use](real-time-use) — the loop a dive computer runs
- [Planning a Dive](planning-a-dive) — a worked trimix dive
- [Repetitive Dives and Altitude](repetitive-dives)
- [Persistence](persistence) — surviving a power cycle

### Check the evidence

- [Validation](validation) — reference tests, fuzzing, Kani proofs and the Lean specification
