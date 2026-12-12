# Migration guide

## 0.1 → 0.2

0.2 tidies the public API so it can grow without further breaking releases.
See [CHANGELOG.md](../CHANGELOG.md) for the full list.

**One path per item.** Implementation modules are private; import everything
from the crate root or from `deco_core::prelude`. Only `deco_core::tables`
remains public, for the raw ZH-L16 coefficient tables.

```text
deco_core::gas::Gas                      -> deco_core::Gas
deco_core::plan::Stop                    -> deco_core::Stop
deco_core::oxygen::cns_limit_minutes     -> deco_core::cns_limit_minutes
deco_core::oxygen::CNS_HALF_TIME_MINUTES -> deco_core::CNS_HALF_TIME_MINUTES
deco_core::GasTable                      -> deco_core::tables::GasTable
```

**Planning is a method and returns the stops.** `plan_ascent` moved onto
`DecoModel`, and `AscentSummary::stops` is the filled part of your buffer, so
`stop_count` and `stops(&buffer)` are gone.

```rust
use deco_core::prelude::*;

let model = DecoModel::new(Environment::default(), Variant::C, GradientFactors::default());
let mut buffer = [Stop::default(); 16];
// Before: let plan = plan_ascent(&model, depth, &gases, &config, &mut buffer)?;
//         for stop in &buffer[..plan.stop_count] { ... }
let plan = model.plan_ascent(Meters::new(10.0), &[Gas::AIR], &AscentConfig::default(), &mut buffer)?;
for stop in plan.stops {
    println!("{:.0} for {:.0}", stop.depth, stop.duration);
}
# Ok::<(), PlanError>(())
```

**`AscentConfig` is built, not assembled.** Its fields are private: start
from `AscentConfig::default()`, adjust with `with_*` methods, and read values
back with same-named getters (`config.last_stop()`). Struct literals and
`..Default::default()` no longer compile. `max_iterations` above
`MAX_PLAN_ITERATIONS` is rejected. `AscentSummary` and `Stop` are
`#[non_exhaustive]`.

```rust
use deco_core::{AscentConfig, Meters};

// Before: AscentConfig { last_stop: Meters::new(6.0), ..AscentConfig::default() }
let config = AscentConfig::default().with_last_stop(Meters::new(6.0));
assert_eq!(config.last_stop(), Meters::new(6.0));
```

**Errors name fields with an enum.** `Error::InvalidInput` carries a
`Field` instead of a string: match `Error::InvalidInput(Field::StopInterval)`
rather than comparing text. `Display` output is unchanged except that an
out-of-range gradient factor now names `GF low` or `GF high`, and a zero-length
move between two depths reports `duration`. Gas errors keep their cause as
`Error::Gas(GasError)`. All error types and `Field` are `#[non_exhaustive]`;
add a wildcard arm to exhaustive matches. They implement `core::error::Error`
unconditionally, so the `std` feature is gone: remove `features = ["std"]`.

**Units print themselves.** `Bar`, `Meters` and `Minutes` implement
`Display` (`"21 m"`, `"1.4 bar"`, `"12 min"`); format flags apply to the
number, so `{:.1}` still works. Drop `.get()` calls that existed only for
printing.

**MSRV** is now Rust 1.85 (edition 2024).

## Checked APIs (0.1)

Domain constructors now return `Result`. Gradient factors use fractions, such as
`GradientFactors::new(0.40, 0.85)?`; percentage inputs are rejected. Model recording,
surface intervals, tissue updates, oxygen accumulation and rebreather queries also
return `Result`. Propagate errors with `?`: failed updates leave state unchanged.
Unit wrappers remain unrestricted quantities; operations validate their domains.

```rust
# use deco_core::*;
# fn example() -> Result<(), Error> {
let environment = Environment::new(Bar::STANDARD_ATMOSPHERE, 10.0)?;
let mut model = DecoModel::new(environment, Variant::C, GradientFactors::new(0.4, 0.85)?);
model.record(Meters::new(30.0), Minutes::new(20.0), Gas::AIR)?;
let saved = model.snapshot(); // Serialize this complete value when serde is enabled.
let restored = DecoModel::restore(saved)?;
assert_eq!(model, restored);
# Ok(())
# }
```

`from_parts` has been replaced by versioned `snapshot`/`restore`. Partial legacy
state lacks the gradient reference and cannot promise identical continuation.
Deserialization validates domain values, and restoration validates snapshot metadata.
Corrupted tissue tensions are rejected rather than replaced with zero.

`no_decompression_limit` returns `Result<Ndl, Error>`: match `Limit`,
`AlreadyInDecompression`, or `BeyondHorizon`. The latter is not unlimited time.
Compartment queries return `Option` for out-of-range indices. `Gas::new_unchecked`
is no longer public; use `Gas::new` or predefined constants.

`is_breathable_at` and `best_gas_for_depth` are now `is_within_mod` and
`richest_gas_within_mod`. These check an upper MOD convention, not minimum oxygen
pressure or physiological breathability. The corresponding planner error is
`NoGasWithinMod`.

Validate editable `AscentConfig` values with `config.validate()?`; the planner
also validates them automatically. `max_iterations` defaults to 10000 and bounds
outer iterations plus one-minute holds. Budget exhaustion and the 600-minute
per-stop cap are computational failures, not physiological conclusions.

On successful planning, `summary.stops(&buffer)` gives the written prefix (or
`None` for an undersized buffer). On any error, discard buffer contents; they may
contain only part of a schedule. Planning never changes the input model.

Gas fraction calculations, coefficient-table accessors and seconds conversions
are ordinary functions rather than `const fn`.
