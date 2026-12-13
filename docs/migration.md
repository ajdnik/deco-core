Upgrade notes between releases.

Each release with a breaking change gets a section here, with before and after
code. The full list of changes is in the
[changelog](https://github.com/ajdnik/deco-core/blob/main/CHANGELOG.md).

## 0.2 to 0.3

### `Ndl` has a new variant

`no_decompression_limit` used to search six hours and report
`Ndl::BeyondHorizon` past that. It now searches to equilibrium and reports
`Ndl::Unlimited` when no limit exists. Exhaustive matches need the new arm:

```rust
use deco_core::prelude::*;

fn no_stop_time(model: &DecoModel, depth: Meters) -> Result<Option<Minutes>, Error> {
    Ok(match model.no_decompression_limit(depth, Gas::AIR)? {
        Ndl::Limit(time) | Ndl::BeyondHorizon(time) => Some(time),
        Ndl::Unlimited | Ndl::AlreadyInDecompression => None,
    })
}
```

A limit longer than six hours is now returned as `Ndl::Limit` rather than
`Ndl::BeyondHorizon`. To keep a bounded search, and its lower cost, call
`no_decompression_limit_within` with the horizon you want.

### The per-stop cap is a setting

A stop longer than 600 minutes still fails with `PlanError::StopTooLong` by
default. `AscentConfig::with_max_stop_minutes` raises the cap, up to
`MAX_STOP_MINUTES`.

`max_iterations` now counts ceiling evaluations rather than minutes held. A
stop's length is found in about `2 * log2(minutes)` trials, so a budget that
was sized to a schedule's total stop time is far larger than it needs to be.
Schedules are unchanged.
