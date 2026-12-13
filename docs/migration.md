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

### Planner policy

The planner makes four decisions differently. Schedules for multi-gas dives get
slightly shorter; the others only affect cases that were wrong before.

- **Gas switches on the way up.** A decompression gas is picked up at its switch
  depth on the way to the first stop, not at the first stop.
- **Minimum oxygen.** A gas delivering less than 0.16 bar of oxygen is no longer
  chosen. A plan that surfaced on a hypoxic mix now fails with
  `PlanError::NoBreathableGas`. `AscentConfig::with_min_ppo2(Bar::ZERO)`
  restores the old selection.
- **Ceiling on arrival.** A leg ends deeper when the ceiling would otherwise be
  deeper than the arrival depth.
- **Starting above the ceiling.** `plan_ascent` returns a schedule with
  `AscentSummary::started_above_ceiling` set instead of
  `PlanError::AboveCeiling`. `AscentConfig::with_require_below_ceiling(true)`
  restores the error.

### The gradient reference clears in the water

The GF Low reference used to last from the first moment GF Low alone asked for
a stop until `surface_interval` or `reset_gradient_reference`. It is now held
only while the diver owes decompression, and cleared as soon as they could
surface. Single-ascent schedules are unchanged. A dive with a second obligation
after the first has cleared gets a shallower anchor for it, and so slightly
longer stops. A snapshot taken before any stop is owed now has
`gradient_reference: None` where it may have had a value.

### Oxygen clocks

- **Above 1.6 bar** the CNS clock runs faster than it did. It used to charge
  every pressure above the table at the 1.6 bar rate; it now continues the
  table's last segment log-linearly. `cns_limit_minutes` is unchanged.
- **At or below 0.5 bar** the CNS clock now recovers in the water as well as
  at the surface, so a dive with a long shallow phase ends with a lower CNS
  figure than before.
- **Travel legs** charge oxygen in slices rather than at the leg's mean
  pressure. The difference is small except on deep legs on a rich gas.
- `DecoModel::reset_otu` starts the OTU count again for a new day.

### ZH-L16A helium

`Variant::A` now pairs its 4.0 minute nitrogen compartment with the helium
compartment that belongs to it: 1.51 minutes, `a` 1.7424, `b` 0.4245. It used
to borrow the 1.88 minute row of compartment 1b, which is what `Variant::C`
uses and still does. Helium loading in the fastest compartment changes for
`Variant::A`; nothing changes for `Variant::C`. `Variant::A.helium()` and
`Variant::C.helium()` are no longer the same table.
