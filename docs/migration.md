Upgrade notes between releases.

Each release with a breaking change gets a section here, with before and after
code. The full list of changes is in the
[changelog](https://github.com/ajdnik/deco-core/blob/main/CHANGELOG.md).

## 0.3 to 0.4

The library now computes in fixed point instead of `f64`, so it runs on
processors without a floating-point unit. Almost every signature that took or
returned an `f64` changed. The model did not: over the test corpora tissue
tensions differ from 0.3.1 by less than 1e-10 bar.

### Units are integers

`Meters::new` and `Minutes::new` take whole units. Smaller amounts have their
own constructors, and `Bar` has only those, so a pressure always says what it is
in.

```rust,ignore
// 0.3
model.record(Meters::new(40.5), Minutes::new(2.25), Gas::AIR)?;
let setpoint = Bar::new(1.3);
let tick = Minutes::from_secs(2.0);
```

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::from_cm(4050), Minutes::from_secs(135), Gas::AIR)?;
    let setpoint = Bar::from_millibar(1300);
    let tick = Minutes::from_secs(2);
    # assert!(setpoint > Bar::ZERO && tick > Minutes::ZERO);
    Ok(())
}
```

| Type | Build with | Read with |
|---|---|---|
| `Bar` | `from_millibar`, `from_microbar` | `as_microbar` |
| `Meters` | `new`, `from_cm`, `from_mm` | `as_mm` |
| `Minutes` | `new`, `from_secs`, `from_millis` | `as_secs`, `as_millis` |
| `Fraction`, new: a gas share or a gradient factor | `from_percent`, `from_permille`, `from_ppm` | `as_percent`, `as_ppm` |
| `Scalar`, new: an oxygen clock or a supersaturation | `new` | `round`, `as_millionths` |

- `get` is gone; use the readers above. `to_bits` and `from_bits` carry the
  exact value, for storage.
- `is_finite` is gone, because every value is finite. `min` and `max` now come
  from `Ord`, and the unit types are also `Eq` and `Hash`.
- Arithmetic saturates at the ends of the range. Multiplying takes an `i64`, and
  the division operators are gone.
- `{:.0}` rounds a tie away from zero, where `f64` rounded it to even: 18.5
  minutes prints as `19 min`, not `18 min`.

### Staying in `f64`

A planner on a desktop can turn on the `float` feature, which adds `from_f64`
and `to_f64` to all five types. `from_f64` returns `None` for a value that is
not finite or does not fit.

```rust
# #[cfg(feature = "float")]
fn main() {
    use deco_core::Meters;

    let depth = Meters::from_f64(40.5);
    assert_eq!(depth, Some(Meters::from_cm(4050)));
    assert_eq!(depth.map(Meters::to_f64), Some(40.5));
}
# #[cfg(not(feature = "float"))]
# fn main() {}
```

### Gases and gradient factors

`Gas::trimix`, `Gas::nitrox` and `GradientFactors::new` with two numbers are
replaced by constructors in percent.

```rust,ignore
// 0.3
let bottom = Gas::trimix(0.21, 0.35)?;
let deco = Gas::nitrox(0.5)?;
let factors = GradientFactors::new(0.40, 0.85)?;
println!("{:.0}/{:.0}", bottom.o2() * 100.0, bottom.he() * 100.0);
```

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let bottom = Gas::from_percent(21, 35)?;
    let deco = Gas::from_percent(50, 0)?;
    let factors = GradientFactors::from_percent(40, 85)?;
    println!("{}/{}", bottom.o2().as_percent(), bottom.he().as_percent());
    # assert_eq!((deco, factors), (Gas::EAN50, GradientFactors::MODERATE));
    Ok(())
}
```

`Gas::new` and `GradientFactors::new` take two `Fraction`s, for a mix analysed
to a tenth of a percent. `GradientFactors::new` cannot fail any more. A
`Fraction` stops at one, so `Fraction::from_percent(120)` is the whole rather
than an error; the `from_percent` constructors of `Gas` and `GradientFactors`
still reject it. `GasError::NotFinite` is gone.

### Other signatures

| Item | 0.3 | 0.4 |
|---|---|---|
| `Environment::new`, `meters_per_bar`, `max_operating_depth`, `SALT_WATER_M_PER_BAR`, `FRESH_WATER_M_PER_BAR` | `f64` metres | `Meters` |
| `meters_per_bar_from_density` | `f64`, kg/m³ | `u32`, g/m³: 1030 kg/m³ is `1_030_000` |
| `AscentConfig` ascent rates | `f64` metres a minute | `Meters`, a minute |
| `GradientFactors::low`, `high`, `at`, `DecoModel::gradient_factor_at` | `f64` | `Fraction` |
| `Gas::n2`, `inert` | `f64` | `Fraction` |
| `Gas::is_within_mod` | `f64` metres to the bar | `Meters` |
| `OxygenExposure::cns_percent`, `otu`, `DecoModel::surface_supersaturation` | `f64` | `Scalar` |
| `DecoModel::supersaturation` | `f64`, NaN for an invalid pressure | `Option<Scalar>`, `None` for one |
| `Tissues::nitrogen`, `helium` | `&[f64; 16]` | `&[Bar; 16]` |
| `Tissues::tension`, `blended_a` | `Option<f64>` | `Option<Bar>` |
| `Tissues::blended_b` | `Option<f64>` | `Option<Fraction>` |
| `GasTable::half_times`, `a`, `b` | `f64` | `Minutes`, `Bar`, `Fraction` |
| `repex_otu_limit` | `Option<f64>` | `Option<u32>` |
| `CNS_HALF_TIME_MINUTES`, now `CNS_HALF_TIME` | `f64` | `Minutes` |

### Pressures stop at 16 bar

A pressure above `Bar::MAX`, 16 bar or about 150 m of sea water, is now
`Error::InvalidInput`. So is an environment with less than 1 m or more than
100 m of water to the bar.

### Loop calls refuse a depth as open circuit does

`record_loop` and `record_loop_transit` used to report a depth that is too deep
as an ambient, starting or ending pressure. They now name the field `record` and
`record_transit` do: `Field::Depth`, `FromDepth` or `ToDepth`. With a duration of
zero they do nothing, however deep, also as on open circuit.

### Planner settings have upper limits

`AscentConfig::validate`, and so every planning call, now rejects a `max_ppo2`
above `Bar::MAX` (16 bar), and a `stop_interval` or `last_stop` above
`MAX_STOP_DEPTH` (8.5 km). No real dive comes near these.

### Snapshots are version 2

A snapshot now holds integers, and `restore` refuses a version 1 snapshot with
`Error::UnsupportedVersion`. There is no converter. Serialized units are raw
step counts rather than numbers in bar, metres or minutes, so a configuration
file with a depth or a gas written by hand has to be rewritten too.

`ModelSnapshot` is `#[non_exhaustive]`, so code can read and set its fields but not
write one out as a literal. To fill one from your own storage, start from the
`snapshot` of a new model. See [Persistence](crate::guide::persistence).

### Small differences in results

- A ceiling is rounded towards the deeper side, by a few hundredths of a
  microbar at most.
- An oxygen clock that reaches the top of its range, about eight million
  percent, stays there instead of failing the update.
- With stops a metre or less apart, the planner could end a leg above the
  ceiling, by up to 2 m in the worst case found. It now stops deeper, or fails
  with `PlanError::NoProgress` if it cannot settle on a depth.
- Where no stop is needed but every leg up would end above the ceiling, the
  planner fails with `PlanError::NoProgress`. `plan_ascent` used to fail with
  `PlanError::BudgetExceeded`, and `AscentPlanner::step` never ended.

### `Ndl` and `Variant` need a fallback arm

Both are `#[non_exhaustive]` now, so a `match` on one needs a `_` arm and a later
variant is not a breaking change. For `Ndl`, let the fallback mean that no no-stop
time is known, never that time is unlimited.

`Variant::B` is new: ZH-L16B, the set Bühlmann intended for printed tables. C stays
the default, and the one for dive computers.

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
        _ => None,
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
