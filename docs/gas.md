# Gas

> Breathing gas mixtures and maximum operating depth

## Overview

A `Gas` is described the way divers label cylinders: by its oxygen and helium
fractions, with nitrogen making up the remainder. `Gas::trimix(0.21, 0.35)` is
the mix a diver would call "21/35".

```rust
use deco_core::Gas;

fn main() -> Result<(), deco_core::GasError> {
    let ean32 = Gas::nitrox(0.32)?;
    let tx2135 = Gas::trimix(0.21, 0.35)?;

    assert_eq!(ean32.he(), 0.0);
    assert!((tx2135.n2() - 0.44).abs() < 1e-12);
    Ok(())
}
```

## Constants

| Constant | Mix | Notes |
|---|---|---|
| `Gas::AIR` | 21% O2 | The `Default`. Nitrogen comes out as 0.79 rather than the true 0.7808, because diving convention lumps argon and the trace gases in with nitrogen. |
| `Gas::EAN50` | 50% O2 | A common decompression mix. |
| `Gas::OXYGEN` | 100% O2 | The usual final decompression gas. |

## Constructors

All return `Result<Gas, GasError>`.

| Function | Description |
|---|---|
| `Gas::new(o2, he)` | A mix with the given oxygen and helium fractions. |
| `Gas::nitrox(o2)` | Oxygen and nitrogen, no helium. |
| `Gas::trimix(o2, he)` | Named the way a diver would say it: oxygen first, helium second. |

**Errors**

- `GasError::NotFinite` for a NaN or infinite fraction.
- `GasError::ImpossibleMix` for a negative fraction, or fractions summing above 1.0.

Fractions are fractions, not percentages: `Gas::nitrox(32.0)` is rejected.

## Composition

| Method | Returns | Description |
|---|---|---|
| `o2()` | `f64` | Oxygen fraction. |
| `he()` | `f64` | Helium fraction. |
| `n2()` | `f64` | Nitrogen fraction, whatever is left over. |
| `inert()` | `f64` | Total inert fraction, nitrogen plus helium. |
| `ppo2(ambient)` | `Bar` | Partial pressure of oxygen at an ambient pressure. Uses ambient pressure directly, without subtracting water vapour, the convention oxygen limits are quoted against. |

## Maximum operating depth

`gas.max_operating_depth(max_ppo2, meters_per_bar)` returns `Option<Meters>`:
the depth at which the mix reaches `max_ppo2`. `None` for a mix with no oxygen.

MOD is conventionally reckoned against a flat 1 bar surface pressure rather
than the true atmospheric pressure of the dive site, which is why this takes no
`Environment`. Every agency's published table bakes that convention in.

```rust
use deco_core::{Gas, MAX_PPO2_DECO, MAX_PPO2_WORKING, Meters, SALT_WATER_M_PER_BAR};

fn main() {
    let working = Gas::EAN50.max_operating_depth(MAX_PPO2_WORKING, SALT_WATER_M_PER_BAR);
    let deco = Gas::EAN50.max_operating_depth(MAX_PPO2_DECO, SALT_WATER_M_PER_BAR);

    let close = |depth: Option<Meters>, expected: f64| {
        depth.is_some_and(|d| (d.get() - expected).abs() < 1e-9)
    };
    assert!(close(working, 18.0));
    assert!(close(deco, 22.0));
}
```

It gets you exactly 6 m for oxygen at 1.6 bar only if `meters_per_bar` is also
the conventional 10.0. Pass a physically derived seawater density and the
answer is 5.94 m, which is correct and inconvenient in equal measure. The
`tolerance` argument below is how gas selection copes.

### is_within_mod

`gas.is_within_mod(depth, max_ppo2, meters_per_bar, tolerance)` returns `bool`:
whether `depth` is no deeper than the MOD plus `tolerance`.

> [!WARNING]
> This checks the conventional *upper* limit only. It does not establish
> breathability or check minimum oxygen pressure. A mix with no oxygen has no
> oxygen toxicity limit and so always passes, though it is unbreathable for
> reasons this crate does not model.

For the actual oxygen partial pressure a diver is exposed to, which is what the
CNS and OTU clocks are charged against, use `ppo2` with a real ambient pressure.

## Choosing a gas

`richest_gas_within_mod(gases, depth, max_ppo2, tolerance, env)` returns
`Option<Gas>`: the gas with the highest oxygen fraction that is within its MOD
at `depth`, or `None` if nothing in the set is usable there.

The switch depths it produces are the ones divers are trained on: EAN50 from
21 m, oxygen from 6 m, under a 1.6 bar limit.

```rust
use deco_core::{Environment, Gas, MAX_PPO2_DECO, Meters, richest_gas_within_mod};

fn main() {
    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let env = Environment::SEA_LEVEL_SALT;
    let pick = |depth: f64| {
        richest_gas_within_mod(&gases, Meters::new(depth), MAX_PPO2_DECO, Meters::new(0.3), &env)
    };

    assert_eq!(pick(30.0), Some(Gas::AIR));
    assert_eq!(pick(21.0), Some(Gas::EAN50));
    assert_eq!(pick(6.0), Some(Gas::OXYGEN));
}
```

The planner uses this function for every travel leg and stop. See
[Ascent Planning](ascent-planning).

## Serialization

With the `serde` feature, `Gas` serializes as `{ "o2": .., "he": .. }` and
deserialization runs the same validation as `Gas::new`. See
[Persistence](persistence).

## Related

- [Oxygen Toxicity](oxygen-toxicity) — the limits behind `max_ppo2`
- [Rebreather](rebreather) — a loop produces a `Gas` like any other
