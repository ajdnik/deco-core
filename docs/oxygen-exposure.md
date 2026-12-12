# Oxygen Exposure

> The CNS and OTU clocks as a type

## Overview

`OxygenExposure` holds a diver's running oxygen exposure: the CNS clock and the
OTU count. `DecoModel` owns one and charges it on every update, so most
programs only read it.

```rust
use deco_core::prelude::*;

fn main() -> Result<(), Error> {
    let mut model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    model.record(Meters::new(30.0), Minutes::new(30.0), Gas::nitrox(0.32)?)?;

    let oxygen = model.oxygen();
    println!("CNS {:.0}%  OTU {:.0}", oxygen.cns_percent(), oxygen.otu());
    assert!(oxygen.cns_percent() > 0.0);
    Ok(())
}
```

See [Oxygen Toxicity](oxygen-toxicity) for what the two clocks mean and the
limits behind them.

## OxygenExposure

| Method | Returns | Description |
|---|---|---|
| `OxygenExposure::new()` | `OxygenExposure` | No accumulated exposure. Also the `Default`. |
| `cns_percent()` | `f64` | CNS clock as a percentage. Computers alarm as this approaches 100. |
| `otu()` | `f64` | Accumulated oxygen tolerance units. |
| `accumulate(ppo2, duration)` | `Result<(), Error>` | Charge `duration` at an oxygen partial pressure to both clocks. Nothing accumulates at or below 0.5 bar. |
| `decay_cns(elapsed)` | `Result<(), Error>` | Decay the CNS clock over a surface interval, with a 90 minute half-time. OTU is not decayed. |

**Errors**

- `Error::InvalidInput` for a negative or non-finite pressure (`Field::Ppo2`) or
  duration (`Field::Duration`).
- `Error::NumericalFailure` if a clock would become invalid.

On error the exposure is unchanged.

### Standalone use

`OxygenExposure` works without a model, for example to track a daily OTU budget
across several dives.

```rust
use deco_core::{Bar, Minutes, OxygenExposure};

fn main() -> Result<(), deco_core::Error> {
    let mut exposure = OxygenExposure::new();

    // 30 minutes at 1.4 bar: 30 of the 150 minutes NOAA allows.
    exposure.accumulate(Bar::new(1.4), Minutes::new(30.0))?;
    assert!((exposure.cns_percent() - 20.0).abs() < 1e-9);

    // One half-time at the surface halves the CNS clock and leaves OTU alone.
    let otu = exposure.otu();
    exposure.decay_cns(Minutes::new(90.0))?;
    assert!((exposure.cns_percent() - 10.0).abs() < 1e-9);
    assert_eq!(exposure.otu(), otu);
    Ok(())
}
```

## cns_limit_minutes

`cns_limit_minutes(ppo2)` returns `Option<Minutes>`: the NOAA maximum single
exposure time at a partial pressure, interpolated between table entries.

- `None` below 0.5 bar, where no limit applies.
- From 0.5 to 0.6 bar, the 0.6 bar figure (720 minutes).
- Above 1.6 bar, the 1.6 bar figure (45 minutes), which understates the risk.

```rust
use deco_core::{Bar, Minutes, cns_limit_minutes};

fn main() {
    assert_eq!(cns_limit_minutes(Bar::new(0.4)), None);
    assert_eq!(cns_limit_minutes(Bar::new(1.6)), Some(Minutes::new(45.0)));
    assert_eq!(cns_limit_minutes(Bar::new(2.0)), Some(Minutes::new(45.0)));
}
```

## Constants

| Constant | Value | Description |
|---|---|---|
| `MAX_PPO2_WORKING` | 1.4 bar | The conventional working limit, for the active part of a dive. |
| `MAX_PPO2_DECO` | 1.6 bar | The conventional limit at a decompression stop. The limit gas switch depths are computed against. |
| `CNS_HALF_TIME_MINUTES` | 90.0 | Surface half-time of the CNS clock. |

## How DecoModel charges oxygen

| Model call | Oxygen charged at |
|---|---|
| `record` | The ppO2 of the gas at the depth's true ambient pressure. |
| `record_transit` | The ppO2 at the mean ambient pressure across the leg. |
| `surface_interval` | Air at the surface (below the 0.5 bar floor, so nothing accumulates), then CNS decay. |

## Serialization

With the `serde` feature, `OxygenExposure` serializes, and deserialization
rejects negative or non-finite clocks.

## Related

- [Oxygen Toxicity](oxygen-toxicity) — the concepts
- [Gas](gas) — `ppo2` and maximum operating depth
