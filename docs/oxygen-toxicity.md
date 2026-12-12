The CNS clock and OTU, tracked separately from inert gas.

## Overview

Oxygen constrains a dive for reasons that have nothing to do with
decompression. Two clocks run at once:

- **CNS**, the acute one. Above roughly 1.6 bar of oxygen the central nervous
  system can seize with little warning, which underwater is usually fatal.
  Tracked as a percentage of the NOAA single-exposure limit.
- **OTU**, the cumulative one. Long exposure well below the seizure threshold
  irritates the lungs. Tracked as a running unit count across a whole day or
  trip.

`DecoModel` updates both on every `record` and `record_transit`. Read them
through `model.oxygen()`; see [`OxygenExposure`](crate::OxygenExposure) for the API.

## Partial pressure of oxygen

Both clocks are driven by the partial pressure of oxygen:

```text
ppO2 = fraction_O2 * P_ambient
```

This uses ambient pressure directly, without subtracting water vapour. That is
the convention every oxygen exposure limit is quoted against.

Below 0.5 bar neither clock accumulates.

## The CNS clock

NOAA publishes a maximum single-exposure time for each partial pressure:

| ppO2 (bar) | Limit (min) |
|---|---|
| 0.6 | 720 |
| 0.7 | 570 |
| 0.8 | 450 |
| 0.9 | 360 |
| 1.0 | 300 |
| 1.1 | 240 |
| 1.2 | 210 |
| 1.3 | 180 |
| 1.4 | 150 |
| 1.5 | 120 |
| 1.6 | 45 |

Time spent at a given ppO2 is charged as a fraction of its limit, and the
fractions add up. Thirty minutes at 1.4 bar is 20% of the clock. Between table
entries the limit is interpolated linearly.

Above 1.6 bar the table runs out and the 1.6 figure is used. This understates
the risk: past that point tolerance falls off steeply and unpredictably, and no
published table is willing to name a number.

### Recovery

At the surface the CNS clock decays with a 90 minute half-time
(`CNS_HALF_TIME_MINUTES`), the figure dive computers commonly use.
`DecoModel::surface_interval` applies this.

## OTU

Oxygen tolerance units accumulate as:

```text
OTU = t * ((ppO2 - 0.5) / 0.5) ^ 0.83
```

with `t` in minutes. One minute at 1.0 bar is one unit.

The REPEX limits allow roughly 850 units on a single day, dropping to about 700
per day over two days and 300 per day across a ten day trip.

OTU is **not** decayed over a surface interval. It is a daily budget, and the
REPEX limits already account for recovery between days. Tracking the budget
across days is up to the caller.

## Working and decompression limits

| Constant | Value | Used for |
|---|---|---|
| `MAX_PPO2_WORKING` | 1.4 bar | The active part of a dive, where the diver is swimming. |
| `MAX_PPO2_DECO` | 1.6 bar | A decompression stop, where the diver is stationary and resting. |

The decompression limit is what gas switch depths are computed against, and it
is what puts pure oxygen at 6 m. See [`Gas`](crate::Gas) for maximum operating depth.

## True pressure, not convention

Maximum operating depth is reckoned against a flat 1 bar surface pressure by
convention. The CNS and OTU clocks are not: they are charged against true
ambient pressure throughout, with no convention and no tolerance, because they
are physiological limits rather than planning conventions.

On a travel leg, oxygen is charged at the mean ambient pressure across the leg.

## Related

- [`OxygenExposure`](crate::OxygenExposure) — the two clocks as a type
- [`Rebreather`](crate::Rebreather) — holding ppO2 at a setpoint
