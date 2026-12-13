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

### The limit for a day

The same NOAA table has a second column: the most exposure in total across any
24 hours. From 1.0 bar down it is the single-exposure limit; above that it is
longer, because a diver who has used up one exposure may dive again after a
break.

| ppO2 (bar) | 1.0 | 1.1 | 1.2 | 1.3 | 1.4 | 1.5 | 1.6 |
|---|---|---|---|---|---|---|---|
| Single (min) | 300 | 240 | 210 | 180 | 150 | 120 | 45 |
| Daily (min) | 300 | 270 | 240 | 210 | 180 | 180 | 150 |

`cns_daily_limit_minutes` returns it. The CNS clock is charged against the
single-exposure limit and decays; nothing in the model counts time against the
daily one. It is there to plan a day's diving against.

### Above 1.6 bar

The table stops at 1.6 bar. Past that point tolerance falls off steeply and
unpredictably, and no published table names a number. Running the clock at the
1.6 bar rate for any higher pressure would understate the exposure badly, so
the clock continues the table's last segment, 120 minutes at 1.5 bar and 45 at
1.6, as a straight line in the logarithm of the limit. Each further 0.1 bar
cuts the limit to 45/120 of what it was:

| ppO2 (bar) | 1.6 | 1.7 | 1.8 | 1.9 | 2.0 |
|---|---|---|---|---|---|
| Limit (min) | 45 | 16.9 | 6.3 | 2.4 | 0.9 |

This is an extrapolation, not data, and nobody should plan to be there. Its
purpose is that a clock which has been there says so. Subsurface extends the
table the same way. The limit is never taken below one second, so the clock
stays finite at any pressure.

`cns_limit_minutes` is the table alone and returns 45 minutes above 1.6 bar.
`cns_clock_limit_minutes` is what the clock runs against.

### Recovery

At or below 0.5 bar of oxygen the CNS clock is not being charged, and it
decays with a 90 minute half-time (`CNS_HALF_TIME_MINUTES`), the figure dive
computers commonly use. That happens wherever the diver is: at the surface,
which is what `DecoModel::surface_interval` records, and also in the water, on
the shallow part of an air dive or through hours in a habitat. A clock that
only recovered at the surface would climb without limit over a day-long dive
however little oxygen the diver was breathing for most of it.

## OTU

Oxygen tolerance units accumulate as:

```text
OTU = t * ((ppO2 - 0.5) / 0.5) ^ 0.83
```

with `t` in minutes. One minute at 1.0 bar is one unit.

The REPEX limits are on the total for an exposure of so many days, because a
diver who has not been exposed recently tolerates more on the first days than
on later ones:

| Days | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | then |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Total OTU | 850 | 1400 | 1860 | 2100 | 2300 | 2520 | 2660 | 2800 | 2970 | 3100 | 300 a day |

`repex_otu_limit(days)` returns them. They are Table 1 of R. W. Hamilton,
"Tolerating oxygen exposure", *SPUMS Journal* 27(1), 1997, restating the Repex
report (NOAA Technical Report 88-1A, 1988), and are empirical upper limits
drawn from operational exposures.

OTU is **not** decayed over a surface interval. It is a daily budget, and the
REPEX limits already account for recovery between days. `DecoModel::reset_otu`
starts the count again for a new day; noting each day's total against a
multi-day limit is up to the caller.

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

On a travel leg, oxygen is charged in slices, each at the pressure in its
middle: one slice for every 0.05 bar of oxygen pressure the leg covers, up to
64. The CNS limit falls so fast near the top of the table that charging a long
leg at its mean pressure understates it.

## Related

- [`OxygenExposure`](crate::OxygenExposure) — the two clocks as a type
- [`Rebreather`](crate::Rebreather) — holding ppO2 at a setpoint
