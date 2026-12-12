Compartments, gas kinetics, M-values and the ceiling.

## Overview

Under pressure the body absorbs inert gas (nitrogen, helium) from what the
diver breathes. Ascend too quickly and that gas leaves solution faster than it
can be exhaled. A decompression model estimates how much gas the body holds and
how shallow the diver may go without exceeding a tolerated excess.

Bühlmann's ZH-L16 does this in three steps:

1. **Kinetics** — track the gas held by 16 compartments over time.
2. **M-values** — give each compartment a limit that depends on ambient pressure.
3. **Ceiling** — find the lowest pressure at which every compartment is within its limit.

## Compartments

The body is modelled as 16 independent *compartments*. They are not organs; each
is a theoretical tissue defined by a *half-time*, the time it takes to close
half the gap between what it holds and what the diver is breathing. Nitrogen
half-times run from 4 or 5 minutes (compartment 1) to 635 minutes
(compartment 16). Helium moves about 2.65 times faster and has its own table.

Fast compartments load and unload quickly and control short, deep dives. Slow
compartments dominate long exposures and repetitive diving.

Each compartment holds a nitrogen *tension* and a helium tension, both in bar.
See [`Tissues`](crate::Tissues) for the type that stores them.

## Inspired gas pressure

Gas is humidified in the lungs before it reaches the blood, so water vapour
displaces a fixed part of every breath. The inert gas pressure a compartment is
driven towards is:

```text
P_alv = fraction * (P_ambient - P_water_vapour)
```

with `P_water_vapour = 0.0627 bar`, the value Bühlmann used
(`Bar::WATER_VAPOUR`).

## Kinetics

### Constant depth: Haldane's equation

At a fixed ambient pressure each compartment approaches the inspired pressure
exponentially:

```text
P(t) = P_alv + (P_0 - P_alv) * 2^(-t / halftime)
```

`P_0` is the tension at the start of the interval. After one half-time the gap
has halved; after six it is under 2% of where it began.

This is what `DecoModel::record` applies. It assumes the inspired pressure does
not change across the interval, which is true at a stop and on the bottom.

### Changing depth: Schreiner's equation

During an ascent or descent the inspired pressure changes continuously. The
Schreiner equation integrates Haldane's across a linear pressure change:

```text
P(t) = P_alv0 + R(t - 1/k) - (P_alv0 - P_0 - R/k) * e^(-kt)
```

where `R` is the rate at which the inspired inert gas pressure changes and
`k = ln2 / halftime`. With `R = 0` it collapses back to Haldane's equation.

This is what `DecoModel::record_transit` applies. It charges a travel leg at the
pressure the diver was actually at throughout, rather than at either endpoint.

### Which to use

| Situation | Call | Why |
|---|---|---|
| Dive computer sampling depth every second or two | `record` | Each interval is so short that treating pressure as constant is harmless. |
| Planner projecting a move that has not happened yet | `record_transit` | A whole travel leg at one pressure would be charged wrongly. |

`plan_ascent` uses `record_transit` for every travel leg.

## M-values

A compartment tolerates some excess: its tension may exceed ambient pressure by
a bounded amount. Bühlmann expressed the limit as a straight line in ambient
pressure:

```text
M(P) = a + P / b
```

`a` and `b` are published per compartment and per gas; see
[coefficient tables](crate::tables). Fast compartments tolerate large excesses,
slow compartments very little.

### Trimix

A compartment holding both nitrogen and helium does not get two limits. It gets
one, from coefficients blended in proportion to the tensions present:

```text
a = (a_N2 * P_N2 + a_He * P_He) / (P_N2 + P_He)
b = (b_N2 * P_N2 + b_He * P_He) / (P_N2 + P_He)
```

## The ceiling

Solving `M(P) = tension` for `P` gives the lowest ambient pressure a compartment
tolerates:

```text
P_ceiling = (tension - a) * b
```

The diver's ceiling is the highest of the 16, set by the *controlling
compartment*. Converted to a depth through the [environment](crate::Environment), it
is the shallowest depth the diver may ascend to right now.

- Ceiling at or above the surface: the diver may surface directly.
- Ceiling below the surface: the diver owes decompression.

`DecoModel::raw_ceiling` reports this unmodified Bühlmann ceiling.
`DecoModel::ceiling` applies [Gradient Factors](crate::guide::gradient_factors) first, which
is the figure a diver must respect.

## From ceiling to schedule

A ceiling says how shallow the diver may be now. It does not say how long they
must wait to go shallower. The planner closes that gap with a loop:

1. Round the ceiling up to the next stop increment (3 m by default).
2. Ascend there at the configured rate.
3. Hold, one minute at a time, until the ceiling lifts past the next increment.
4. Repeat until the surface is reachable.

See [`DecoModel::plan_ascent`](crate::DecoModel::plan_ascent) for the API and
[Planning a Dive](crate::guide::planning) for a worked example.

## What the model does not do

- It models dissolved gas only. There is no bubble model.
- It knows nothing about the individual diver: age, fitness, hydration,
  temperature and workload are not inputs.
- The helium coefficients rest on thinner evidence than nitrogen's. Bühlmann
  never validated the helium table against dive data the way he did nitrogen's.
- A schedule that satisfies the model is not a guarantee against decompression
  sickness.
