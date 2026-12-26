# The fixed-point model

The library computes in integers. These files model the integer operations it
performs, in the order it performs them, and bound how far each result is from
the real-number model. Nothing is assumed about rounding: every bound is derived
from integer division.

A pressure is a count of `2^-40` bar, a gas fraction, gradient factor or `b` a
count of `2^-31`, a depth a count of micrometres and a duration a count of
milliseconds. A "64-bit fraction" is a count of `2^-64`.

## From the kernels to the ceiling

| File | Models | Main result |
| --- | --- | --- |
| `FixedArithmetic` | `mul_wide`, `scale`, `divide_wide`, `divide_mixed`, `share`, `portion`, `divide_by_share`, `to_share` in `src/fixed.rs` | The 32-bit halves add up to the exact product and quotient, with no partial result leaving 64 bits. `scale` is to nearest; `share` is within `2^-30` |
| `FixedTables` | `src/fixed_tables.rs` | `LN_2`, `INV_LN_2_FRACTION`, `NODE_UPTAKE` and `INV_FACTORIAL` are each within `2^-64` of the number they stand for |
| `FixedUptake` | `HalfTime::uptake` | Within `(t + 8) / 2^64` of `1 - 2^(-t/h)`, for every duration `t` and half-time `h` in milliseconds (`uptakeOf_error`) |
| `FixedRamp` | `HalfTime::ramp_uptake` | Within `(7 t + 70) / 2^64`, for `t` up to `2^50` and `h` up to `2^26` (`rampOf_error`) |
| `TensionRun` | (real numbers) | The solution of the tissue equation for any continuous inspired pressure: it splits at any time, and never amplifies a difference in its inputs |
| `FixedTissue` | `haldane_tension`, `schreiner_tension` in `src/tissue.rs` | One update adds at most `2^-41 + (t + 10) / 2^56` bar at constant depth and `2^-40 + (t + 10) / 2^56` on a transit, for any ramp (`fxStep_close`) |
| `FixedPressure` | `water_pressure`, `ambient_at`, `inspired` | Ambient pressure within `2^-41` bar, inspired within `2^-40` of the real one at that ambient pressure |
| `LoopInput`, `FixedLoop`, `FixedLeg`, `FixedLegRun` | `Rebreather::drive_at`, `hold_loop_unchecked`, `ramp_loop_unchecked` | A hold and a depth change on a rebreather loop, across its boundaries or not |
| `FixedDive` | A dive as a list of segments | `run_close`, below |
| `CeilingBounds` | (real numbers) | How far the real ceiling moves with the tensions and coefficients |
| `FixedCeiling` | `blend`, `compartment_ceiling`, `refresh_gradient_reference` | The reported ceiling is safe (`ceilingFx_safe`), and the reference covers every compartment to within `2^-26` bar (`refreshFx_covers`) |
| `FixedCeilingTight` | the same search | The reported ceiling is not needlessly deep (`ceilingFx_tight`) |
| `FixedModel` | the chain | `dive_ceiling`, below |
| `FixedLog`, `FixedExp` | `log2`, `exp2` | Within `17/16` steps of `2^-56`, and `2^-33` plus one part in `2^60` (`log2Fx_error`, `exp2Fx_error`) |
| `FixedOxygen`, `FixedOxygenLimit`, `FixedOxygenClock`, `FixedOxygenDose` | `src/oxygen.rs` | Every limit within a millisecond, every dose within `2^-30` units a minute; see [OXYGEN.md](OXYGEN.md#in-fixed-point) |
| `FixedOxygenRun`, `FixedOxygenDive` | `expose_unchecked`, and `charge_slices` in `src/model.rs` | Both oxygen clocks over a dive (`dive_clocks`) |

## A dive

A dive is a list of segments: a stay at a depth, a move between two depths, or a
hold or a depth change on a rebreather loop, each on a gas for a duration. The
real model solves the tissue equation with the real inspired pressure along each
segment. The computed one is the code's, path for path.

`run_close`: after any such list, a computed tension is within `e + Σ budget` of
the real one, where

- `e` is the inspired pressure's own rounding, or the starting difference if that
  is larger: `2^-39` bar, or `2^-26` for a dive with a loop segment. It does not
  add up over a dive.
- A stay or a loop hold of `t` milliseconds has a budget of
  `2^-41 + (t + 10) / 2^56` bar.
- A move has `2^-40 + (t + 10) / 2^56`, however steep.
- A depth change on a loop, no faster than `W` bar a minute, has
  `3 (2^-40 + (t + 10) / 2^56 + (W + 1) / 2^28)`. The last term is there because
  the leg is cut at whole milliseconds, so it can run past one of the loop's
  boundaries for up to two milliseconds before the code changes formula.

`dive_ceiling`: at the ceiling the model reports after the dive, and at every
deeper pressure up to 16 bar, the real model's allowance for the real tensions
falls short of them by at most `2^-23 + 140 (e + Σ budget)` bar. For scale:

| Dive | Shortfall at most |
| --- | --- |
| A thousand open-circuit stays over ten hours | 0.26 microbar |
| Ten hours recorded every second, as moves | 5 microbar |
| A loop anywhere in the dive adds | 2.1 microbar |
| Each depth change on a loop at 3 bar a minute adds | 6.3 microbar |

The `140` is a worst case up to 16 bar: how much the allowance moves with the
blended `b`, times how much that moves with the tensions.

The refreshed reference is part of the statement, not an assumption: the theorem
takes the tensions and coefficients of all compartments, and whatever reference
there was before.

## The ceiling search

The search counts pressure in steps of `2^-27` bar, about 7.5 nanobar, and rounds
every quantity towards the deeper answer.

- One step shallower than the reported pressure, the real allowance is short of
  the tension by at most two and a half steps (`ceilingFx_safe`).
- No pressure the real model allows with 17 steps to spare, 0.13 microbar, is
  more than one step shallower than the reported one (`ceilingFx_tight`). It asks
  that the reference cover the compartment with the same margin.

## Domain

`SiteOK`, `SegmentOK` and `Coefficients` state the domain in Lean:

- ambient pressures up to 16 bar, a surface pressure of at least the water vapour
  pressure, and depths not above the surface;
- valid gas fractions, `o2 + he ≤ 1`, in the steps the library stores. The library
  also accepts a pair that adds up to one step more than one, from rounding two
  fractions separately, and gives it no nitrogen; the theorems leave that out;
- half-times from one minute to `2^26` milliseconds, which holds for every
  published one;
- on a loop, a setpoint up to 8 bar, a diluent of at most half oxygen, and depth
  changes from one millisecond to `2^26` of them, over 18 hours;
- for the ceiling, `GF Low ≤ GF High`, the published coefficients, stored
  tensions between zero and 16 bar, and a compartment whose real total is at least
  a quarter bar, which is any that has breathed air.

## What this rests on

- **The Lean definitions are the Rust code's operations.**
  [`../extracted`](../extracted/README.md) proves it for most of them, about a
  translation of the Rust source, and lists which. For the rest, and for the tools
  that translate, it is by reading. `../check_fixed_model.py` checks what can be checked cheaply:
  that the constants are the ones in the Rust source, that the published
  coefficients and half-times meet the assumptions above, and that the kernels'
  definitions reproduce the test vectors the Rust unit tests use and stay within
  the stated bounds on sampled inputs.
- **Integers here do not wrap.** The kernels' partial products and quotients are
  shown to fit. For the rest, Kani checks the functions it covers for overflow
  ([../README.md](../README.md)), and the library's own checks run in every
  debug-build test.
- `dive_ceiling` takes the stored tensions to be in range at the start and the
  end of the dive, and the blended coefficients to be in theirs. The model
  validates the first on every update, and Kani proves the second.

## Open

- How far charging the oxygen clocks in slices is from charging them continuously
  along a depth change. That is the method's error, not rounding.
- The pressure at altitude, `src/environment.rs`, which goes through `log2` and
  `exp2`: the kernels are bounded, the formula built on them is not.
- A proved link to the Rust code for what [`../extracted`](../extracted/README.md)
  does not cover.
