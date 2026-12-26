# Oxygen-clock specification

`DecoSpec/Oxygen.lean` proves eight properties of the real formulas used for
CNS and OTU tracking. These are specifications of the library's arithmetic,
not guarantees about physiological risk.

For valid nonnegative durations, the specification leaves both clocks unchanged
at pressure at or below 0.5 bar. Above that threshold, CNS adds `duration/limit`
and OTU adds `duration * ((pressure - 0.5)/0.5)^(83/100)`. The CNS theorem requires
a positive limit; Kani proves the implemented one is, at every pressure
(`cns_clock_limit_is_positive_and_bounded`). The clock charges against
`cns_clock_limit_minutes`, which is the NOAA table up to 1.6 bar and above it a
log-linear continuation floored at one second. `DecoSpec/OxygenLimits.lean`
specifies that continuation; see [below](#the-limit-past-the-table). The
exact-threshold lookup returns a limit, while accumulation deliberately makes no
charge at that threshold.

The checked real properties are:

- Both clocks are unchanged at or below the accumulation threshold.
- Neither clock decreases during a nonnegative-duration exposure.
- Splitting an exposure at fixed pressure and fixed CNS limit preserves the
  resulting CNS and OTU totals.
- CNS recovery stays between zero and the starting clock for nonnegative elapsed
  time and starting clock.
- A 90-minute surface interval halves the CNS clock.
- Consecutive CNS recovery intervals compose by adding their durations.

Recovery reuses the already-proved Haldane specification with zero inspired value
and half-time 90. The split identities are algebraic; negative durations outside
the public API's domain are not justified by these specifications.

## In fixed point

The `FixedOxygen*` files model `src/oxygen.rs` in integers; see
[FIXED.md](FIXED.md) for the number formats. Each bound holds at a real oxygen
pressure within `2^-38` bar of the stored one, which leaves room for the rounding
of depth and gas.

| Quantity | Computed value is within | Theorem |
| --- | --- | --- |
| `log2` | `17/16` steps of `2^-56`, for every nonzero argument | `log2Fx_error` |
| `exp2` | `2^-33`, plus one part in `2^60`, for powers up to 31 | `exp2Fx_error` |
| CNS and daily limit tables | 0.6 milliseconds | `publishedLimits_error` |
| The limit the CNS clock runs against, past the table included | 1 millisecond | `cnsClockLimitFx_error` |
| One CNS charge | `2^-40`, plus one part in 2.6 million of the charge up to 1.6 bar and one in 1000 past it | `cnsCharge_error` |
| One recovery of `t` ms from a clock `c` | `2^-41 + c (t + 8) / 2^64` | `cnsRecoveryFx_error` |
| One OTU dose | `2^-40` units, plus `2^-30` units a minute | `otuDoseFx_error` |

One part in 1000 is the worst case, at the one-second floor: a millisecond of a
limit that has fallen to a second. At 1.7 bar the limit is still 17 minutes.

Recovery never raises the clock or takes it below zero (`cnsRecoveryFx_range`).
Within a segment of the table a higher pressure never gives a longer limit, and
the limit lies between the segment's two (`cnsInterpFx_antitone`).

### Over a dive

`cnsRun_close` and `otuRun_close` take any list of exposures, each an oxygen
pressure and a duration, and bound the difference after it by the starting
difference plus the sum of the terms above. Nothing saturates while the real
clocks stay below `2^22`: 400 million percent, or four million units.

`dive_clocks` does the same for a dive as [FIXED.md](FIXED.md#a-dive) lists it:
stays, moves, and holds and depth changes on a rebreather loop. It shows that
every slice the model charges is at an oxygen pressure within `2^-38` bar of the
real one, and that the slices take the whole of a segment's time
(`segmentExposures_ok`). For scale, a ten-hour dive adds at most a millionth of a
unit to the OTU error, and each full CNS clock charged at or below 1.6 bar
0.00004 percentage points.

Two things to know about the statement:

- **The slices are the method's, not rounding.** A depth change is charged in up
  to 64 slices, each at its middle pressure. The real clocks in the theorem are
  charged over the same slices, at the real pressures. How far slicing is from
  charging continuously is not bounded here; the code puts it at a few percent
  on a steep leg.
- **Exactly half a bar is excluded.** There the real CNS clock itself jumps
  between charging and recovering, so the theorem asks that the stored and the
  real pressure of each exposure lie on the same side of it.

## The limit past the table

`DecoSpec/OxygenLimits.lean` proves ten properties of the real formula the CNS
clock uses above 1.6 bar, where the NOAA table ends:

```text
continuation(p) = 45 * (45/120) ^ ((p - 1.6) / 0.1)
clock limit(p)  = table(p)                        for p <= 1.6
                = max(1/60, continuation(p))      for p >  1.6
```

- The continuation is 45 minutes at 1.6 bar and 120 at 1.5: it passes through
  the table's last two entries, so it is that segment's own line in the
  logarithm of the limit, and meets the table without a step.
- Each further 0.1 bar multiplies it by 45/120.
- It is positive everywhere and never rises with pressure.
- The clock's limit equals the table's value up to 1.6 bar. Past it, it lies
  between one second and 45 minutes, and never rises with pressure.
- It is positive whenever the table's value is, so charging against it never
  lowers the clock.

These are facts about the formula. They do not say the formula describes oxygen
tolerance: no published table names limits above 1.6 bar, and the continuation
is an extrapolation. `cnsClockLimitFx_error` bounds the error of the integer code
that evaluates it.
