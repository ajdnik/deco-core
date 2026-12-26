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

`DecoSpec/FixedOxygen.lean` models two parts of `src/oxygen.rs`; see
[FIXED.md](FIXED.md) for the number formats.

- Recovery never raises the clock or takes it below zero
  (`cnsRecoveryFx_range`). For a clock `c` and `t` milliseconds it is within
  `2^-41 + c (t + 8) / 2^64` of the real `cnsRecovery` (`cnsRecoveryFx_error`).
- Within a segment of the table a higher pressure never gives a longer limit, and
  the limit lies between the segment's two (`cnsInterpFx_antitone`). A segment
  ends on the table's own entry (`cnsInterpFx_end`), so the limit never rises with
  pressure along the whole table.

Still open: error bounds for the oxygen units, whose exponent `0.83` goes through
`log2` and `exp2`, for the limit past the table, which does too, and for charges
added up over a dive. Tests compare all three with high-precision or
floating-point references.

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
is an extrapolation. Nor do they bound the error of the fixed-point `exp2` that
evaluates it.
