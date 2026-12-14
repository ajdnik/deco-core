# Oxygen-clock specification

`DecoSpec/Oxygen.lean` proves eight properties of the real formulas used for
CNS and OTU tracking. These are specifications of the library's arithmetic,
not guarantees about physiological risk.

For valid nonnegative durations, the specification leaves both clocks unchanged
at pressure at or below 0.5 bar. Above that threshold, CNS adds `duration/limit`
and OTU adds `duration * ((pressure - 0.5)/0.5)^(83/100)`. The CNS theorem requires
a positive limit. Separate unstubbed Kani verification of the actual
`cns_limit_minutes` establishes that finite pressures at or above 0.5 receive a
finite table limit between 45 and 720 minutes. The clock charges against
`cns_clock_limit_minutes`, which is that table up to 1.6 bar and above it a
log-linear continuation floored at one second. `DecoSpec/OxygenLimits.lean`
specifies that continuation; see [below](#the-limit-past-the-table). Its
floating-point evaluation is covered by tests, not by Kani: the harness for it,
`cns_clock_limit_is_positive_and_bounded`, goes through `libm::pow` on a
symbolic exponent and exceeds the 15-minute timeout, so it sits under
`cfg(kani_expensive)` outside the passing inventory. The exact-threshold lookup returns a
limit, while accumulation deliberately makes no charge at that threshold.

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

Kani also proves the actual table is nonincreasing in pressure: every table
node returns its published limit exactly (`cns_limit_nodes_are_exact`), and ten
per-segment harnesses prove `p <= q` implies `limit(q) <= limit(p)` within each
segment, endpoints included. Exact nodes let the segments compose by
transitivity; together with the tails this gives a nonincreasing limit on all
finite pressures at or above 0.5 bar.

The node harness runs by default. The ten segment harnesses exceed the
default 5-minute per-harness timeout, even restricted to adjacent pairs of
binary64 values, and sit under `cfg(kani_expensive)` outside the passing
inventory. Run them with
`RUSTFLAGS="--cfg kani_expensive" cargo kani --harness cns_limit_monotone_segment_0`.

Monotonicity is instead proved under the binary64 rounding model, in
`DecoSpec/CnsMonotone.lean` (1 theorem). Within a segment the limit is
`m0 + (m1 - m0) * ((p - p0) / (p1 - p0))` with every operation rounded; each
step is monotone under nearest rounding, the span is positive and the table
falls, so the rounded limit never rises with pressure (`fpCnsInterp_antitone`).
With the exact nodes from Kani, the limit is nonincreasing over the whole
table. As with the other rounding results, the operation sequence is matched to
the Rust code by reading.

## Remaining implementation obligations

The OTU specification uses the exact decimal exponent `83/100`. Rust's `0.83`
literal is a nearby binary64 value, so a future implementation error bound must
include exponent conversion as well as `libm::pow` accuracy. CNS table
interpolation rounding, accumulation rounding and overflow rejection/rollback
also need refinement proofs. The `exp2`-based recovery is refined in
`DecoSpec/OxygenRounding.lean` (2 theorems): libm's exp2 is within
`2^-47 + 2^-1074` of `2^x` on every finite nonpositive argument
(`exp2Output_accuracy`), and the computed recovery of a clock up to 16 is
within `2^-47 + 16 (2^-47 + 2^-1074)` plus the rounded division's share of the
real `cnsRecovery` (`fpCnsRecovery_error`). Table range
verification alone does not establish those properties. The specifications do
not model OTU recovery; the production surface-interval code retains OTU.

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
is an extrapolation. Nor do they cover `libm::pow`, which evaluates it; the Kani
harness for the implemented function's range exceeds its time limit and sits
outside the passing inventory.
