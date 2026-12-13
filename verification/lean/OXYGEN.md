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
log-linear continuation floored at one second, so positive; the continuation
is covered by tests, not by Kani: the harness for it,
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
default 5-minute per-harness timeout and sit under `cfg(kani_expensive)`,
outside the passing inventory, so monotonicity is not yet established by the
default suite. Run them with
`RUSTFLAGS="--cfg kani_expensive" cargo kani --harness cns_limit_monotone_segment_0`.

## Remaining implementation obligations

The OTU specification uses the exact decimal exponent `83/100`. Rust's `0.83`
literal is a nearby binary64 value, so a future implementation error bound must
include exponent conversion as well as `libm::pow` accuracy. CNS table
interpolation rounding, accumulation rounding, overflow rejection/rollback, and
the `exp2`-based recovery implementation also need refinement proofs. Table range
verification alone does not establish those properties. The specifications do
not model OTU recovery; the production surface-interval code retains OTU.
