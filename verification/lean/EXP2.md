# exp2 accuracy certificates

All three finite, nonpositive input regions used by the Haldane kernel and CNS
recovery now have audited accuracy theorems. `DecoSpec/Exp2Limits.lean` covers
the near-zero and underflow regions; `DecoSpec/Exp2Reduction.lean` covers the
central table/polynomial region. They are conditional on the binary64
operation contracts and on the Rust/Lean correspondence described below, which
is tested, not proved.

| Actual libm 0.2.16 input region | Implementation evidence | Lean accuracy result |
| --- | --- | --- |
| `-2^-54 < x <= 0` | `exp2_nonpositive_tiny_range` proves the returned value is exactly 1 | `exp2_tiny_accuracy`: absolute error at most `log(2) / 2^54` |
| Finite `x <= -1075` | `exp2_nonpositive_underflow_range` proves the returned value is exactly 0 | `exp2_underflow_accuracy`: absolute error at most `2^-1075` |
| `-1075 < x <= -2^-54` | `exp2_nonpositive_polynomial_range` proves range and covers a subnormal result | `binary64_exp2_central_accuracy`: error at most `2^x / 2^47 + 2^-1075` |

The tiny-region mathematical theorem includes the left endpoint, but the
implementation harness excludes it because libm dispatches that input to the
table/polynomial path. The table above deliberately retains the implementation
partition. No claim is made for infinite or NaN arguments, or for the x87
implementation selected by some 32-bit x86 targets.

## Haldane composition

`binary64_haldane_tiny_error` substitutes the explicit tiny-region libm budget
into the binary64 Haldane theorem. Its rounded decay is fixed to one. It still
uses the finite nearest-rounding operation contracts described in
[BINARY64.md](BINARY64.md).

For the underflow tail, the earlier global Lipschitz bound could become loose
because the absolute division error grows with the quotient. Instead,
`haldane_underflow_decay_error` uses the mixed rounding contract

```text
|argument - q| <= 2^-53 * |q| + 2^-1075
```

to prove that `q <= -1074` whenever `q <= 0` and the rounded argument is at most
`-1075`. Thus the decay error is at most one least positive subnormal, `2^-1074`,
independently of duration. `binary64_haldane_underflow_error` composes that result:

```text
|modeled rounded Haldane output - real Haldane output|
    <= 16 * 2^-1074 + 10^-13 bar
```

Its domain is finite endpoint tensions in `[0,16]`, finite nonnegative duration
up to `f64::MAX`, half-time at least one, nearest-rounded division and
interpolation, and an argument in the underflow tail. The rounded decay is fixed
to zero, matching the separate Kani output proof.

## Real-polynomial approximation certificate

`DecoSpec/Exp2Polynomial.lean` adds seven audited theorems. The five coefficients
are interpreted with `binary64Decode` from the exact exponent and fraction fields
of libm 0.2.16's `p1` through `p5` literals. Rational equalities are checked by
Lean; no host floating-point calculation is used in the proof.

An 80-term logarithm series with a proved remainder encloses `log(2)` between
`0.693147180559945309417230` and `0.693147180559945309417234`. The coefficient
certificates then bound each deviation from `log(2)^n / n!`. Combining those
bounds with the exponential Taylor remainder gives:

```text
P(z) = 1 + z*(p1 + z*(p2 + z*(p3 + z*(p4 + z*p5))))
|z| <= 1/500  =>  |P(z) - exp(z*log(2))| <= 10^-18
```

This interval is slightly wider than libm's stated `2^-9 + 2^-39` reduction
radius. The theorem covers every real argument in that interval; it does not
establish that Rust's reduction actually lands there. The bound is conservative
and does not prove libm's tighter source-comment accuracy claim. Real evaluation
of this polynomial also does not model rounding or libm's interleaving with the
table multiplier.

## Table certificates and real composition

`Exp2TableCertificate.lean` supplies an analytic certificate rule: a 20-term
rational Taylor check, the certified logarithm enclosure, and a proved remainder
bound establish absolute table error at most `10^-19`.

`Exp2Table.lean` applies that rule to all 256 entries of the pinned libm table.
Each value and offset uses the exact binary64 sign, exponent and fraction fields,
decoded to an exact rational by `binary64DecodeQ` (proved equal to
`binary64Decode` in `Exp2TableRational.lean`). For every index `0 <= i < 256`:

```text
c_i = (i - 128)/256 + eps_i
|c_i| <= 3/5        |eps_i| <= 2^-39
|table_i - exp(c_i * log(2))| <= 10^-19
```

The 768 inequalities are evaluated in exact rational arithmetic by the Lean
kernel (`decide +kernel` on one `List.all` check); `exp2_entry_of_checks`
transfers them to the real certificate rule. There is no `native_decide` and no
compiler trust: the axiom audit shows only `propext`, `Classical.choice` and
`Quot.sound`. Perturbing one table value by 10^4 ulps makes the check fail. The
whole table builds in seconds.

An earlier formulation used 256 `norm_num` Taylor proofs and an
`interval_cases` aggregate. It never compiled: each entry took 10-30 minutes and
then exceeded an internal heartbeat limit that `set_option maxHeartbeats` does
not raise, and the aggregate also failed on `0`/`1` numeral casts.

`Exp2Composition.lean` combines the table and polynomial bounds. For every table
index and every real `|z| <= 1/500`:

```text
|table_i * P(z) - exp((c_i + z) * log(2))| <= 4 * 10^-18
```

This is real-arithmetic composition. It does not assert that floating-point
argument reduction produces the mathematical `c_i + z`, or that libm evaluates
these expressions without rounding. The conservative absolute bounds do not
establish the source comment's tighter peak-ULP claim.

The table is generated from `libm 0.2.16` with its upstream license notice
preserved. The generator verifies the source SHA-256, exact dependency pin and
lockfile version. From the repository root, reproduce or check it with Python
3.11 or newer:

```sh
cargo fetch --locked
python3 verification/generate_exp2_table.py --check
# To regenerate after an intentional certificate update:
python3 verification/generate_exp2_table.py
```

CI checks byte-for-byte regeneration before building Lean. The generator is not
trusted to prove anything: Lean checks every arithmetic certificate, and the
axiom audit includes the aggregate table and composition theorems. Adversarial
checks confirm that modified source or generated output is rejected.

## Rounded table/polynomial core

`Exp2Evaluation.lean` models each multiplication and addition separately in the
order used by libm. Three theorems establish a stable Horner-step contract, its
four-step composition with the exact coefficients, and the full rounding budget:

```text
h = rounded Horner evaluation of p1 + z*(p2 + z*(p3 + z*(p4 + z*p5)))
q = rnd(table * z)
r = rnd(table + rnd(q * h))
|r - table * P(z)| <= 2^-51
```

The hypotheses are `|table| <= 3`, `|z| <= 1/500`, and finite nearest rounding
for exact operation results of magnitude at most 31. The proof bounds each
intermediate's magnitude and charges it the rounding error of its own binade
(`binary64_pow2_error`: at most `2^(k-54)` for a value of magnitude at most
`2^k`), including subnormals. It does not assume relative-only error bounds
near zero.

Two further composition theorems derive the required bound on every concrete
table value and combine the arithmetic and approximation budgets:

```text
|roundedCore(table_i, z) - exp((c_i + z) * log(2))| <= 2^-50
```

This applies to all 256 entries and all real reduced inputs `|z| <= 1/500`, under
the nearest-rounding contract. The budget is a few units in the last place; it
does not establish correct rounding or the source's peak-ULP claim.

## Model correspondence test

`tests/exp2_model/main.rs` transcribes the Lean model (`binary64HornerStep`,
`binary64Exp2Horner`, `binary64Exp2Core`), plus an explicit nearest-multiple
reduction and single-rounding scaling, into plain `f64` operations, one rounding
per Lean `rnd`. It asserts bit-equality with `libm::exp2` on every table node and
tie between nodes over two binades, the region boundaries, subnormal outputs,
and a seeded 200,000-input sweep of `-1075 < x <= -2^-54`. It also checks the
hypotheses the rounded-core theorem assumes (`|table| <= 3`, `|z| <= 1/500`) and
that the reduction subtraction is exact. Reassociating the core multiplication
makes the test fail, so it does constrain operation order. The table fixture
`tests/exp2_model/table.rs` is emitted and `--check`ed by the same generator.

This is testing evidence, not a proof: it shows the Lean model's operation
order is the one libm executes and that the remaining reduction/scaling
obligations are true on the sampled inputs.

## Central region: reduction and scaling

`Exp2Reduction.lean` adds ten audited theorems for finite `-1075 < x <= 0`. The
operations outside the rounded core are explicit nearest-rounding premises, in
the order libm performs them:

```text
s  = rnd(x + redux)        redux = 0x1.8p52 / 256 = 3 * 2^43
uf = rnd(s - redux)
z0 = rnd(x - uf)
z  = rnd(z0 - eps_i)
r  = core(table_i, z)      (Exp2Evaluation.lean)
result = rnd(r * 2^scale)  (scalbn)
```

- `exp2_redux_nearest`: binary64 values of magnitude at least `2^44` lie on the
  `1/256` grid, so `s = redux + k/256` with `|x - k/256| <= 1/512`.
- `exp2_reduction_exact`: `uf = k/256` and `z0 = x - k/256` exactly, for any
  binary64 `x` (both subtractions are representable).
- `exp2_offset_rounding`: the offset subtraction errs by at most `2^-62` and
  keeps `|z| <= 1/500`, the polynomial certificate's domain.
- `exp2_index_scale`: `k/256 = scale + (i - 128)/256` with `i = (k+128) mod 256`
  and `scale = (k+128) div 256 <= 0`.
- `exp2_scaled_accuracy` / `binary64_exp2_central_accuracy`: with one mixed
  relative/absolute rounding of the scaled result (including subnormal results),

```text
|result - 2^x| <= 2^x / 2^47 + 2^-1075
```

`binary64_haldane_central_error` composes this with the binary64 Haldane
contracts. No exp2 error premise remains. The output's lower bound of zero is
proved (`binary64_exp2_central_nonneg`, below); its upper bound of one is taken
from the Kani harness `exp2_nonpositive_polynomial_range`:

```text
|modeled rounded Haldane output - real Haldane output|
    <= 16 * (2^-47 + 2^-1075 + log(2) * (|t/halfTime| / 2^53 + 2^-1075)) + 10^-13 bar
```

## One bound for every argument

`DecoSpec/Exp2Haldane.lean` joins the three regions. `Exp2Output` describes
what libm returns for a finite, nonpositive argument: exactly one near zero,
zero past underflow, and in between the rounded core scaled by `2^scale`.
`binary64_haldane_error` then bounds the modeled Haldane output, whichever region
the argument falls in, by the central region's bound, which dominates the other
two:

```text
|modeled rounded Haldane output - real Haldane output|
    <= 16 * (2^-47 + 2^-1075 + log(2) * (|t/halfTime| / 2^53 + 2^-1075)) + 10^-13 bar
```

The central output's lower bound of zero is now proved rather than taken from
Kani (`binary64_exp2_central_nonneg`): every binary64 value is a whole multiple
of the least subnormal, and the accuracy bound keeps the output above minus one
of them. Its upper bound of one is still taken from the Kani harness
`exp2_nonpositive_polynomial_range`, and the exact outputs near zero and past
underflow from `exp2_nonpositive_tiny_range` and
`exp2_nonpositive_underflow_range`.

## Remaining certificate work

The theorems model each libm operation as a separately rounded binary64 result,
and model Rust's bit-level extraction of `i` and `scale` from `s` as the integer
decomposition above. `tests/exp2_model` checks that this model reproduces
`libm::exp2` bit for bit on boundaries, table nodes, ties and a 200,000-input
sweep, but this is test evidence, not a formal Rust/Lean correspondence. The
bounds are conservative and do not establish the source comment's peak-ULP
claim. Positive arguments and the x87 implementation are out of scope.
