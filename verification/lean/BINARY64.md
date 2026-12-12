# Binary64 rounding contracts

`DecoSpec/Binary64.lean` proves 11 public theorems connecting finite binary64
nearest-rounding semantics to the Haldane error ledger. It removes the separate
interpolation residual assumptions and supplies a division error budget. It does
**not** certify `libm::exp2`, extract Rust into Lean, or verify a compiler or CPU.

## Format and operation semantics

`Binary64Value x` represents finite values as `m * 2^e`, with integer
`|m| < 2^53` and `-1074 <= e <= 971`. This noncanonical representation includes
zero, normals and subnormals. `binary64Decode` interprets the sign, biased exponent
and fraction fields; `binary64_decode_value` proves membership for every finite
field encoding (`exponent < 2047`, `fraction < 2^52`). Signed zeros have the same
real interpretation. NaNs, infinities and bitwise zero-sign preservation are not
part of this real-valued model.

`Binary64Nearest x rounded` means that `rounded` is finite and no finite
representable value is closer to exact `x`. The proofs permit either tie choice,
so apply to ties-to-even. This is a semantic operation contract, not an axiom
claiming a particular Rust executable satisfies it. Rust identifies `f64` as
binary64 and refers to its [floating-point arithmetic documentation](https://doc.rust-lang.org/std/primitive.f32.html)
for primitive-operation rounding behavior.

The implementation correspondence must preserve separate rounded operations,
round-to-nearest semantics, and gradual underflow. An environment that flushes
subnormal results to zero is outside this contract. The formal source/bitvector
correspondence and compiler/hardware conformance remain trust obligations.

## Checked bounds

- `binary64_nearest_exact`: representable exact results incur zero error.
- `binary64_nearest_nonpositive`: rounding preserves a nonpositive argument.
- `binary64_grid_error`: construct a nearby representable dyadic grid point and
  bound nearest rounding by half its spacing.
- `binary64_small_error`: for every exact `|x| <= 31`, the absolute residual is
  at most `2^-48`, with no normal-number restriction.
- `binary64_subnormal_error`: for `|x| <= 2^-1022`, including zero and the
  normal/subnormal boundary, the residual is at most `2^-1075`.
- `binary64_rounding_error`: for `|x| <= f64::MAX`, the residual is at most
  `2^-53 * |x| + 2^-1075`.
- `binary64_haldane_division_error`: instantiate that mixed bound for `-t/h`
  when `0 <= t <= f64::MAX` and `h >= 1`. The exact quotient stays in range.
- `binary64_interpolation_residuals`: derive all four residual bounds for the
  production interpolation operation order, for endpoint tensions in `[0,16]`
  and computed decay in `[0,1]`.
- `binary64_haldane_rounding_bound` and `binary64_haldane_forward_error`: compose
  those contracts with the existing Haldane error ledger.

The general rounding proof treats the underflow region, ordinary exponent
intervals, and the highest finite exponent interval separately. At ordinary
interval boundaries, a significand carry is represented in the next exponent.
At the highest interval, the finite-range premise prevents overflow. All these
are universal Lean proofs, not sampled tests.

The interpolation proof bounds the exact inputs of every primitive operation
by 31 in magnitude. In both branches it bounds the rounded difference by 17,
the multiplier by 3/4, the exact product by 13, the rounded product by 14, and
the final exact sum by 30. The upper branch separately checks the rounded
complement. These deliberately loose intermediate bounds establish applicability
of the same residual theorem throughout the calculation.

## Composed result and remaining work

For `q = -t/h`, with the domains above, nearest-rounded division and interpolation,
and a computed decay `d` in `[0,1]`, the final theorem proves:

```text
|binary64Interpolation(initial, inspired, d) - real Haldane(initial, inspired, t, h)|
  <= 16 * (libError + log(2) * (2^-53 * |q| + 2^-1075)) + 10^-13
```

Here `libError` still requires a proof of
`|d - exp(argument * log(2))| <= libError`, where `argument` is the rounded quotient.
Explicit values are now certified for the near-zero and underflow regions in
[EXP2.md](EXP2.md); no accuracy bound has been certified for the central
table/polynomial region. The division contribution
is conservative and grows with `|q|`; this is not a uniform small-error guarantee
over all finite durations. A sharper total bound can exploit exponential decay
for very negative arguments during the libm accuracy work.

`Binary64Checks.lean` checks field decoding at both signed zeros, signed least
subnormals, the smallest normal, its spacing from the largest subnormal, one,
and both signed largest finite values. The default build compiles these checks;
the axiom audit includes all public rounding theorems and their dependencies.
The existing exact-rational Python diagnostic remains a separate sampled check.

The next obligations are certified accuracy for the pinned `libm::exp2` and a
formal correspondence between the Rust kernel and these operation semantics.
The total Rust error guarantee remains conditional until those are supplied.
