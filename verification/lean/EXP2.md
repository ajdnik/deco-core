# Partial exp2 accuracy certificates

`DecoSpec/Exp2Limits.lean` adds six audited theorems for two of the three
finite, nonpositive input regions used by the Haldane kernel. These are
approximation-error proofs, beyond the existing range proofs. They do not yet
certify the central table/polynomial region or establish a formal Rust/Lean bridge.

| Actual libm 0.2.16 input region | Implementation evidence | Lean accuracy result |
| --- | --- | --- |
| `-2^-54 < x <= 0` | `exp2_nonpositive_tiny_range` proves the returned value is exactly 1 | `exp2_tiny_accuracy`: absolute error at most `log(2) / 2^54` |
| Finite `x <= -1075` | `exp2_nonpositive_underflow_range` proves the returned value is exactly 0 | `exp2_underflow_accuracy`: absolute error at most `2^-1075` |
| `-1075 < x <= -2^-54` | `exp2_nonpositive_polynomial_range` proves range and covers a subnormal result | Accuracy remains open |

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

## Remaining certificate work

The central region still needs checked table accuracy, polynomial approximation
error, floating-point argument reduction/evaluation, and scaling through the
normal/subnormal boundary. The source comment's peak-error claim is not a checked
certificate. The implementation and Lean theorems are currently separate pieces
of evidence; their connection must become a formal correspondence before claiming
an unconditional Rust error guarantee.
