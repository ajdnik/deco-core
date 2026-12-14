import DecoSpec.Binary64

/-! Accuracy obligations for the two exceptional finite, nonpositive exp2
regions. These theorems use exact outputs established separately by Kani.
The table/polynomial region is in `Exp2Reduction.lean`; a formal Rust/Lean
bridge remains open. -/
namespace DecoSpec

/-- Returning one near zero has a certified absolute approximation error. -/
theorem exp2_tiny_accuracy (x : ℝ) (hx0 : -(1 / 2 ^ 54) ≤ x) (hx1 : x ≤ 0) :
    |1 - Real.exp (x * Real.log 2)| ≤ Real.log 2 / 2 ^ 54 := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h := nonpositive_exp_lipschitz (x * Real.log 2) 0
    (mul_nonpos_of_nonpos_of_nonneg hx1 hl) (by norm_num)
  rw [Real.exp_zero, sub_zero, abs_mul, abs_of_nonpos hx1, abs_of_nonneg hl] at h
  rw [abs_sub_comm] at h
  have hb := mul_le_mul_of_nonneg_right hx0 hl
  linarith

/-- The real base-two exponential at the underflow cutoff is half of the
least positive subnormal, interpreted as a real (not a representable f64). -/
theorem exp2_underflow_cutoff : Real.exp ((-1075 : ℝ) * Real.log 2) = 1 / 2 ^ 1075 := by
  simpa using exp_neg_nat_mul_log_two 1075

/-- Returning zero on the underflow tail has an absolute error at most 2^-1075. -/
theorem exp2_underflow_accuracy (x : ℝ) (hx : x ≤ -1075) :
    |0 - Real.exp (x * Real.log 2)| ≤ 1 / 2 ^ 1075 := by
  rw [zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [← exp2_underflow_cutoff]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right hx (Real.log_nonneg (by norm_num))

-- The underflow cutoff 2^-1075 is past the default limit on evaluated powers.
set_option exponentiation.threshold 1100 in
/-- The standard mixed division bound makes the entire underflow tail small,
even for enormous durations. This avoids multiplying a huge absolute division
error by a global Lipschitz constant. -/
theorem haldane_underflow_decay_error (q argument : ℝ)
    (hq : q ≤ 0) (hx : argument ≤ -1075)
    (hdiv : |argument - q| ≤ |q| / 2 ^ 53 + 1 / 2 ^ 1075) :
    |0 - Real.exp (q * Real.log 2)| ≤ 1 / 2 ^ 1074 := by
  have hqcut : q ≤ -1074 := by
    rw [abs_of_nonpos hq] at hdiv
    have := (abs_le.mp hdiv).1
    linarith
  rw [zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
  have h := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hqcut (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
  have he : Real.exp ((-1074 : ℝ) * Real.log 2) = 1 / 2 ^ 1074 := by
    simpa using exp_neg_nat_mul_log_two 1074
  rwa [he] at h

-- The underflow cutoff 2^-1075 is past the default limit on evaluated powers.
set_option exponentiation.threshold 1100 in
/-- Haldane accuracy on the underflow branch, with a uniform decay budget.
The libm output is fixed to zero, as checked by its Kani branch harness. -/
theorem binary64_haldane_underflow_error (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (initial inspired t halfTime argument : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ halfTime)
    (hdiv : Binary64Nearest (-t / halfTime) argument) (hx : argument ≤ -1075) :
    |binary64Interpolation rnd initial inspired 0 -
      haldane initial inspired (decayRate halfTime) t| ≤
      16 * (1 / 2 ^ 1074) + 1 / 10 ^ 13 := by
  apply binary64_haldane_rounding_bound rnd hr initial inspired (decayRate halfTime) t
    0 (1 / 2 ^ 1074) hi0 hi1 hp0 hp1 (by norm_num) (by norm_num)
  rw [decayRate_exponent]
  apply haldane_underflow_decay_error (-t / halfTime) argument
    (haldane_argument_nonpos t halfTime ht0 (by linarith)) hx
  have h := binary64_haldane_division_error t halfTime argument ht0 ht1 hh hdiv
  norm_num at h ⊢
  exact h

/-- Haldane accuracy on the near-zero branch, whose libm output is exactly one.
This supplies a numerical libm budget rather than an arbitrary error premise. -/
theorem binary64_haldane_tiny_error (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (initial inspired t halfTime argument : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ halfTime)
    (hdiv : Binary64Nearest (-t / halfTime) argument)
    (hx : -(1 / 2 ^ 54) ≤ argument) :
    |binary64Interpolation rnd initial inspired 1 -
      haldane initial inspired (decayRate halfTime) t| ≤
      16 * (Real.log 2 / 2 ^ 54 + Real.log 2 *
        (|(-t / halfTime)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2)) + 1 / 10 ^ 13 := by
  apply binary64_haldane_forward_error rnd hr initial inspired t halfTime argument 1
    (Real.log 2 / 2 ^ 54) hi0 hi1 hp0 hp1 ht0 ht1 hh (by norm_num) (by norm_num) hdiv
  apply exp2_tiny_accuracy argument hx
  exact binary64_nearest_nonpositive _ _
    (haldane_argument_nonpos t halfTime ht0 (by linarith)) hdiv

end DecoSpec
