import DecoSpec.Binary64

/-! Accuracy obligations for the two exceptional finite, nonpositive exp2
regions. These theorems use exact outputs established separately by Kani;
the table/polynomial region and a formal Rust/Lean bridge remain open. -/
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
  rw [neg_mul, Real.exp_neg]
  have he := Real.exp_nat_mul (Real.log 2) 1075
  norm_num only [Nat.cast_ofNat, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  rw [he]
  norm_num

/-- Returning zero on the underflow tail has an absolute error at most 2^-1075. -/
theorem exp2_underflow_accuracy (x : ℝ) (hx : x ≤ -1075) :
    |0 - Real.exp (x * Real.log 2)| ≤ 1 / 2 ^ 1075 := by
  rw [zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [← exp2_underflow_cutoff]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right hx (Real.log_nonneg (by norm_num))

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
    rw [neg_mul, Real.exp_neg]
    have hp := Real.exp_nat_mul (Real.log 2) 1074
    norm_num only [Nat.cast_ofNat, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hp
    rw [hp]
    norm_num
  rwa [he] at h

/-- Haldane accuracy on the underflow branch, with a uniform decay budget.
The libm output is fixed to zero, as checked by its Kani branch harness. -/
theorem binary64_haldane_underflow_error (rnd : ℝ → ℝ)
    (hr : ∀ x, |x| ≤ 31 → Binary64Nearest x (rnd x))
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
  have harg : -(decayRate halfTime) * t = (-t / halfTime) * Real.log 2 := by
    unfold decayRate
    ring
  rw [harg]
  apply haldane_underflow_decay_error (-t / halfTime) argument
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hx
  have h := binary64_haldane_division_error t halfTime argument ht0 ht1 hh hdiv
  norm_num at h ⊢
  exact h

/-- Haldane accuracy on the near-zero branch, whose libm output is exactly one.
This supplies a numerical libm budget rather than an arbitrary error premise. -/
theorem binary64_haldane_tiny_error (rnd : ℝ → ℝ)
    (hr : ∀ x, |x| ≤ 31 → Binary64Nearest x (rnd x))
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
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hdiv

end DecoSpec
