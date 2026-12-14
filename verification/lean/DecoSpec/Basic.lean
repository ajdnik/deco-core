import DecoSpec.Kinetics

/-! Small facts shared by the error-accounting files: triangle inequalities
with several terms, the sign of the Haldane exponent, and its rewriting as a
base-two exponent. -/
namespace DecoSpec

theorem abs_add_four_le (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

theorem abs_add_five_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add_le (a + b + c + d) e, abs_add_four_le a b c d]

/-- The Haldane exponent `-t/h` is nonpositive for nonnegative time and half-time. -/
theorem haldane_argument_nonpos (t halfTime : ℝ) (ht : 0 ≤ t) (hh : 0 ≤ halfTime) :
    -t / halfTime ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hh

/-- The natural-base Haldane exponent is the base-two exponent `-t/h` times `log 2`. -/
theorem decayRate_exponent (t halfTime : ℝ) :
    -(decayRate halfTime) * t = (-t / halfTime) * Real.log 2 := by
  unfold decayRate
  ring

/-- `2^-n` as a real exponential. -/
theorem exp_neg_nat_mul_log_two (n : ℕ) :
    Real.exp (-(n : ℝ) * Real.log 2) = 1 / 2 ^ n := by
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]

end DecoSpec
