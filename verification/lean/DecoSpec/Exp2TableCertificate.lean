import DecoSpec.Exp2Polynomial

/-! A rational Taylor certificate rule for libm's exp2 table entries. -/
namespace DecoSpec

/-- The rational center of the certified log-two enclosure. -/
noncomputable def logTwoCenter : ℝ := 693147180559945309417232 / 10 ^ 24

/-- Twenty terms suffice for the table's small arguments. -/
noncomputable def exp2TableTaylor (c : ℝ) : ℝ :=
  ∑ m ∈ Finset.range 20, (c * logTwoCenter) ^ m / (m.factorial : ℝ)

/-- Shifting the nonpositive exponential bound gives a local Lipschitz bound. -/
theorem exp_lipschitz_below_log_two (x y : ℝ)
    (hx : x ≤ Real.log 2) (hy : y ≤ Real.log 2) :
    |Real.exp x - Real.exp y| ≤ 2 * |x - y| := by
  have h := nonpositive_exp_lipschitz (x - Real.log 2) (y - Real.log 2)
    (sub_nonpos.mpr hx) (sub_nonpos.mpr hy)
  have he (a : ℝ) : Real.exp a = 2 * Real.exp (a - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  calc |Real.exp x - Real.exp y|
      = 2 * |Real.exp (x - Real.log 2) - Real.exp (y - Real.log 2)| := by
        rw [he x, he y, ← mul_sub, abs_mul]
        norm_num
       _ ≤ 2 * |(x - Real.log 2) - (y - Real.log 2)| :=
         mul_le_mul_of_nonneg_left h (by norm_num)
       _ = 2 * |x - y| := by congr 2; ring

/-- Sufficient exact-rational checks for a table entry's absolute accuracy.
The checked premise is a polynomial over rationals, not an exp oracle. -/
theorem exp2_table_from_taylor (c t : ℝ) (hc : |c| ≤ 3 / 5)
    (ht : |t - exp2TableTaylor c| ≤ 9 / 10 ^ 20) :
    |t - Real.exp (c * Real.log 2)| ≤ 1 / 10 ^ 19 := by
  have hl : |logTwoCenter - Real.log 2| ≤ 2 / 10 ^ 24 := by
    apply abs_le.mpr
    dsimp [logTwoCenter]
    constructor <;> linarith [log_two_certified_bounds.1, log_two_certified_bounds.2]
  have hx : |c * logTwoCenter| ≤ 1 / 2 := by
    rw [abs_mul]
    have hlc : |logTwoCenter| ≤ 7 / 10 := by
      rw [abs_of_nonneg (by norm_num [logTwoCenter])]
      norm_num [logTwoCenter]
    calc |c| * |logTwoCenter| ≤ (3 / 5) * (7 / 10) :=
           mul_le_mul hc hlc (abs_nonneg _) (by norm_num)
         _ ≤ 1 / 2 := by norm_num
  have he := Real.exp_bound (x := c * logTwoCenter) (n := 20)
    (hx.trans (by norm_num)) (by norm_num)
  have htail : |Real.exp (c * logTwoCenter) - exp2TableTaylor c| ≤ 1 / 10 ^ 24 := by
    calc |Real.exp (c * logTwoCenter) - exp2TableTaylor c|
          ≤ |c * logTwoCenter| ^ 20 * (21 / (2432902008176640000 * 20)) := by
            simpa [exp2TableTaylor, Nat.factorial] using he
         _ ≤ (1 / 2) ^ 20 * (21 / (2432902008176640000 * 20)) :=
           mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 20) (by norm_num)
         _ ≤ 1 / 10 ^ 24 := by norm_num
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hxlog : c * logTwoCenter ≤ Real.log 2 := by
    have := (abs_le.mp hx).2
    linarith [log_two_certified_bounds.1]
  have hylog : c * Real.log 2 ≤ Real.log 2 := by
    have hc1 : c ≤ 1 := by linarith [(abs_le.mp hc).2]
    simpa using mul_le_mul_of_nonneg_right hc1 hlog0
  have hdist : |c * logTwoCenter - c * Real.log 2| ≤ 2 / 10 ^ 24 := by
    rw [← mul_sub, abs_mul]
    calc |c| * |logTwoCenter - Real.log 2| ≤ (3 / 5) * (2 / 10 ^ 24) :=
           mul_le_mul hc hl (abs_nonneg _) (by norm_num)
         _ ≤ 2 / 10 ^ 24 := by norm_num
  have hp := exp_lipschitz_below_log_two _ _ hxlog hylog
  have ha := abs_sub_le t (exp2TableTaylor c) (Real.exp (c * logTwoCenter))
  have hb := abs_sub_le t (Real.exp (c * logTwoCenter)) (Real.exp (c * Real.log 2))
  rw [abs_sub_comm (exp2TableTaylor c)] at ha
  linarith

end DecoSpec
