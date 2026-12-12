import DecoSpec.Binary64
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Real approximation certificates for libm 0.2.16's exp2 polynomial.
These do not yet bound floating-point evaluation, table error, reduction, or scaling. -/
namespace DecoSpec

/-- A rational enclosure obtained from the logarithm series with a proved tail. -/
theorem log_two_certified_bounds :
    693147180559945309417230 / (10 : ℝ) ^ 24 ≤ Real.log 2 ∧
    Real.log 2 ≤ 693147180559945309417234 / (10 : ℝ) ^ 24 := by
  have t : |(2⁻¹ : ℝ)| = 2⁻¹ := by rw [abs_of_pos]; norm_num
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 80
  rw [t] at h
  norm_num1 at h
  rw [one_div (2 : ℝ), Real.log_inv] at h
  norm_num [Finset.sum_range_succ] at h
  have hb := abs_le.mp h
  constructor <;> linarith

/-- Coefficient p1, decoded from libm's literal `0x3fe62e42fefa39ef`. -/
noncomputable def exp2P1 : ℝ := binary64Decode false 1022 1739715140794863

private theorem exp2P1_rational : exp2P1 = 6243314768165359 / 9007199254740992 := by
  norm_num [exp2P1, binary64Decode]

/-- Certified deviation from the corresponding exponential Taylor coefficient. -/
theorem exp2_coefficient_1_error :
    |exp2P1 - Real.log 2 ^ 1 / 1| ≤ 3 / 10 ^ 17 := by
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤
    693147180559945309417230 / (10 : ℝ) ^ 24) log_two_certified_bounds.1 1
  have hhi := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    log_two_certified_bounds.2 1
  rw [exp2P1_rational]
  norm_num at hlo hhi ⊢
  apply abs_le.mpr
  constructor <;> linarith

/-- Coefficient p2, decoded from libm's literal `0x3fcebfbdff82c575`. -/
noncomputable def exp2P2 : ℝ := binary64Decode false 1020 4151472430433653

private theorem exp2P2_rational : exp2P2 = 8655072057804149 / 36028797018963968 := by
  norm_num [exp2P2, binary64Decode]

/-- Certified deviation from the corresponding exponential Taylor coefficient. -/
theorem exp2_coefficient_2_error :
    |exp2P2 - Real.log 2 ^ 2 / 2| ≤ 8 / 10 ^ 16 := by
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤
    693147180559945309417230 / (10 : ℝ) ^ 24) log_two_certified_bounds.1 2
  have hhi := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    log_two_certified_bounds.2 2
  rw [exp2P2_rational]
  norm_num at hlo hhi ⊢
  apply abs_le.mpr
  constructor <;> linarith

/-- Coefficient p3, decoded from libm's literal `0x3fac6b08d704a0a6`. -/
noncomputable def exp2P3 : ℝ := binary64Decode false 1018 3495385431842982

private theorem exp2P3_rational : exp2P3 = 3999492529606739 / 72057594037927936 := by
  norm_num [exp2P3, binary64Decode]

/-- Certified deviation from the corresponding exponential Taylor coefficient. -/
theorem exp2_coefficient_3_error :
    |exp2P3 - Real.log 2 ^ 3 / 6| ≤ 3 / 10 ^ 16 := by
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤
    693147180559945309417230 / (10 : ℝ) ^ 24) log_two_certified_bounds.1 3
  have hhi := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    log_two_certified_bounds.2 3
  rw [exp2P3_rational]
  norm_num at hlo hhi ⊢
  apply abs_le.mpr
  constructor <;> linarith

/-- Coefficient p4, decoded from libm's literal `0x3f83b2ab88f70400`. -/
noncomputable def exp2P4 : ℝ := binary64Decode false 1016 1040874737173504

private theorem exp2P4_rational : exp2P4 = 5414525746625 / 562949953421312 := by
  norm_num [exp2P4, binary64Decode]

/-- Certified deviation from the corresponding exponential Taylor coefficient. -/
theorem exp2_coefficient_4_error :
    |exp2P4 - Real.log 2 ^ 4 / 24| ≤ 8 / 10 ^ 10 := by
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤
    693147180559945309417230 / (10 : ℝ) ^ 24) log_two_certified_bounds.1 4
  have hhi := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    log_two_certified_bounds.2 4
  rw [exp2P4_rational]
  norm_num at hlo hhi ⊢
  apply abs_le.mpr
  constructor <;> linarith

/-- Coefficient p5, decoded from libm's literal `0x3f55d88003875c74`. -/
noncomputable def exp2P5 : ℝ := binary64Decode false 1013 1645419210169460

private theorem exp2P5_rational : exp2P5 = 1537254709384989 / 1152921504606846976 := by
  norm_num [exp2P5, binary64Decode]

/-- Certified deviation from the corresponding exponential Taylor coefficient. -/
theorem exp2_coefficient_5_error :
    |exp2P5 - Real.log 2 ^ 5 / 120| ≤ 2 / 10 ^ 10 := by
  have hlo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤
    693147180559945309417230 / (10 : ℝ) ^ 24) log_two_certified_bounds.1 5
  have hhi := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    log_two_certified_bounds.2 5
  rw [exp2P5_rational]
  norm_num at hlo hhi ⊢
  apply abs_le.mpr
  constructor <;> linarith

/-- The real Horner polynomial with the exact five binary64 coefficients. -/
noncomputable def exp2Polynomial (z : ℝ) : ℝ :=
  1 + z * (exp2P1 + z * (exp2P2 + z * (exp2P3 + z * (exp2P4 + z * exp2P5))))

private noncomputable def exp2Taylor (z : ℝ) : ℝ :=
  1 + Real.log 2 * z + (Real.log 2 ^ 2 / 2) * z ^ 2 +
    (Real.log 2 ^ 3 / 6) * z ^ 3 + (Real.log 2 ^ 4 / 24) * z ^ 4 +
    (Real.log 2 ^ 5 / 120) * z ^ 5

private theorem monomial_error (z c e : ℝ) (n : ℕ)
    (hz : |z| ≤ 1 / 500) (hc : |c| ≤ e) :
    |c * z ^ n| ≤ e * (1 / 500) ^ n := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg z) hz n)
    (pow_nonneg (abs_nonneg z) n) ((abs_nonneg c).trans hc)

private theorem abs_five (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := abs_add a b
  have h2 := abs_add (a + b) c
  have h3 := abs_add (a + b + c) d
  have h4 := abs_add (a + b + c + d) e
  linarith

/-- Accuracy of the real polynomial throughout a slightly wider interval than
libm's stated reduced-argument range. This theorem concerns approximation,
not the rounding incurred by evaluating Horner's rule. -/
theorem exp2_polynomial_accuracy (z : ℝ) (hz : |z| ≤ 1 / 500) :
    |exp2Polynomial z - Real.exp (z * Real.log 2)| ≤ 1 / 10 ^ 18 := by
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl1 : Real.log 2 ≤ 7 / 10 := by linarith [log_two_certified_bounds.2]
  have hx : |z * Real.log 2| ≤ 7 / 5000 := by
    rw [abs_mul, abs_of_nonneg hl0]
    calc |z| * Real.log 2 ≤ (1 / 500) * (7 / 10) :=
           mul_le_mul hz hl1 hl0 (by norm_num)
         _ = 7 / 5000 := by norm_num
  have he := Real.exp_bound (x := z * Real.log 2) (n := 6)
    (hx.trans (by norm_num)) (by norm_num)
  have ht : |Real.exp (z * Real.log 2) - exp2Taylor z| ≤ 1 / 10 ^ 19 := by
    have hs : (∑ m ∈ Finset.range 6, (z * Real.log 2) ^ m / (m.factorial : ℝ)) =
        exp2Taylor z := by
      norm_num [Finset.sum_range_succ, Nat.factorial, exp2Taylor]
      ring
    rw [hs] at he
    calc |Real.exp (z * Real.log 2) - exp2Taylor z|
          ≤ |z * Real.log 2| ^ 6 * (7 / (720 * 6)) := by simpa using he
         _ ≤ (7 / 5000) ^ 6 * (7 / (720 * 6)) := by
           exact mul_le_mul_of_nonneg_right
             (pow_le_pow_left₀ (abs_nonneg _) hx 6) (by norm_num)
         _ ≤ 1 / 10 ^ 19 := by norm_num
  have h1 := monomial_error z (exp2P1 - Real.log 2 ^ 1 / 1) _ 1 hz exp2_coefficient_1_error
  have h2 := monomial_error z (exp2P2 - Real.log 2 ^ 2 / 2) _ 2 hz exp2_coefficient_2_error
  have h3 := monomial_error z (exp2P3 - Real.log 2 ^ 3 / 6) _ 3 hz exp2_coefficient_3_error
  have h4 := monomial_error z (exp2P4 - Real.log 2 ^ 4 / 24) _ 4 hz exp2_coefficient_4_error
  have h5 := monomial_error z (exp2P5 - Real.log 2 ^ 5 / 120) _ 5 hz exp2_coefficient_5_error
  have hp : |exp2Polynomial z - exp2Taylor z| ≤ 1 / 10 ^ 19 := by
    have hid : exp2Polynomial z - exp2Taylor z =
      (exp2P1 - Real.log 2 ^ 1 / 1) * z ^ 1 +
      (exp2P2 - Real.log 2 ^ 2 / 2) * z ^ 2 +
      (exp2P3 - Real.log 2 ^ 3 / 6) * z ^ 3 +
      (exp2P4 - Real.log 2 ^ 4 / 24) * z ^ 4 +
      (exp2P5 - Real.log 2 ^ 5 / 120) * z ^ 5 := by
      unfold exp2Polynomial exp2Taylor
      ring
    rw [hid]
    have ha := abs_five
      ((exp2P1 - Real.log 2 ^ 1 / 1) * z ^ 1)
      ((exp2P2 - Real.log 2 ^ 2 / 2) * z ^ 2)
      ((exp2P3 - Real.log 2 ^ 3 / 6) * z ^ 3)
      ((exp2P4 - Real.log 2 ^ 4 / 24) * z ^ 4)
      ((exp2P5 - Real.log 2 ^ 5 / 120) * z ^ 5)
    norm_num at h1 h2 h3 h4 h5 ha ⊢
    linarith
  calc |exp2Polynomial z - Real.exp (z * Real.log 2)|
        ≤ |exp2Polynomial z - exp2Taylor z| +
          |exp2Taylor z - Real.exp (z * Real.log 2)| := abs_sub_le _ _ _
       _ ≤ 1 / 10 ^ 19 + 1 / 10 ^ 19 := by
         rw [abs_sub_comm (exp2Taylor z)]
         exact add_le_add hp ht
       _ ≤ 1 / 10 ^ 18 := by norm_num

end DecoSpec
