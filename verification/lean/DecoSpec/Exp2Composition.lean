import DecoSpec.Exp2Table
import DecoSpec.Exp2Evaluation

/-! Real table/polynomial composition, before floating-point evaluation. -/
namespace DecoSpec

/-- Combining the certified table and polynomial budgets for real evaluation.
Rounding, reduction, scaling and the correspondence to Rust remain separate. -/
theorem exp2_table_polynomial_accuracy (c t z : ℝ)
    (hc : |c| ≤ 3 / 5) (hz : |z| ≤ 1 / 500)
    (ht : |t - Real.exp (c * Real.log 2)| ≤ 1 / 10 ^ 19) :
    |t * exp2Polynomial z - Real.exp ((c + z) * Real.log 2)| ≤ 4 / 10 ^ 18 := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hec : Real.exp (c * Real.log 2) ≤ 2 := by
    have hb : c ≤ 1 := by linarith [(abs_le.mp hc).2]
    calc Real.exp (c * Real.log 2) ≤ Real.exp (Real.log 2) :=
           Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_right hb hl)
         _ = 2 := Real.exp_log (by norm_num)
  have hez : Real.exp (z * Real.log 2) ≤ 2 := by
    have hb : z ≤ 1 := by linarith [(abs_le.mp hz).2]
    calc Real.exp (z * Real.log 2) ≤ Real.exp (Real.log 2) :=
           Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_right hb hl)
         _ = 2 := Real.exp_log (by norm_num)
  have ht3 : |t| ≤ 3 := by
    have ha := abs_add_le (t - Real.exp (c * Real.log 2)) (Real.exp (c * Real.log 2))
    rw [sub_add_cancel, abs_of_pos (Real.exp_pos _)] at ha
    linarith
  have hpoly := exp2_polynomial_accuracy z hz
  have hid : t * exp2Polynomial z - Real.exp ((c + z) * Real.log 2) =
      t * (exp2Polynomial z - Real.exp (z * Real.log 2)) +
      (t - Real.exp (c * Real.log 2)) * Real.exp (z * Real.log 2) := by
    rw [add_mul, Real.exp_add]
    ring
  rw [hid]
  calc |t * (exp2Polynomial z - Real.exp (z * Real.log 2)) +
          (t - Real.exp (c * Real.log 2)) * Real.exp (z * Real.log 2)|
      ≤ |t * (exp2Polynomial z - Real.exp (z * Real.log 2))| +
        |(t - Real.exp (c * Real.log 2)) * Real.exp (z * Real.log 2)| := abs_add_le _ _
     _ = |t| * |exp2Polynomial z - Real.exp (z * Real.log 2)| +
         |t - Real.exp (c * Real.log 2)| * Real.exp (z * Real.log 2) := by
           rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
     _ ≤ 3 * (1 / 10 ^ 18) + (1 / 10 ^ 19) * 2 := by
       exact add_le_add (mul_le_mul ht3 hpoly (abs_nonneg _) (by norm_num))
         (mul_le_mul ht hez (Real.exp_pos _).le (by norm_num))
     _ ≤ 4 / 10 ^ 18 := by norm_num

/-- Uniform real-arithmetic accuracy of the concrete table and polynomial,
for every valid table index and every reduced argument in the stated interval. -/
theorem exp2_table_kernel_real_accuracy (i : ℕ) (hi : i < 256)
    (z : ℝ) (hz : |z| ≤ 1 / 500) :
    |exp2TableValue i * exp2Polynomial z -
      Real.exp ((((i : ℝ) - 128) / 256 + exp2TableOffset i + z) * Real.log 2)|
      ≤ 4 / 10 ^ 18 := by
  exact exp2_table_polynomial_accuracy _ _ _
    (exp2_table_argument_bound i hi) hz (exp2_table_accuracy i hi)

/-- The certified table values fit the bounded arithmetic domain. -/
theorem exp2_table_value_bound (i : ℕ) (hi : i < 256) : |exp2TableValue i| ≤ 3 := by
  let c : ℝ := ((i : ℝ) - 128) / 256 + exp2TableOffset i
  have hc : |c| ≤ 3 / 5 := exp2_table_argument_bound i hi
  have ht : |exp2TableValue i - Real.exp (c * Real.log 2)| ≤ 1 / 10 ^ 19 :=
    exp2_table_accuracy i hi
  have he : Real.exp (c * Real.log 2) ≤ 2 := by
    have hb : c ≤ 1 := (abs_le.mp hc).2.trans (by norm_num)
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hcl : c * Real.log 2 ≤ Real.log 2 := by nlinarith
    calc Real.exp (c * Real.log 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hcl
         _ = 2 := Real.exp_log (by norm_num)
  have ha := abs_add_le (exp2TableValue i - Real.exp (c * Real.log 2))
    (Real.exp (c * Real.log 2))
  rw [sub_add_cancel, abs_of_pos (Real.exp_pos _)] at ha
  linarith

/-- Accuracy of the rounded table/polynomial core, including every multiply/add.
Argument reduction, scaling and the Rust refinement connection remain open. -/
theorem binary64_exp2_table_core_accuracy (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (i : ℕ) (hi : i < 256) (z : ℝ) (hz : |z| ≤ 1 / 500) :
    |binary64Exp2Core rnd (exp2TableValue i) z -
      Real.exp ((((i : ℝ) - 128) / 256 + exp2TableOffset i + z) * Real.log 2)|
      ≤ 1 / 2 ^ 50 := by
  have hrnd := binary64_exp2_core_rounding_error rnd hr (exp2TableValue i) z
    (exp2_table_value_bound i hi) hz
  have happ := exp2_table_kernel_real_accuracy i hi z hz
  have ht := abs_sub_le (binary64Exp2Core rnd (exp2TableValue i) z)
    (exp2TableValue i * exp2Polynomial z)
    (Real.exp ((((i : ℝ) - 128) / 256 + exp2TableOffset i + z) * Real.log 2))
  have : (1 : ℝ) / 2 ^ 51 + 4 / 10 ^ 18 ≤ 1 / 2 ^ 50 := by norm_num
  linarith

end DecoSpec
