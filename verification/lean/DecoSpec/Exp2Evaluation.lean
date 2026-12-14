import DecoSpec.Exp2Polynomial
import Mathlib.Tactic.IntervalCases

/-! Rounding contracts for exp2's Horner evaluation, including subnormals. -/
namespace DecoSpec

/-- Rounding error of a value of magnitude at most `1/2^n`. -/
theorem rnd_error_inv_pow (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd 31) (x : ℝ) (n : ℕ)
    (hn : n ≤ 1000) (hx : |x| ≤ 1 / 2 ^ n) : |rnd x - x| ≤ 1 / 2 ^ (n + 54) := by
  have hx' : |x| ≤ (2 : ℝ) ^ (-(n : ℤ)) := by rwa [zpow_neg, zpow_natCast, ← one_div]
  have h := binary64_pow2_error x (rnd x) (-(n : ℤ)) (by omega) (by omega) hx'
    (hr x (hx.trans (by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ n)])))
  rwa [show -(n : ℤ) - 54 = -((n + 54 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← one_div] at h

/-- Rounding error of a value of magnitude at most `2^n`, for `n ≤ 4`. -/
theorem rnd_error_pow (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd 31) (x : ℝ) (n : ℕ)
    (hn : n ≤ 4) (hx : |x| ≤ 2 ^ n) : |rnd x - x| ≤ 1 / 2 ^ (54 - n) := by
  have hx' : |x| ≤ (2 : ℝ) ^ (n : ℤ) := by rwa [zpow_natCast]
  have h31 : (2 : ℝ) ^ n ≤ 31 := by interval_cases n <;> norm_num
  have h := binary64_pow2_error x (rnd x) (n : ℤ) (by omega) (by omega) hx' (hr x (hx.trans h31))
  rwa [show (n : ℤ) - 54 = -((54 - n : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← one_div] at h

/-- One separately rounded multiplication and addition in Horner's rule. -/
noncomputable def binary64HornerStep (rnd : ℝ → ℝ) (a z v : ℝ) : ℝ :=
  rnd (a + rnd (z * v))

/-- A Horner step stays bounded and propagates its input error with factor |z|.
Each operation uses the finite nearest-rounding relation, including subnormals. -/
theorem binary64_horner_step_error (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (a z v exactV delta : ℝ) (ha : |a| ≤ 1) (hz : |z| ≤ 1 / 500)
    (hv : |v| ≤ 2) (he : |v - exactV| ≤ delta) :
    |binary64HornerStep rnd a z v| ≤ 2 ∧
    |binary64HornerStep rnd a z v - (a + z * exactV)| ≤
      |z| * delta + 1 / 2 ^ 52 := by
  have hmul : |z * v| ≤ 1 / 250 := by
    rw [abs_mul]
    calc |z| * |v| ≤ (1 / 500) * 2 :=
           mul_le_mul hz hv (abs_nonneg _) (by norm_num)
         _ = 1 / 250 := by norm_num
  have hm := rnd_error_inv_pow rnd hr (z * v) 7 (by norm_num) (hmul.trans (by norm_num))
  have hmabs : |rnd (z * v)| ≤ 1 / 200 := by
    have hb := abs_add_le (rnd (z * v) - z * v) (z * v)
    rw [sub_add_cancel] at hb
    linarith
  have hsum : |a + rnd (z * v)| ≤ 201 / 200 :=
    (abs_add_le _ _).trans (by linarith)
  have hs := rnd_error_pow rnd hr (a + rnd (z * v)) 1 (by norm_num) (hsum.trans (by norm_num))
  constructor
  · unfold binary64HornerStep
    have hb := abs_add_le (rnd (a + rnd (z * v)) - (a + rnd (z * v)))
      (a + rnd (z * v))
    rw [sub_add_cancel] at hb
    linarith
  · have hprop : |z * (v - exactV)| ≤ |z| * delta := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left he (abs_nonneg z)
    have hid : binary64HornerStep rnd a z v - (a + z * exactV) =
        (rnd (a + rnd (z * v)) - (a + rnd (z * v))) +
        (rnd (z * v) - z * v) + z * (v - exactV) := by
      unfold binary64HornerStep
      ring
    rw [hid]
    have h1 := abs_add_le (rnd (a + rnd (z * v)) - (a + rnd (z * v)))
      (rnd (z * v) - z * v)
    have h2 := abs_add_le
      ((rnd (a + rnd (z * v)) - (a + rnd (z * v))) + (rnd (z * v) - z * v))
      (z * (v - exactV))
    have : (1 : ℝ) / 2 ^ (54 - 1) + 1 / 2 ^ (7 + 54) ≤ 1 / 2 ^ 52 := by norm_num
    linarith

/-- The four Horner steps inside libm's exp2 polynomial. -/
noncomputable def binary64Exp2Horner (rnd : ℝ → ℝ) (z : ℝ) : ℝ :=
  binary64HornerStep rnd exp2P1 z (binary64HornerStep rnd exp2P2 z
    (binary64HornerStep rnd exp2P3 z (binary64HornerStep rnd exp2P4 z exp2P5)))

/-- Rounding error of all four Horner steps with the exact libm coefficients. -/
theorem binary64_exp2_horner_error (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (z : ℝ) (hz : |z| ≤ 1 / 500) :
    |binary64Exp2Horner rnd z| ≤ 2 ∧
    |binary64Exp2Horner rnd z -
      (exp2P1 + z * (exp2P2 + z * (exp2P3 + z * (exp2P4 + z * exp2P5))))|
      ≤ 2 / 2 ^ 52 := by
  have step (a v exactV : ℝ) (ha : |a| ≤ 1) (hv : |v| ≤ 2)
      (he : |v - exactV| ≤ 2 / 2 ^ 52) :
      |binary64HornerStep rnd a z v| ≤ 2 ∧
      |binary64HornerStep rnd a z v - (a + z * exactV)| ≤ 2 / 2 ^ 52 := by
    have h := binary64_horner_step_error rnd hr a z v exactV (2 / 2 ^ 52) ha hz hv he
    refine ⟨h.1, h.2.trans ?_⟩
    have hb := mul_le_mul_of_nonneg_right hz (by norm_num : (0 : ℝ) ≤ 2 / 2 ^ 52)
    linarith
  have hp1 : |exp2P1| ≤ 1 := by norm_num [exp2P1, binary64Decode, abs_le]
  have hp2 : |exp2P2| ≤ 1 := by norm_num [exp2P2, binary64Decode, abs_le]
  have hp3 : |exp2P3| ≤ 1 := by norm_num [exp2P3, binary64Decode, abs_le]
  have hp4 : |exp2P4| ≤ 1 := by norm_num [exp2P4, binary64Decode, abs_le]
  have hp5 : |exp2P5| ≤ 1 := by norm_num [exp2P5, binary64Decode, abs_le]
  have h4 := step exp2P4 exp2P5 exp2P5 hp4 (hp5.trans (by norm_num)) (by norm_num)
  have h3 := step exp2P3 _ _ hp3 h4.1 h4.2
  have h2 := step exp2P2 _ _ hp2 h3.1 h3.2
  exact step exp2P1 _ _ hp1 h2.1 h2.2

/-- The table multiplier and final addition in their Rust evaluation order. -/
noncomputable def binary64Exp2Core (rnd : ℝ → ℝ) (t z : ℝ) : ℝ :=
  rnd (t + rnd (rnd (t * z) * binary64Exp2Horner rnd z))

/-- Rounding budget for the complete table/polynomial evaluation before scaling.
The argument reduction and table lookup are inputs to this contract. -/
theorem binary64_exp2_core_rounding_error (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (t z : ℝ) (ht : |t| ≤ 3) (hz : |z| ≤ 1 / 500) :
    |binary64Exp2Core rnd t z - t * exp2Polynomial z| ≤ 1 / 2 ^ 51 := by
  let h := binary64Exp2Horner rnd z
  let exactH := exp2P1 + z * (exp2P2 + z * (exp2P3 + z * (exp2P4 + z * exp2P5)))
  let q := rnd (t * z)
  let p := rnd (q * h)
  have hh : |h| ≤ 2 ∧ |h - exactH| ≤ 2 / 2 ^ 52 := binary64_exp2_horner_error rnd hr z hz
  have htz : |t * z| ≤ 3 / 500 := by
    rw [abs_mul]
    calc |t| * |z| ≤ 3 * (1 / 500) := mul_le_mul ht hz (abs_nonneg _) (by norm_num)
         _ = 3 / 500 := by norm_num
  have hq : |q - t * z| ≤ 1 / 2 ^ (7 + 54) :=
    rnd_error_inv_pow rnd hr _ 7 (by norm_num) (htz.trans (by norm_num))
  have hqabs : |q| ≤ 1 / 100 := by
    have hb := abs_add_le (q - t * z) (t * z)
    rw [sub_add_cancel] at hb
    linarith
  have hqh : |q * h| ≤ 1 / 50 := by
    rw [abs_mul]
    calc |q| * |h| ≤ (1 / 100) * 2 :=
           mul_le_mul hqabs hh.1 (abs_nonneg _) (by norm_num)
         _ = 1 / 50 := by norm_num
  have hp : |p - q * h| ≤ 1 / 2 ^ (5 + 54) :=
    rnd_error_inv_pow rnd hr _ 5 (by norm_num) (hqh.trans (by norm_num))
  have hpabs : |p| ≤ 3 / 100 := by
    have hb := abs_add_le (p - q * h) (q * h)
    rw [sub_add_cancel] at hb
    linarith
  have htp : |t + p| ≤ 303 / 100 := (abs_add_le _ _).trans (by linarith)
  have ho : |rnd (t + p) - (t + p)| ≤ 1 / 2 ^ (54 - 2) :=
    rnd_error_pow rnd hr _ 2 (by norm_num) (htp.trans (by norm_num))
  have hqe : |(q - t * z) * h| ≤ (1 / 2 ^ (7 + 54)) * 2 := by
    rw [abs_mul]
    exact mul_le_mul hq hh.1 (abs_nonneg _) (by norm_num)
  have hhe : |(t * z) * (h - exactH)| ≤ (3 / 500) * (2 / 2 ^ 52) := by
    rw [abs_mul]
    exact mul_le_mul htz hh.2 (abs_nonneg _) (by norm_num)
  have hid : binary64Exp2Core rnd t z - t * exp2Polynomial z =
      (rnd (t + p) - (t + p)) + (p - q * h) +
      (q - t * z) * h + (t * z) * (h - exactH) := by
    dsimp [binary64Exp2Core, exp2Polynomial, p, q, h, exactH]
    ring
  rw [hid]
  have h1 := abs_add_le (rnd (t + p) - (t + p)) (p - q * h)
  have h2 := abs_add_le ((rnd (t + p) - (t + p)) + (p - q * h)) ((q - t * z) * h)
  have h3 := abs_add_le ((rnd (t + p) - (t + p)) + (p - q * h) + (q - t * z) * h)
    ((t * z) * (h - exactH))
  have : (1 : ℝ) / 2 ^ (54 - 2) + 1 / 2 ^ (5 + 54) + 1 / 2 ^ (7 + 54) * 2 +
      3 / 500 * (2 / 2 ^ 52) ≤ 1 / 2 ^ 51 := by norm_num
  linarith

end DecoSpec
