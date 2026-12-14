import DecoSpec.CeilingRounding

/-! The tension-weighted coefficient blend under binary64 rounding.

`blend` in `src/tissue.rs` mixes the nitrogen and helium `a` (or `b`)
coefficients of one compartment in proportion to the tensions it holds: the
sum of the two tensions is rounded, the helium weight `he / total` is rounded,
and `math::lerp` interpolates. Pure-gas and empty compartments return a
coefficient directly.

This file shows the computed blend is within `2^-43` of the real
`blendedCoefficient`, and how far the real blend can move when the tensions
it is computed from move. -/
namespace DecoSpec

/-- `blend` in binary64. -/
noncomputable def fpBlend (rnd : ℝ → ℝ) (n he aN aHe : ℝ) : ℝ :=
  if rnd (n + he) ≤ 0 then aN
  else if he = 0 then aN
  else if n = 0 then aHe
  else fpLerp rnd aN aHe (rnd (he / rnd (n + he)))

-- The subnormal grid 2^-1074 is past Lean's default limits on evaluating and
-- unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- Rounding the sum of two nonnegative binary64 values has relative error at
most `2^-52`, including when the sum is subnormal, where it is exact. -/
theorem rnd_sum_relative (rnd : ℝ → ℝ) (n he : ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hn : Binary64Value n) (hh : Binary64Value he) (hn0 : 0 ≤ n) (hh0 : 0 ≤ he)
    (hs : n + he ≤ 32) : |rnd (n + he) - (n + he)| ≤ (n + he) / 2 ^ 52 := by
  have hq : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hdom : |n + he| ≤ 2 ^ 60 := by rw [abs_le]; constructor <;> linarith
  by_cases htiny : n + he ≤ (2 : ℝ) ^ (-1022 : ℤ)
  · -- Both lie on the subnormal grid, and so does their sum, which fits.
    obtain ⟨kn, hkn⟩ := binary64_subnormal_multiple n hn
    obtain ⟨kh, hkh⟩ := binary64_subnormal_multiple he hh
    have hsum : n + he = ((kn + kh : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by
      rw [hkn, hkh]; push_cast; ring
    have hscale : (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ 52 * 2 ^ (-1074 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hk0 : (0 : ℝ) ≤ ((kn + kh : ℤ) : ℝ) :=
      nonneg_of_mul_nonneg_left (by rw [← hsum]; linarith) hq
    have hk1 : ((kn + kh : ℤ) : ℝ) ≤ 2 ^ 52 := by
      rw [hsum, hscale] at htiny
      exact le_of_mul_le_mul_right htiny hq
    have hv : Binary64Value (n + he) := by
      refine ⟨kn + kh, -1074, ?_, le_rfl, by norm_num, hsum⟩
      have : |((kn + kh : ℤ) : ℝ)| < 2 ^ 53 := by
        rw [abs_of_nonneg hk0]; linarith
      exact_mod_cast this
    rw [binary64_nearest_exact _ _ hv (hr _ hdom), sub_self, abs_zero]
    positivity
  · push Not at htiny
    have hmax : |n + he| ≤ binary64Max := by
      unfold binary64Max
      have h1 : (1 : ℝ) ≤ 2 ^ (971 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      rw [abs_of_nonneg (by linarith)]
      nlinarith
    have h := binary64_rounding_error _ _ hmax (hr _ hdom)
    rw [abs_of_nonneg (by linarith : 0 ≤ n + he)] at h
    -- Above the smallest normal the absolute term is below the relative one.
    have hsub : (2 : ℝ) ^ (-1074 : ℤ) / 2 ≤ (n + he) / 2 ^ 53 := by
      have hscale : (2 : ℝ) ^ (-1074 : ℤ) / 2 = 2 ^ (-1022 : ℤ) / 2 ^ 53 := by
        have h1 : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-1022 : ℤ) * (2 : ℝ) ^ (-52 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; norm_num
        have h2 : (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 := by norm_num
        rw [h1, h2]; ring
      rw [hscale]
      exact div_le_div_of_nonneg_right htiny.le (by positivity)
    have : (n + he) / 2 ^ 53 + (n + he) / 2 ^ 53 = (n + he) / 2 ^ 52 := by ring
    linarith

/-- The computed blend is within `2^-43` of the real one. -/
theorem fpBlend_error (rnd : ℝ → ℝ) (n he aN aHe : ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hn : Binary64Value n) (hh : Binary64Value he) (hn0 : 0 ≤ n) (hn1 : n ≤ 16)
    (hh0 : 0 ≤ he) (hh1 : he ≤ 16)
    (haN0 : 0 ≤ aN) (haN1 : aN ≤ 2) (haHe0 : 0 ≤ aHe) (haHe1 : aHe ≤ 2) :
    |fpBlend rnd n he aN aHe - blendedCoefficient n he aN aHe| ≤ 1 / 2 ^ 43 := by
  have hdom : |n + he| ≤ 2 ^ 60 := by rw [abs_le]; constructor <;> linarith
  unfold fpBlend
  by_cases hT : n + he = 0
  · have hn' : n = 0 := by linarith
    have hh' : he = 0 := by linarith
    subst hn' hh'
    rw [blendedCoefficient_zero]
    simp only [add_zero]
    rw [binary64_nearest_exact _ _ binary64Value_zero (hr 0 (by norm_num)), ite_eq_left le_rfl]
    norm_num
  have hTpos : 0 < n + he := lt_of_le_of_ne (by linarith) (Ne.symm hT)
  -- The rounded total is positive: the exact one is at least one subnormal step.
  have htot := rnd_sum_relative rnd n he hr hn hh hn0 hh0 (by linarith)
  have hS : (n + he) / 2 ≤ rnd (n + he) := by
    have := (abs_le.mp htot).1
    have : (n + he) / 2 ^ 52 ≤ (n + he) / 2 := div_le_div_of_nonneg_left hTpos.le
      (by norm_num) (by norm_num)
    linarith
  have hSpos : 0 < rnd (n + he) := lt_of_lt_of_le (by linarith) hS
  rw [ite_eq_right (not_le.mpr hSpos)]
  by_cases hhe : he = 0
  · subst hhe
    rw [ite_eq_left rfl, blendedCoefficient_nitrogen_only n aN aHe (by linarith)]
    norm_num
  rw [ite_eq_right hhe]
  by_cases hnz : n = 0
  · subst hnz
    rw [ite_eq_left rfl, blendedCoefficient_helium_only he aN aHe (by linarith)]
    norm_num
  rw [ite_eq_right hnz, blendedCoefficient_normalized n he aN aHe hTpos]
  set S := rnd (n + he)
  set q := he / S
  -- The helium tension is a representable lower bound on the total, so the
  -- computed weight stays in `[0, 1]`.
  have hheS : he ≤ S := nearest_ge_of_representable _ _ _ hh (by linarith) (hr _ hdom)
  have hq0 : 0 ≤ q := div_nonneg hh0 hSpos.le
  have hq1 : q ≤ 1 := (div_le_one hSpos).mpr hheS
  have hqdom : |q| ≤ 64 := by rw [abs_of_nonneg hq0]; linarith
  have hwr := hr q (hqdom.trans (by norm_num))
  have hw0 : 0 ≤ rnd q := nearest_ge_of_representable _ _ _ binary64Value_zero hq0 hwr
  have hw1 : rnd q ≤ 1 := nearest_le_of_representable _ _ _ binary64Value_one hq1 hwr
  have ew := rnd_error_64 rnd (2 ^ 60) q hr (by norm_num) hqdom
  -- The rounded total moves the weight by at most `2^-51`.
  have hqw : |q - he / (n + he)| ≤ 1 / 2 ^ 51 := by
    rw [div_sub_div _ _ (ne_of_gt hSpos) (ne_of_gt hTpos), abs_div,
      abs_of_pos (mul_pos hSpos hTpos), div_le_iff₀ (mul_pos hSpos hTpos)]
    rw [show he * (n + he) - S * he = he * ((n + he) - S) by ring, abs_mul, abs_of_nonneg hh0,
      abs_sub_comm]
    have hhT : he ≤ n + he := by linarith
    calc he * |S - (n + he)| ≤ he * ((n + he) / 2 ^ 52) := mul_le_mul_of_nonneg_left htot hh0
      _ ≤ 1 / 2 ^ 51 * (S * (n + he)) := by
        rw [show 1 / 2 ^ 51 * (S * (n + he)) = (n + he) * (2 * S) / 2 ^ 52 by ring]
        rw [mul_div_assoc', mul_comm he]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hTpos.le) (by positivity)
  have hlerp := fpLerp_error rnd (2 ^ 60) aN aHe (rnd q) hr (by norm_num) haN0 haN1 haHe0 haHe1
    hw0 hw1
  have hwdiff : |rnd q - he / (n + he)| ≤ 1 / 2 ^ 46 := by
    have := abs_sub_le (rnd q) q (he / (n + he))
    have : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 46 := by norm_num
    linarith
  have hstep : |(aHe - aN) * (rnd q - he / (n + he))| ≤ 2 * (1 / 2 ^ 46) := by
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) hwdiff (abs_nonneg _)
      (by norm_num)
  have hid : fpLerp rnd aN aHe (rnd q) - (aN + (aHe - aN) * (he / (n + he))) =
      (fpLerp rnd aN aHe (rnd q) - (aN + (aHe - aN) * rnd q)) +
        (aHe - aN) * (rnd q - he / (n + he)) := by ring
  rw [hid]
  have := abs_add_le (fpLerp rnd aN aHe (rnd q) - (aN + (aHe - aN) * rnd q))
    ((aHe - aN) * (rnd q - he / (n + he)))
  have : (6 : ℝ) / 2 ^ 47 + 2 * (1 / 2 ^ 46) ≤ 1 / 2 ^ 43 := by norm_num
  linarith

/-- The real blend moves by at most `|aHe - aN| · 3δ / τ` when each tension
moves by at most `δ`, with both totals at least `τ`. -/
theorem blendedCoefficient_close (n he n' he' aN aHe δ τ : ℝ) (hn' : 0 ≤ n') (hh' : 0 ≤ he')
    (hτ : 0 < τ) (hT : τ ≤ n + he) (hT' : τ ≤ n' + he')
    (hδn : |n - n'| ≤ δ) (hδh : |he - he'| ≤ δ) :
    |blendedCoefficient n he aN aHe - blendedCoefficient n' he' aN aHe| ≤
      |aHe - aN| * (3 * δ / τ) := by
  have hTp : 0 < n + he := lt_of_lt_of_le hτ hT
  have hTp' : 0 < n' + he' := lt_of_lt_of_le hτ hT'
  rw [blendedCoefficient_normalized n he aN aHe hTp,
    blendedCoefficient_normalized n' he' aN aHe hTp',
    show aN + (aHe - aN) * (he / (n + he)) - (aN + (aHe - aN) * (he' / (n' + he'))) =
      (aHe - aN) * (he / (n + he) - he' / (n' + he')) by ring, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [div_sub_div _ _ (ne_of_gt hTp) (ne_of_gt hTp'), abs_div, abs_of_pos (mul_pos hTp hTp'),
    div_le_iff₀ (mul_pos hTp hTp')]
  -- `he (n' + he') - (n + he) he' = (he - he')(n' + he') - he' ((n - n') + (he - he'))`.
  rw [show he * (n' + he') - (n + he) * he' =
      (he - he') * (n' + he') - he' * ((n - n') + (he - he')) by ring]
  have h1 : |(he - he') * (n' + he')| ≤ δ * (n' + he') := by
    rw [abs_mul, abs_of_pos hTp']; exact mul_le_mul_of_nonneg_right hδh hTp'.le
  have h2 : |he' * ((n - n') + (he - he'))| ≤ (n' + he') * (2 * δ) := by
    rw [abs_mul, abs_of_nonneg hh']
    exact mul_le_mul (by linarith) ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
      hTp'.le
  have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hδn
  -- `(n' + he') 3δ ≤ 3δ/τ · (n + he)(n' + he')` since `τ ≤ n + he`.
  have h4 : 3 * δ * (n' + he') ≤ 3 * δ / τ * ((n + he) * (n' + he')) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
    have := mul_le_mul_of_nonneg_left hT (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * δ) hTp'.le)
    nlinarith
  linarith

end DecoSpec
