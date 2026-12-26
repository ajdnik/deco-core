import DecoSpec.CeilingSearch

/-! How far the real ceiling model moves when its inputs do: the allowance with
the coefficients, and the blended coefficients with the tensions and with the
coefficients they blend. -/
namespace DecoSpec

/-- How far the allowance moves when the coefficients do, at pressures up to
16 bar and `b` of at least two fifths. -/
theorem slidingAllowed_coeff_close (low high first surface a b a' b' p : ℝ)
    (hl0 : 0 ≤ low) (hl1 : low ≤ 1) (hh0 : 0 ≤ high) (hh1 : high ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 16) (hb : 2 / 5 ≤ b) (hb' : 2 / 5 ≤ b') :
    |slidingAllowed low high first surface a b p - slidingAllowed low high first surface a' b' p| ≤
      |a - a'| + 100 * |b - b'| := by
  have hgr := gradientFactor_bounds low high p first surface
  set g := gradientFactor low high p first surface
  have hg0 : 0 ≤ g := le_trans (le_min hl0 hh0) hgr.1
  have hg1 : g ≤ 1 := le_trans hgr.2 (max_le hl1 hh1)
  have hbp : 0 < b := by linarith
  have hbp' : 0 < b' := by linarith
  unfold slidingAllowed allowedTension
  rw [show p + g * (a + p / b - p) - (p + g * (a' + p / b' - p)) =
      g * ((a - a') + p * ((b' - b) / (b * b'))) by field_simp; ring, abs_mul,
    abs_of_nonneg hg0]
  have hinv : |p * ((b' - b) / (b * b'))| ≤ 100 * |b - b'| := by
    rw [abs_mul, abs_of_nonneg hp0, abs_div, abs_of_pos (mul_pos hbp hbp'), abs_sub_comm]
    have hbb : 4 / 25 ≤ b * b' := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hbp hbp')]
    nlinarith [abs_nonneg (b - b')]
  calc g * |(a - a') + p * ((b' - b) / (b * b'))|
      ≤ 1 * (|a - a'| + 100 * |b - b'|) :=
        mul_le_mul hg1 ((abs_add_le _ _).trans (add_le_add le_rfl hinv)) (abs_nonneg _)
          zero_le_one
    _ = _ := one_mul _

/-- The real blend of coefficients from a range stays in that range. -/
theorem blend_in_range (n he x y lo hi : ℝ) (hn : 0 ≤ n) (hh : 0 ≤ he)
    (hx0 : lo ≤ x) (hx1 : x ≤ hi) (hy0 : lo ≤ y) (hy1 : y ≤ hi) :
    lo ≤ blendedCoefficient n he x y ∧ blendedCoefficient n he x y ≤ hi := by
  have h := blendedCoefficient_bounds n he x y hn hh
  exact ⟨le_trans (le_min hx0 hy0) h.1, le_trans h.2 (max_le hx1 hy1)⟩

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

/-- A blend moves no further than the coefficients it blends. -/
theorem blendedCoefficient_coeff_close (n he x y x' y' ε : ℝ) (hn : 0 ≤ n) (hh : 0 ≤ he)
    (hx : |x - x'| ≤ ε) (hy : |y - y'| ≤ ε) :
    |blendedCoefficient n he x y - blendedCoefficient n he x' y'| ≤ ε := by
  have h : blendedCoefficient n he x y - blendedCoefficient n he x' y' =
      blendedCoefficient n he (x - x') (y - y') := by
    unfold blendedCoefficient; split_ifs <;> ring
  rw [h, abs_le]
  exact blend_in_range n he _ _ _ _ hn hh (abs_le.mp hx).1 (abs_le.mp hx).2 (abs_le.mp hy).1
    (abs_le.mp hy).2

/-- The blend depends only on the mix, and scales with the coefficients. -/
theorem blendedCoefficient_scale (n he x y c d : ℝ) (hc : 0 < c) :
    blendedCoefficient (n / c) (he / c) (x / d) (y / d) = blendedCoefficient n he x y / d := by
  unfold blendedCoefficient
  have h : 0 < n / c + he / c ↔ 0 < n + he := by rw [← add_div]; exact div_pos_iff_of_pos_right hc
  by_cases ht : 0 < n + he
  · rw [ite_eq_left ht, ite_eq_left (h.mpr ht)]; field_simp
  · rw [ite_eq_right ht, ite_eq_right (fun h' => ht (h.mp h'))]

end DecoSpec
