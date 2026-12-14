import DecoSpec.Binary64

/-! Real specifications for gradient factors, blended coefficients and a
constant-GF ceiling. These are mathematical contracts, not physiological claims
or error bounds for the floating-point ceiling search. -/
namespace DecoSpec

noncomputable def unitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

noncomputable def gradientFactor (low high pressure first surface : ℝ) : ℝ :=
  if surface < first then
    low + (high - low) * unitClamp ((first - pressure) / (first - surface))
  else high

theorem unitClamp_bounds (x : ℝ) : 0 ≤ unitClamp x ∧ unitClamp x ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem affine_bounds (a b w lower upper : ℝ)
    (ha : lower ≤ a ∧ a ≤ upper) (hb : lower ≤ b ∧ b ≤ upper)
    (hw : 0 ≤ w ∧ w ≤ 1) :
    lower ≤ a + (b - a) * w ∧ a + (b - a) * w ≤ upper := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hw.2),
      mul_nonneg (sub_nonneg.mpr hb.1) hw.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hw.2),
      mul_nonneg (sub_nonneg.mpr hb.2) hw.1]

/-- No ordering of low/high is required; reversed GF pairs are supported. -/
theorem gradientFactor_bounds (low high pressure first surface : ℝ) :
    min low high ≤ gradientFactor low high pressure first surface ∧
      gradientFactor low high pressure first surface ≤ max low high := by
  unfold gradientFactor
  split_ifs
  · exact affine_bounds low high _ _ _
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      (unitClamp_bounds _)
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

theorem gradientFactor_no_span (low high pressure first surface : ℝ)
    (h : first ≤ surface) : gradientFactor low high pressure first surface = high := by
  simp [gradientFactor, not_lt.mpr h]

theorem gradientFactor_surface (low high first surface : ℝ) (h : surface < first) :
    gradientFactor low high surface first surface = high := by
  simp [gradientFactor, h, unitClamp, ne_of_gt (sub_pos.mpr h)]

theorem gradientFactor_first_stop (low high first surface : ℝ) (h : surface < first) :
    gradientFactor low high first first surface = low := by
  simp [gradientFactor, h, unitClamp]

/-- For ordered GF settings, greater ambient pressure cannot increase the
gradient factor. The degenerate-span fallback is constant. -/
theorem gradientFactor_pressure_antitone (low high p q first surface : ℝ)
    (hgf : low ≤ high) (hpq : p ≤ q) :
    gradientFactor low high q first surface ≤ gradientFactor low high p first surface := by
  unfold gradientFactor
  split_ifs with hs
  · have hfrac : (first - q) / (first - surface) ≤ (first - p) / (first - surface) :=
      div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hs).le
    have hc : unitClamp ((first - q) / (first - surface)) ≤
        unitClamp ((first - p) / (first - surface)) :=
      max_le_max_left 0 (min_le_min_left 1 hfrac)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hgf)) low
  · rfl

/-- Coefficients are tension-weighted; the zero-total case uses nitrogen. -/
noncomputable def blendedCoefficient (n he aN aHe : ℝ) : ℝ :=
  if 0 < n + he then (aN * n + aHe * he) / (n + he) else aN

theorem blendedCoefficient_zero (aN aHe : ℝ) :
    blendedCoefficient 0 0 aN aHe = aN := by simp [blendedCoefficient]

/-- Normalizing the gas weight before interpolation avoids tiny/huge products
in the implementation while retaining the same real formula. -/
theorem blendedCoefficient_normalized (n he aN aHe : ℝ) (ht : 0 < n + he) :
    blendedCoefficient n he aN aHe = aN + (aHe - aN) * (he / (n + he)) := by
  unfold blendedCoefficient
  rw [ite_eq_left ht]
  field_simp
  ring

theorem blendedCoefficient_nitrogen_only (n aN aHe : ℝ) (hn : 0 < n) :
    blendedCoefficient n 0 aN aHe = aN := by
  simp [blendedCoefficient, hn, ne_of_gt hn]

theorem blendedCoefficient_helium_only (he aN aHe : ℝ) (hh : 0 < he) :
    blendedCoefficient 0 he aN aHe = aHe := by
  simp [blendedCoefficient, hh, ne_of_gt hh]

theorem blendedCoefficient_bounds (n he aN aHe : ℝ) (hn : 0 ≤ n) (hh : 0 ≤ he) :
    min aN aHe ≤ blendedCoefficient n he aN aHe ∧
      blendedCoefficient n he aN aHe ≤ max aN aHe := by
  unfold blendedCoefficient
  split_ifs with h
  · constructor
    · apply (le_div_iff₀ h).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left aN aHe)) hn,
        mul_nonneg (sub_nonneg.mpr (min_le_right aN aHe)) hh]
    · apply (div_le_iff₀ h).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left aN aHe)) hn,
        mul_nonneg (sub_nonneg.mpr (le_max_right aN aHe)) hh]
  · exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- In particular, blending positive b coefficients cannot introduce a zero
denominator in the exact model. -/
theorem blendedCoefficient_positive (n he aN aHe : ℝ) (hn : 0 ≤ n) (hh : 0 ≤ he)
    (haN : 0 < aN) (haHe : 0 < aHe) : 0 < blendedCoefficient n he aN aHe := by
  exact lt_of_lt_of_le (lt_min haN haHe) (blendedCoefficient_bounds n he aN aHe hn hh).1

noncomputable def allowedTension (a b gf pressure : ℝ) : ℝ :=
  pressure + gf * (a + pressure / b - pressure)

noncomputable def ceilingSlope (b gf : ℝ) : ℝ := 1 - gf + gf / b

noncomputable def constantGfCeiling (tension a b gf : ℝ) : ℝ :=
  (tension - gf * a) / ceilingSlope b gf

theorem ceilingSlope_positive (b gf : ℝ) (hb : 0 < b) (hg0 : 0 ≤ gf) (hg1 : gf ≤ 1) :
    0 < ceilingSlope b gf := by
  unfold ceilingSlope
  rcases eq_or_lt_of_le hg0 with h | h
  · rw [← h]
    norm_num
  · have := div_pos h hb
    linarith

/-- For published coefficients (`b ≤ 1`) the slope is bounded away from zero:
the implementation's near-zero denominator guard is unreachable in exact arithmetic. -/
theorem ceilingSlope_ge_one (b gf : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hg0 : 0 ≤ gf) : 1 ≤ ceilingSlope b gf := by
  have hgb : gf ≤ gf / b := by
    rw [le_div_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left hb1 hg0]
  unfold ceilingSlope
  linarith

/-- This equivalence justifies the constant-GF closed form and its denominator. -/
theorem constantGfCeiling_iff (tension a b gf pressure : ℝ)
    (hb : 0 < b) (hg0 : 0 ≤ gf) (hg1 : gf ≤ 1) :
    constantGfCeiling tension a b gf ≤ pressure ↔ tension ≤ allowedTension a b gf pressure := by
  unfold constantGfCeiling
  rw [div_le_iff₀ (ceilingSlope_positive b gf hb hg0 hg1)]
  unfold allowedTension ceilingSlope
  constructor <;> intro h <;> nlinarith [show pressure * (gf / b) = gf * (pressure / b) by ring]

theorem allowedTension_pressure_monotone (a b gf p q : ℝ)
    (hb : 0 < b) (hg0 : 0 ≤ gf) (hg1 : gf ≤ 1) (hpq : p ≤ q) :
    allowedTension a b gf p ≤ allowedTension a b gf q := by
  have h := mul_nonneg (sub_nonneg.mpr hpq) (ceilingSlope_positive b gf hb hg0 hg1).le
  have heq : allowedTension a b gf q - allowedTension a b gf p =
      (q - p) * ceilingSlope b gf := by unfold allowedTension ceilingSlope; ring
  linarith

/-- Increasing GF increases the permitted tension only when the raw allowance
is nonnegative; that necessary domain condition is explicit. -/
theorem allowedTension_gf_monotone (a b pressure low high : ℝ)
    (hgf : low ≤ high) (hallow : pressure ≤ a + pressure / b) :
    allowedTension a b low pressure ≤ allowedTension a b high pressure := by
  unfold allowedTension
  exact add_le_add_right (mul_le_mul_of_nonneg_right hgf (sub_nonneg.mpr hallow)) _

end DecoSpec
