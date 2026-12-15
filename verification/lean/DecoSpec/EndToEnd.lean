import DecoSpec.BlendRounding
import DecoSpec.OxygenRounding

/-! From a tissue update to the reported ceiling, under binary64 rounding.

The model updates each compartment's nitrogen and helium tensions with the
rounded Haldane kernel, then computes the ceiling from those tensions: it
rounds their sum, blends the coefficients in f64, and bisects in f64. This
file bounds the whole chain against the real model, run on the real tensions
with the real blend:

* `fpCeiling_safe_of_close`: if the computed tensions are within `δ` of the
  real ones, then at the computed ceiling, and at every deeper pressure up to
  16 bar, the real allowance falls short of the real tension by at most
  `2^-30 + 140 δ`.
* `fpCeiling_after_update`: for one update at constant depth of any length,
  the Haldane rounding bound gives `δ = 1/(4·10^12)`, so the real model is
  short by at most `10^-9` bar at and below the reported ceiling.

Inputs: per-gas pressures up to 7.5 bar, a real total tension of at least a
quarter bar (true of any compartment that has breathed air), the published
coefficients (`a` in `[1/5, 9/5]`, `b` in `[21/50, 49/50]`), and a reference
that covers the computed state to within `2^-31` bar, which
`fpRefreshReference_covers` gives for the reference the model refreshes from
it in f64. Two facts are taken from Kani, as elsewhere in
the specification: the computed tensions are nonnegative (the
`containment_*` harnesses) and the computed decay is at most one
(`exp2_nonpositive_polynomial_range`). The inspired pressures are taken as
given. -/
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

/-- The rounded bisection's endpoints are representable and stay in
`[0, tension]`, whatever the allowance. -/
theorem fpBisect_bounds (rnd : ℝ → ℝ) (allowed : ℝ → ℝ) (tension : ℝ)
    (hr : RoundsNearestOn rnd (2 ^ 60)) (ht : Binary64Value tension) (ht0 : 0 ≤ tension)
    (ht1 : tension ≤ 16) (n : ℕ) :
    let s := fpBisect rnd allowed tension n
    Binary64Value s.1 ∧ Binary64Value s.2 ∧ 0 ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ tension := by
  induction n with
  | zero => exact ⟨binary64Value_zero, ht, le_rfl, ht0, le_rfl⟩
  | succ n ih =>
    obtain ⟨hlo, hhi, h0, hle, h1⟩ := ih
    obtain ⟨hmv, hm0, hm1, -⟩ := fpMidpoint_spec rnd _ _ hr hlo hhi h0 hle (h1.trans ht1)
    simp only [fpBisect]
    split_ifs
    · exact ⟨hmv, hhi, by linarith, hm1, h1⟩
    · exact ⟨hlo, hmv, h0, hm0, hm1.trans h1⟩

/-- The real blend of coefficients from a range stays in that range. -/
private theorem blend_in_range (n he x y lo hi : ℝ) (hn : 0 ≤ n) (hh : 0 ≤ he)
    (hx0 : lo ≤ x) (hx1 : x ≤ hi) (hy0 : lo ≤ y) (hy1 : y ≤ hi) :
    lo ≤ blendedCoefficient n he x y ∧ blendedCoefficient n he x y ≤ hi := by
  have h := blendedCoefficient_bounds n he x y hn hh
  exact ⟨le_trans (le_min hx0 hy0) h.1, le_trans h.2 (max_le hx1 hy1)⟩

/-- If the computed tensions are within `δ` of the real ones, the ceiling the
model computes from them is safe for the real model up to `2^-30 + 140 δ` bar
of supersaturation, at the ceiling and at every deeper pressure up to 16 bar,
for a compartment whose helium and nitrogen coefficients differ by at most
`1/2` in `a` and `1/10` in `b`, as every published pair does. -/
theorem fpCeiling_safe_of_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (low high first surface aN aHe bN bHe nR hR nC hC δ : ℝ)
    (hl0 : 0 ≤ low) (hlh : low ≤ high) (hh1 : high ≤ 1)
    (haN : 1 / 5 ≤ aN ∧ aN ≤ 9 / 5) (haHe : 1 / 5 ≤ aHe ∧ aHe ≤ 9 / 5)
    (hbN : 21 / 50 ≤ bN ∧ bN ≤ 49 / 50) (hbHe : 21 / 50 ≤ bHe ∧ bHe ≤ 49 / 50)
    (hda : |aHe - aN| ≤ 1 / 2) (hdb : |bHe - bN| ≤ 1 / 10)
    (hf : Binary64Value first) (hs : Binary64Value surface)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 16) (hf0 : 0 ≤ first) (hf1 : first ≤ 16)
    (hnR : 0 ≤ nR) (hhR : 0 ≤ hR) (hτ : 1 / 4 ≤ nR + hR)
    (hnC : Binary64Value nC) (hhC : Binary64Value hC)
    (hnC0 : 0 ≤ nC) (hnC1 : nC ≤ 8) (hhC0 : 0 ≤ hC) (hhC1 : hC ≤ 8)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2 ^ 20) (hn : |nC - nR| ≤ δ) (hh : |hC - hR| ≤ δ)
    (href : surface < first → rnd (nC + hC) - 1 / 2 ^ 31 ≤
      allowedTension (fpBlend rnd nC hC aN aHe) (fpBlend rnd nC hC bN bHe) low first) :
    let c := fpCompartmentCeiling rnd low high first surface (fpBlend rnd nC hC aN aHe)
      (fpBlend rnd nC hC bN bHe) (rnd (nC + hC))
    ∀ p, c ≤ p → p ≤ 16 →
      nR + hR - (1 / 2 ^ 30 + 140 * δ) ≤
        slidingAllowed low high first surface (blendedCoefficient nR hR aN aHe)
          (blendedCoefficient nR hR bN bHe) p := by
  intro c p hcp hp16
  have h64 : (64 : ℝ) ≤ 2 ^ 60 := by norm_num
  -- The computed total and its rounding.
  have hsum := rnd_error_64 rnd (2 ^ 60) (nC + hC) hr h64 (by rw [abs_le]; constructor <;> linarith)
  have hTdom : |nC + hC| ≤ 2 ^ 60 := by rw [abs_le]; constructor <;> linarith
  have hTv := (hr _ hTdom).1
  have hT0 : 0 ≤ rnd (nC + hC) :=
    nearest_ge_of_representable _ _ _ binary64Value_zero (by linarith) (hr _ hTdom)
  have hT16 : rnd (nC + hC) ≤ 16 := nearest_le_of_representable _ _ _
    ⟨16, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩ (by linarith) (hr _ hTdom)
  -- Computed coefficients: within `2^-43` of the real blend of the computed
  -- tensions, which lies in the published range.
  have haC := fpBlend_error rnd nC hC aN aHe hr hnC hhC hnC0 (by linarith) hhC0 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hbC := fpBlend_error rnd nC hC bN bHe hr hnC hhC hnC0 (by linarith) hhC0 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have haCr := blend_in_range nC hC aN aHe (1 / 5) (9 / 5) hnC0 hhC0 haN.1 haN.2 haHe.1 haHe.2
  have hbCr := blend_in_range nC hC bN bHe (21 / 50) (49 / 50) hnC0 hhC0 hbN.1 hbN.2 hbHe.1 hbHe.2
  have hbRr := blend_in_range nR hR bN bHe (21 / 50) (49 / 50) hnR hhR hbN.1 hbN.2 hbHe.1 hbHe.2
  set aC := fpBlend rnd nC hC aN aHe
  set bC := fpBlend rnd nC hC bN bHe
  have hε : (1 : ℝ) / 2 ^ 43 ≤ 1 / 100 := by norm_num
  have haC0 : 0 ≤ aC := by linarith [(abs_le.mp haC).1]
  have haC1 : aC ≤ 2 := by linarith [(abs_le.mp haC).2]
  have hbC0 : 2 / 5 ≤ bC := by linarith [(abs_le.mp hbC).1]
  have hbC1 : bC ≤ 1 := by linarith [(abs_le.mp hbC).2]
  -- The rounded ceiling is safe for the computed state.
  have hspec := (fpCompartmentCeiling_spec rnd low high first surface aC bC (rnd (nC + hC)) hr
    hl0 hlh hh1 haC0 haC1 hbC0 hbC1 hf hs hs0 hs1 hf0 hf1 hTv hT0 hT16 href).2.1 p hcp
  -- The real blends of the computed and real tensions are close.
  have hτC : 6 / 25 ≤ nC + hC := by
    have := (abs_le.mp hn).1; have := (abs_le.mp hh).1
    have : δ ≤ 1 / 200 := hδ1.trans (by norm_num)
    linarith
  have hclose_a := blendedCoefficient_close nC hC nR hR aN aHe δ (6 / 25) hnR hhR (by norm_num)
    hτC (by linarith) hn hh
  have hclose_b := blendedCoefficient_close nC hC nR hR bN bHe δ (6 / 25) hnR hhR (by norm_num)
    hτC (by linarith) hn hh
  -- Each compartment's helium and nitrogen coefficients differ by at most `1/2`
  -- in `a` and `1/10` in `b`, so a small change in the mix moves the blend little.
  have hea : |aC - blendedCoefficient nR hR aN aHe| ≤ 1 / 2 ^ 43 + 25 / 4 * δ := by
    have := abs_sub_le aC (blendedCoefficient nC hC aN aHe) (blendedCoefficient nR hR aN aHe)
    have : |aHe - aN| * (3 * δ / (6 / 25)) ≤ 1 / 2 * (25 / 2 * δ) := by
      rw [show 3 * δ / (6 / 25) = 25 / 2 * δ by ring]
      exact mul_le_mul hda le_rfl (by positivity) (by norm_num)
    linarith
  have heb : |bC - blendedCoefficient nR hR bN bHe| ≤ 1 / 2 ^ 43 + 5 / 4 * δ := by
    have := abs_sub_le bC (blendedCoefficient nC hC bN bHe) (blendedCoefficient nR hR bN bHe)
    have : |bHe - bN| * (3 * δ / (6 / 25)) ≤ 1 / 10 * (25 / 2 * δ) := by
      rw [show 3 * δ / (6 / 25) = 25 / 2 * δ by ring]
      exact mul_le_mul hdb le_rfl (by positivity) (by norm_num)
    linarith
  have hp0 : 0 ≤ p := by
    obtain ⟨-, -, h0, hle, -⟩ := fpBisect_bounds rnd (fpAllowed rnd low high first surface aC bC)
      (rnd (nC + hC)) hr hTv hT0 hT16 30
    exact h0.trans (hle.trans hcp)
  have hmove := slidingAllowed_coeff_close low high first surface aC bC
    (blendedCoefficient nR hR aN aHe) (blendedCoefficient nR hR bN bHe) p hl0 (hlh.trans hh1)
    (hl0.trans hlh) hh1 hp0 hp16 hbC0 (by linarith [hbRr.1])
  -- The computed total is within `2^-47 + 2δ` of the real one.
  have hT : |rnd (nC + hC) - (nR + hR)| ≤ 1 / 2 ^ 47 + 2 * δ := by
    have := abs_sub_le (rnd (nC + hC)) (nC + hC) (nR + hR)
    have : |nC + hC - (nR + hR)| ≤ 2 * δ := by
      rw [show nC + hC - (nR + hR) = (nC - nR) + (hC - hR) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    linarith
  have hmv := (abs_le.mp hmove).2
  have hTv' := (abs_le.mp hT).1
  have hc : (1 : ℝ) / 2 ^ 31 + 1 / 2 ^ 47 + 101 * (1 / 2 ^ 43) ≤ 1 / 2 ^ 30 := by norm_num
  linarith

/-- A computed tension is a binary64 value. -/
theorem binary64Interpolation_value (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (initial inspired decay : ℝ) (hi : |initial| ≤ 8) (hp : |inspired| ≤ 8)
    (hd : |decay| ≤ 101 / 100) (hd' : |1 - decay| ≤ 101 / 100) :
    Binary64Value (binary64Interpolation rnd initial inspired decay) := by
  -- Each rounding moves a value by at most one, so everything stays under 64.
  have hb : ∀ x : ℝ, |x| ≤ 64 → |rnd x| ≤ |x| + 1 := fun x hx => by
    have := rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
    have : (1 : ℝ) / 2 ^ 47 ≤ 1 := by norm_num
    linarith [abs_sub_abs_le_abs_sub (rnd x) x]
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  unfold binary64Interpolation
  split_ifs
  · have hs : |inspired - initial| ≤ 16 := (abs_sub _ _).trans (by linarith)
    have h1 := hb _ (hs.trans (by norm_num))
    have h2 := hb _ (hd'.trans (by norm_num))
    have hprod : |rnd (inspired - initial) * rnd (1 - decay)| ≤ 17 * (201 / 100) := by
      rw [abs_mul]; exact mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by norm_num)
    have h3 := hb _ (hprod.trans (by norm_num))
    refine (hr _ (hdom _ ?_)).1
    exact (abs_add_le _ _).trans (by linarith)
  · have hs : |initial - inspired| ≤ 16 := (abs_sub _ _).trans (by linarith)
    have h1 := hb _ (hs.trans (by norm_num))
    have hprod : |rnd (initial - inspired) * decay| ≤ 17 * (101 / 100) := by
      rw [abs_mul]; exact mul_le_mul (by linarith) hd (abs_nonneg _) (by norm_num)
    have h3 := hb _ (hprod.trans (by norm_num))
    refine (hr _ (hdom _ ?_)).1
    exact (abs_add_le _ _).trans (by linarith)

/-- `e^y - e^x ≤ e^y (y - x)`, from `e^(x - y) ≥ 1 + (x - y)`. -/
theorem exp_sub_le_exp_mul (x y : ℝ) :
    Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by
  have h := Real.add_one_le_exp (x - y)
  have hx : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
  rw [hx]
  nlinarith [Real.exp_pos y]

/-- `y e^-y ≤ 1` for every real `y`. -/
theorem mul_exp_neg_le_one (y : ℝ) : y * Real.exp (-y) ≤ 1 := by
  have h := Real.add_one_le_exp y
  have hp := Real.exp_pos y
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hp]
  linarith

-- 2^-1074 is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- The rounded exponent `-t/h` moves `2^(-t/h)` by at most `4 · 2^-53 + 2^-1074`,
however long the segment: a long one has a large rounding error in its
exponent, but `2^(-t/h)` is then correspondingly small. -/
theorem division_decay_sharp (q a : ℝ) (hq : q ≤ 0)
    (hdiv : |a - q| ≤ |q| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2) :
    |Real.exp (a * Real.log 2) - Real.exp (q * Real.log 2)| ≤
      4 / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 ≤ 7 / 10 := by linarith [log_two_certified_bounds.2]
  have hε0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hε1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  set ε := (2 : ℝ) ^ (-1074 : ℤ)
  set u := |a - q|
  rw [abs_of_nonpos hq] at hdiv
  -- Both exponents are at most `m = q (1 - 2^-53) + ε/2`.
  set m := q * (1 - 1 / 2 ^ 53) + ε / 2
  have hqm : q ≤ m := by simp only [m]; nlinarith
  have ham : a ≤ m := by
    have : a - q ≤ u := le_abs_self _
    simp only [m]; linarith
  -- The mean value step: the difference is at most `e^(mL) · L · u`.
  have hmv : |Real.exp (a * Real.log 2) - Real.exp (q * Real.log 2)| ≤
      Real.exp (m * Real.log 2) * (Real.log 2 * u) := by
    have hEm : ∀ s, s ≤ m → Real.exp (s * Real.log 2) ≤ Real.exp (m * Real.log 2) := fun s hs =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs hL0.le)
    rcases le_total a q with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right h hL0.le)))]
      have := exp_sub_le_exp_mul (a * Real.log 2) (q * Real.log 2)
      have hu : (q * Real.log 2 - a * Real.log 2) = Real.log 2 * u := by
        simp only [u]; rw [abs_of_nonpos (by linarith)]; ring
      rw [hu] at this
      exact this.trans (mul_le_mul_of_nonneg_right (hEm q hqm) (by positivity))
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right h hL0.le)))]
      have := exp_sub_le_exp_mul (q * Real.log 2) (a * Real.log 2)
      have hu : (a * Real.log 2 - q * Real.log 2) = Real.log 2 * u := by
        simp only [u]; rw [abs_of_nonneg (by linarith)]; ring
      rw [hu] at this
      exact this.trans (mul_le_mul_of_nonneg_right (hEm a ham) (by positivity))
  -- `e^(mL) ≤ 2 e^(-y)` with `y = -q (1 - 2^-53) L ≥ 0`.
  set y := -(q * (1 - 1 / 2 ^ 53)) * Real.log 2
  have hy0 : 0 ≤ y := by
    simp only [y]
    exact mul_nonneg (by nlinarith) hL0.le
  have hexp : Real.exp (m * Real.log 2) ≤ 2 * Real.exp (-y) := by
    have : m * Real.log 2 = -y + ε / 2 * Real.log 2 := by simp only [m, y]; ring
    rw [this, Real.exp_add]
    have h2 : Real.exp (ε / 2 * Real.log 2) ≤ 2 := by
      calc Real.exp (ε / 2 * Real.log 2) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = 2 := Real.exp_log (by norm_num)
    nlinarith [Real.exp_pos (-y)]
  -- `|q| L = y / (1 - 2^-53)`, and `y e^-y ≤ 1`.
  have hyq : -q * Real.log 2 * (1 - 1 / 2 ^ 53) = y := by simp only [y]; ring
  have hye := mul_exp_neg_le_one y
  have hc : (1 : ℝ) / 2 ≤ 1 - 1 / 2 ^ 53 := by norm_num
  have hqL : -q * Real.log 2 ≤ 2 * y := by
    have : -q * Real.log 2 * (1 / 2) ≤ -q * Real.log 2 * (1 - 1 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) hL0.le)
    linarith
  have hu : Real.log 2 * u ≤ -q * Real.log 2 / 2 ^ 53 + Real.log 2 * (ε / 2) := by
    have := mul_le_mul_of_nonneg_left hdiv hL0.le
    calc Real.log 2 * u ≤ Real.log 2 * (-q / 2 ^ 53 + ε / 2) := this
      _ = _ := by ring
  have hey := Real.exp_pos (-y)
  have hey1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc |Real.exp (a * Real.log 2) - Real.exp (q * Real.log 2)|
      ≤ Real.exp (m * Real.log 2) * (Real.log 2 * u) := hmv
    _ ≤ 2 * Real.exp (-y) * (-q * Real.log 2 / 2 ^ 53 + Real.log 2 * (ε / 2)) :=
        mul_le_mul hexp hu (by positivity) (by positivity)
    _ ≤ 2 * Real.exp (-y) * (2 * y / 2 ^ 53 + 7 / 10 * (ε / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := div_le_div_of_nonneg_right hqL (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
        have := mul_le_mul_of_nonneg_right hL1 (by positivity : (0 : ℝ) ≤ ε / 2)
        linarith
    _ = 4 * (y * Real.exp (-y)) / 2 ^ 53 + Real.exp (-y) * (7 / 10 * ε) := by ring
    _ ≤ 4 * 1 / 2 ^ 53 + 1 * (7 / 10 * ε) := by
        gcongr
    _ ≤ 4 / 2 ^ 53 + ε := by linarith

/-- libm's exp2 never returns a negative value for a finite, nonpositive argument. -/
theorem exp2Output_nonneg (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd 31) (x d : ℝ)
    (hxv : Binary64Value x) (hx : x ≤ 0) (hexp : Exp2Output rnd x d) : 0 ≤ d := by
  rcases hexp with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨hx0, s, uf, z0, z, k, hs, huf, hz0, hsk, hz, hres⟩
  · norm_num
  · norm_num
  · exact binary64_exp2_central_nonneg rnd hr x s uf z0 z d k hxv hx0 hx hs huf hz0 hsk hz hres

-- 2^-1074 is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- One rounded Haldane update at constant depth, of any finite length, is
within `1/(4·10^12)` bar of the real one. -/
theorem binary64_haldane_update_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (initial inspired t halfTime argument decay : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 15 / 2) (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 15 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ halfTime)
    (hdiv : Binary64Nearest (-t / halfTime) argument) (hexp : Exp2Output rnd argument decay)
    (hd1 : decay ≤ 1) :
    |binary64Interpolation rnd initial inspired decay -
      haldane initial inspired (decayRate halfTime) t| ≤ 1 / (4 * 10 ^ 12) := by
  have hr31 : RoundsNearestOn rnd 31 := fun x hx => hr x (hx.trans (by norm_num))
  have hq0 := haldane_argument_nonpos t halfTime ht0 (by linarith)
  have hx : argument ≤ 0 := binary64_nearest_nonpositive _ _ hq0 hdiv
  have hacc := exp2Output_accuracy rnd hr31 argument decay hdiv.1 hx hexp
  have hdivb := binary64_haldane_division_error t halfTime argument ht0 ht1 hh hdiv
  have hsharp := division_decay_sharp (-t / halfTime) argument hq0 hdivb
  have hdecay : |decay - Real.exp (-(decayRate halfTime) * t)| ≤
      (1 / 2 ^ 47 + (2 : ℝ) ^ (-1074 : ℤ)) + (4 / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ)) := by
    rw [decayRate_exponent]
    have := abs_sub_le decay (Real.exp (argument * Real.log 2))
      (Real.exp ((-t / halfTime) * Real.log 2))
    linarith
  have hd0 := exp2Output_nonneg rnd hr31 argument decay hdiv.1 hx hexp
  have h := binary64_haldane_rounding_bound rnd hr31 initial inspired (decayRate halfTime) t decay _
    hi0 (by linarith) hp0 (by linarith) hd0 hd1 hdecay
  have hε : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 60 := by
    calc (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 60 := by norm_num
  have : 16 * ((1 / 2 ^ 47 + 1 / 2 ^ 60) + (4 / 2 ^ 53 + 1 / 2 ^ 60)) + 1 / 10 ^ 13 ≤
      (1 : ℝ) / (4 * 10 ^ 12) := by norm_num
  linarith

/-- One update at constant depth, then the ceiling, all under binary64 rounding:
at the ceiling the model reports, and at every deeper pressure up to 16 bar,
the real model on the real tensions is short of its allowance by at most
`3 · 10^-9` bar. -/
theorem fpCeiling_after_update (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (low high first surface aN aHe bN bHe : ℝ)
    (nI nA hI hA t hN hHe argN argHe dN dHe : ℝ)
    (hl0 : 0 ≤ low) (hlh : low ≤ high) (hh1 : high ≤ 1)
    (haN : 1 / 5 ≤ aN ∧ aN ≤ 9 / 5) (haHe : 1 / 5 ≤ aHe ∧ aHe ≤ 9 / 5)
    (hbN : 21 / 50 ≤ bN ∧ bN ≤ 49 / 50) (hbHe : 21 / 50 ≤ bHe ∧ bHe ≤ 49 / 50)
    (hda : |aHe - aN| ≤ 1 / 2) (hdb : |bHe - bN| ≤ 1 / 10)
    (hf : Binary64Value first) (hs : Binary64Value surface)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 16) (hf0 : 0 ≤ first) (hf1 : first ≤ 16)
    (hnI : 0 ≤ nI ∧ nI ≤ 15 / 2) (hnA : 0 ≤ nA ∧ nA ≤ 15 / 2)
    (hhI : 0 ≤ hI ∧ hI ≤ 15 / 2) (hhA : 0 ≤ hA ∧ hA ≤ 15 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hhN : 1 ≤ hN) (hhHe : 1 ≤ hHe)
    (hdivN : Binary64Nearest (-t / hN) argN) (hexpN : Exp2Output rnd argN dN) (hdN : dN ≤ 1)
    (hdivHe : Binary64Nearest (-t / hHe) argHe) (hexpHe : Exp2Output rnd argHe dHe) (hdHe : dHe ≤ 1)
    (hnC0 : 0 ≤ binary64Interpolation rnd nI nA dN)
    (hhC0 : 0 ≤ binary64Interpolation rnd hI hA dHe)
    (hτ : 1 / 4 ≤ haldane nI nA (decayRate hN) t + haldane hI hA (decayRate hHe) t)
    (href : surface < first →
      rnd (binary64Interpolation rnd nI nA dN + binary64Interpolation rnd hI hA dHe) - 1 / 2 ^ 31 ≤
        allowedTension (fpBlend rnd (binary64Interpolation rnd nI nA dN)
          (binary64Interpolation rnd hI hA dHe) aN aHe)
          (fpBlend rnd (binary64Interpolation rnd nI nA dN)
          (binary64Interpolation rnd hI hA dHe) bN bHe) low first) :
    let nC := binary64Interpolation rnd nI nA dN
    let hC := binary64Interpolation rnd hI hA dHe
    let nR := haldane nI nA (decayRate hN) t
    let hR := haldane hI hA (decayRate hHe) t
    let c := fpCompartmentCeiling rnd low high first surface (fpBlend rnd nC hC aN aHe)
      (fpBlend rnd nC hC bN bHe) (rnd (nC + hC))
    ∀ p, c ≤ p → p ≤ 16 →
      nR + hR - 1 / 10 ^ 9 ≤
        slidingAllowed low high first surface (blendedCoefficient nR hR aN aHe)
          (blendedCoefficient nR hR bN bHe) p := by
  intro nC hC nR hR c p hcp hp16
  have hr31 : RoundsNearestOn rnd 31 := fun x hx => hr x (hx.trans (by norm_num))
  have hcloseN := binary64_haldane_update_close rnd hr nI nA t hN argN dN hnI.1 hnI.2 hnA.1 hnA.2
    ht0 ht1 hhN hdivN hexpN hdN
  have hcloseH := binary64_haldane_update_close rnd hr hI hA t hHe argHe dHe hhI.1 hhI.2 hhA.1 hhA.2
    ht0 ht1 hhHe hdivHe hexpHe hdHe
  -- Real tensions stay between their endpoints.
  have hnR := haldane_containment nI nA (decayRate hN) t (decayRate_positive hN (by linarith)).le ht0
  have hhR := haldane_containment hI hA (decayRate hHe) t (decayRate_positive hHe (by linarith)).le ht0
  have hnR0 : 0 ≤ nR := le_trans (le_min hnI.1 hnA.1) hnR.1
  have hhR0 : 0 ≤ hR := le_trans (le_min hhI.1 hhA.1) hhR.1
  have hnR1 : nR ≤ 15 / 2 := le_trans hnR.2 (max_le hnI.2 hnA.2)
  have hhR1 : hR ≤ 15 / 2 := le_trans hhR.2 (max_le hhI.2 hhA.2)
  -- A computed decay is within `2^-47 + 2^-1074` of a real one in `(0, 1]`.
  have hdec : ∀ (h arg d : ℝ), 1 ≤ h → Binary64Nearest (-t / h) arg → Exp2Output rnd arg d →
      |d| ≤ 101 / 100 ∧ |1 - d| ≤ 101 / 100 := by
    intro h arg d hh1 hdv hex
    have hx := binary64_nearest_nonpositive _ _ (haldane_argument_nonpos t h ht0 (by linarith)) hdv
    have hacc := abs_le.mp (exp2Output_accuracy rnd hr31 arg d hdv.1 hx hex)
    have hE0 := Real.exp_pos (arg * Real.log 2)
    have hE1 : Real.exp (arg * Real.log 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx (Real.log_nonneg (by norm_num)))
    have hq : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 200 := by
      calc (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-8 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ 1 / 200 := by norm_num
    have : (1 : ℝ) / 2 ^ 47 ≤ 1 / 200 := by norm_num
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have habs : ∀ x : ℝ, 0 ≤ x → x ≤ 15 / 2 → |x| ≤ 8 := fun x h0 h1 => by
    rw [abs_of_nonneg h0]; linarith
  have hnCv := binary64Interpolation_value rnd hr nI nA dN (habs _ hnI.1 hnI.2) (habs _ hnA.1 hnA.2)
    (hdec hN argN dN hhN hdivN hexpN).1 (hdec hN argN dN hhN hdivN hexpN).2
  have hhCv := binary64Interpolation_value rnd hr hI hA dHe (habs _ hhI.1 hhI.2) (habs _ hhA.1 hhA.2)
    (hdec hHe argHe dHe hhHe hdivHe hexpHe).1 (hdec hHe argHe dHe hhHe hdivHe hexpHe).2
  have hgen := fpCeiling_safe_of_close rnd hr low high first surface aN aHe bN bHe nR hR nC hC
    (1 / (4 * 10 ^ 12)) hl0 hlh hh1 haN haHe hbN hbHe hda hdb hf hs hs0 hs1 hf0 hf1 hnR0 hhR0 hτ hnCv hhCv
    hnC0 (by linarith [(abs_le.mp hcloseN).2]) hhC0 (by linarith [(abs_le.mp hcloseH).2])
    (by norm_num) (by norm_num) hcloseN hcloseH href p hcp hp16
  have : (1 : ℝ) / 2 ^ 30 + 140 * (1 / (4 * 10 ^ 12)) ≤ 1 / 10 ^ 9 := by norm_num
  linarith

end DecoSpec
