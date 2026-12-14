import DecoSpec.GradientCeiling

/-! The sliding gradient-factor ceiling and the bisection that finds it.

`compartment_ceiling` in `src/model.rs` looks for the lowest pressure at which
one compartment's tension `T` is within its allowance, with the gradient factor
sliding from GF Low at the reference (first-stop) pressure to GF High at the
surface. It bisects the bracket `[0, T]` thirty times and returns the upper end.

Two facts make that answer meaningful:

* The bisection keeps a safe upper end and an unsafe (or zero) lower end, so
  its answer is always safe and lies within `T / 2^n` of every safe pressure
  below it.
* The safe pressures form an upward-closed set: everything deeper than a safe
  pressure is safe. This is not because the allowance rises with pressure. With
  a shallow reference and a wide gradient-factor spread it can fall
  (`slidingAllowed_not_monotone`). It holds because the allowance is a
  downward-curving quadratic on the sliding stretch, and the reference sits at
  or below the compartment's GF Low ceiling, so the reference pressure itself is
  safe.

Everything here is over the reals; rounding in the bisection is not modelled. -/
namespace DecoSpec

/-! ### Where the gradient factor slides -/

theorem unitClamp_of_nonpos (x : ℝ) (h : x ≤ 0) : unitClamp x = 0 := by
  unfold unitClamp
  rw [min_eq_right (h.trans zero_le_one), max_eq_left h]

theorem unitClamp_of_one_le (x : ℝ) (h : 1 ≤ x) : unitClamp x = 1 := by
  unfold unitClamp
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem unitClamp_of_mem (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : unitClamp x = x := by
  unfold unitClamp
  rw [min_eq_right h1, max_eq_right h0]

/-- At or below the reference, the gradient factor is GF Low. -/
theorem gradientFactor_deep (low high p first surface : ℝ) (hs : surface < first)
    (hp : first ≤ p) : gradientFactor low high p first surface = low := by
  have hspan : 0 < first - surface := sub_pos.mpr hs
  rw [gradientFactor, ite_eq_left hs,
    unitClamp_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hspan.le)]
  ring

/-- At or above the surface, the gradient factor is GF High. -/
theorem gradientFactor_shallow (low high p first surface : ℝ) (hs : surface < first)
    (hp : p ≤ surface) : gradientFactor low high p first surface = high := by
  have hspan : 0 < first - surface := sub_pos.mpr hs
  rw [gradientFactor, ite_eq_left hs, unitClamp_of_one_le _ ((one_le_div hspan).mpr (by linarith))]
  ring

/-- Between the two it is linear in pressure. -/
theorem gradientFactor_slide (low high p first surface : ℝ) (hs : surface < first)
    (hp0 : surface ≤ p) (hp1 : p ≤ first) :
    gradientFactor low high p first surface =
      low + (high - low) * ((first - p) / (first - surface)) := by
  have hspan : 0 < first - surface := sub_pos.mpr hs
  rw [gradientFactor, ite_eq_left hs, unitClamp_of_mem _
    (div_nonneg (by linarith) hspan.le) ((div_le_one hspan).mpr (by linarith))]

/-! ### The allowance under a sliding gradient factor -/

/-- The most a compartment may hold at pressure `p`, with the gradient factor in
force at `p`: `allowed_tension` in `src/model.rs`. -/
noncomputable def slidingAllowed (low high first surface a b p : ℝ) : ℝ :=
  allowedTension a b (gradientFactor low high p first surface) p

/-- On the sliding stretch the allowance curves downward: it lies above the
chord between any two of its points. -/
theorem slidingAllowed_chord (low high first surface a b x y z : ℝ)
    (hs : surface < first) (hlh : low ≤ high) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hx : surface ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ first) :
    (y - x) * slidingAllowed low high first surface a b z +
        (z - y) * slidingAllowed low high first surface a b x ≤
      (z - x) * slidingAllowed low high first surface a b y := by
  have hspan : 0 < first - surface := sub_pos.mpr hs
  simp only [slidingAllowed, allowedTension,
    gradientFactor_slide low high x first surface hs hx (by linarith),
    gradientFactor_slide low high y first surface hs (by linarith) (by linarith),
    gradientFactor_slide low high z first surface hs (by linarith) hz]
  -- The gap is the quadratic's curvature times three nonnegative spacings.
  have hw : 0 ≤ (high - low) / (first - surface) := div_nonneg (by linarith) hspan.le
  have hk : 0 ≤ 1 / b - 1 := by
    rw [sub_nonneg, le_div_iff₀ hb0]
    linarith
  have hgap : 0 ≤ (high - low) / (first - surface) * (1 / b - 1) *
      ((z - y) * (y - x) * (z - x)) :=
    mul_nonneg (mul_nonneg hw hk)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have hid :
      (z - x) * (y + (low + (high - low) * ((first - y) / (first - surface))) * (a + y / b - y)) -
        ((y - x) * (z + (low + (high - low) * ((first - z) / (first - surface))) *
            (a + z / b - z)) +
          (z - y) * (x + (low + (high - low) * ((first - x) / (first - surface))) *
            (a + x / b - x))) =
      (high - low) / (first - surface) * (1 / b - 1) * ((z - y) * (y - x) * (z - x)) := by
    field_simp
    ring
  linarith

/-- With a fixed gradient factor in `[0, 1]`, the allowance rises with pressure. -/
private theorem fixed_gf_monotone (low high first surface a b p q gf : ℝ)
    (hb : 0 < b) (hg0 : 0 ≤ gf) (hg1 : gf ≤ 1) (hpq : p ≤ q)
    (hp : gradientFactor low high p first surface = gf)
    (hq : gradientFactor low high q first surface = gf) :
    slidingAllowed low high first surface a b p ≤ slidingAllowed low high first surface a b q := by
  unfold slidingAllowed
  rw [hp, hq]
  exact allowedTension_pressure_monotone a b gf p q hb hg0 hg1 hpq

/-- Everything deeper than a safe pressure is safe, provided the reference
pressure is itself safe at GF Low. The planner keeps the reference at or below
every compartment's GF Low ceiling, which is exactly that condition
(`constantGfCeiling_iff`). -/
theorem slidingAllowed_upward_closed (low high first surface a b tension p q : ℝ)
    (hlow : 0 ≤ low) (hlh : low ≤ high) (hhigh : high ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (href : surface < first → tension ≤ allowedTension a b low first)
    (hpq : p ≤ q) (hp : tension ≤ slidingAllowed low high first surface a b p) :
    tension ≤ slidingAllowed low high first surface a b q := by
  by_cases hs : surface < first
  · have hfirst : slidingAllowed low high first surface a b first = allowedTension a b low first := by
      rw [slidingAllowed, gradientFactor_deep low high first first surface hs le_rfl]
    have hF := href hs
    by_cases hqF : first ≤ q
    · -- Deeper than the reference: GF Low, and the reference itself is safe.
      calc tension ≤ allowedTension a b low first := hF
        _ ≤ allowedTension a b low q :=
          allowedTension_pressure_monotone a b low first q hb0 hlow (hlh.trans hhigh) hqF
        _ = slidingAllowed low high first surface a b q := by
          rw [slidingAllowed, gradientFactor_deep low high q first surface hs hqF]
    · have hqF' : q < first := lt_of_not_ge hqF
      by_cases hqs : q ≤ surface
      · -- Both at or above the surface: GF High.
        exact hp.trans (fixed_gf_monotone low high first surface a b p q high hb0
          (hlow.trans hlh) hhigh hpq (gradientFactor_shallow low high p first surface hs
            (hpq.trans hqs)) (gradientFactor_shallow low high q first surface hs hqs))
      · have hsq : surface < q := lt_of_not_ge hqs
        -- A safe point on the sliding stretch at or above `q`.
        obtain ⟨x, hsx, hxq, hx⟩ : ∃ x, surface ≤ x ∧ x ≤ q ∧
            tension ≤ slidingAllowed low high first surface a b x := by
          by_cases hps : surface ≤ p
          · exact ⟨p, hps, hpq, hp⟩
          · refine ⟨surface, le_rfl, hsq.le, hp.trans ?_⟩
            exact fixed_gf_monotone low high first surface a b p surface high hb0
              (hlow.trans hlh) hhigh (le_of_not_ge hps)
              (gradientFactor_shallow low high p first surface hs (le_of_not_ge hps))
              (gradientFactor_shallow low high surface first surface hs le_rfl)
        have hchord := slidingAllowed_chord low high first surface a b x q first hs hlh hb0 hb1
          hsx hxq hqF'.le le_rfl
        rw [hfirst] at hchord
        have hpos : 0 < first - x := by linarith
        have h1 : (q - x) * tension ≤ (q - x) * allowedTension a b low first :=
          mul_le_mul_of_nonneg_left hF (by linarith)
        have h2 : (first - q) * tension ≤
            (first - q) * slidingAllowed low high first surface a b x :=
          mul_le_mul_of_nonneg_left hx (by linarith)
        by_contra hlt
        have h3 : (first - x) * slidingAllowed low high first surface a b q <
            (first - x) * tension := mul_lt_mul_of_pos_left (lt_of_not_ge hlt) hpos
        linarith
  · -- No obligation established: GF High throughout.
    have hg : ∀ r, gradientFactor low high r first surface = high := fun r =>
      gradientFactor_no_span low high r first surface (le_of_not_gt hs)
    exact hp.trans (fixed_gf_monotone low high first surface a b p q high hb0
      (hlow.trans hlh) hhigh hpq (hg p) (hg q))

/-- The tension itself is a safe pressure: the bisection's starting upper end. -/
theorem slidingAllowed_at_tension (low high first surface a b tension : ℝ)
    (hlow : 0 ≤ low) (hlh : low ≤ high) (ha : 0 ≤ a)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (ht : 0 ≤ tension) :
    tension ≤ slidingAllowed low high first surface a b tension := by
  have hg := gradientFactor_bounds low high tension first surface
  rw [min_eq_left hlh] at hg
  have hm : 0 ≤ a + tension / b - tension := by
    have : tension ≤ tension / b := by rw [le_div_iff₀ hb0]; nlinarith
    linarith
  unfold slidingAllowed allowedTension
  nlinarith [mul_nonneg (hlow.trans hg.1) hm]

/-- The allowance is not monotone in pressure in general. Reference at 1.1 bar,
surface at 1 bar, gradient factors 0/100, `a = 1`, `b = 1`: the surface allows
2 bar, the reference only 1.1. -/
theorem slidingAllowed_not_monotone :
    slidingAllowed 0 1 (11 / 10) 1 1 1 (11 / 10) < slidingAllowed 0 1 (11 / 10) 1 1 1 1 := by
  rw [slidingAllowed, slidingAllowed,
    gradientFactor_deep 0 1 (11 / 10) (11 / 10) 1 (by norm_num) le_rfl,
    gradientFactor_shallow 0 1 1 (11 / 10) 1 (by norm_num) le_rfl]
  norm_num [allowedTension]

/-! ### The bisection -/

/-- `n` halvings of the bracket `[0, tension]`, keeping the upper end safe, as
`compartment_ceiling` does. The pair is `(lo, hi)`. -/
noncomputable def ceilingBisect (allowed : ℝ → ℝ) (tension : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, tension)
  | n + 1 =>
    let s := ceilingBisect allowed tension n
    if allowed ((s.1 + s.2) / 2) < tension then ((s.1 + s.2) / 2, s.2)
    else (s.1, (s.1 + s.2) / 2)

/-- Each halving halves the bracket. -/
theorem ceilingBisect_width (allowed : ℝ → ℝ) (tension : ℝ) (n : ℕ) :
    (ceilingBisect allowed tension n).2 - (ceilingBisect allowed tension n).1 =
      tension / 2 ^ n := by
  induction n with
  | zero => simp [ceilingBisect]
  | succ n ih =>
    simp only [ceilingBisect]
    rw [pow_succ, ← div_div, ← ih]
    split_ifs <;> ring

/-- The upper end stays safe. -/
theorem ceilingBisect_hi_safe (allowed : ℝ → ℝ) (tension : ℝ)
    (h0 : tension ≤ allowed tension) (n : ℕ) :
    tension ≤ allowed (ceilingBisect allowed tension n).2 := by
  induction n with
  | zero => simpa [ceilingBisect] using h0
  | succ n ih =>
    simp only [ceilingBisect]
    split_ifs with h
    · exact ih
    · exact le_of_not_gt h

/-- The lower end stays unsafe, until it first moves it is zero. -/
theorem ceilingBisect_lo_unsafe (allowed : ℝ → ℝ) (tension : ℝ) (n : ℕ) :
    (ceilingBisect allowed tension n).1 = 0 ∨
      allowed (ceilingBisect allowed tension n).1 < tension := by
  induction n with
  | zero => simp [ceilingBisect]
  | succ n ih =>
    simp only [ceilingBisect]
    split_ifs with h
    · exact Or.inr h
    · exact ih

/-- What the bisection finds, for any allowance whose safe pressures are upward
closed: a safe pressure, with everything deeper safe, and no safe pressure from
zero up more than `tension / 2^n` shallower. -/
theorem ceilingBisect_spec (allowed : ℝ → ℝ) (tension : ℝ) (n : ℕ)
    (h0 : tension ≤ allowed tension)
    (hup : ∀ p q, p ≤ q → tension ≤ allowed p → tension ≤ allowed q) :
    tension ≤ allowed (ceilingBisect allowed tension n).2 ∧
      (∀ p, (ceilingBisect allowed tension n).2 ≤ p → tension ≤ allowed p) ∧
      (∀ p, 0 ≤ p → tension ≤ allowed p →
        (ceilingBisect allowed tension n).2 - tension / 2 ^ n ≤ p) := by
  have hsafe := ceilingBisect_hi_safe allowed tension h0 n
  refine ⟨hsafe, fun p hp => hup _ p hp hsafe, fun p hp0 hp => ?_⟩
  rw [← ceilingBisect_width allowed tension n, sub_sub_cancel]
  rcases ceilingBisect_lo_unsafe allowed tension n with hlo | hlo
  · rw [hlo]; exact hp0
  · by_contra hlt
    exact absurd (hup p _ (lt_of_not_ge hlt).le hp) (not_le.mpr hlo)

/-- `compartment_ceiling`: thirty halvings of `[0, tension]` under the sliding
gradient factor. -/
noncomputable def compartmentCeiling (low high first surface a b tension : ℝ) : ℝ :=
  (ceilingBisect (slidingAllowed low high first surface a b) tension 30).2

/-- The compartment ceiling is safe, everything deeper is safe, and it is at
most `tension / 2^30` deeper than any safe pressure: under a nanobar for any
tension the model can hold. -/
theorem compartmentCeiling_spec (low high first surface a b tension : ℝ)
    (hlow : 0 ≤ low) (hlh : low ≤ high) (hhigh : high ≤ 1) (ha : 0 ≤ a)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (ht : 0 ≤ tension)
    (href : surface < first → tension ≤ allowedTension a b low first) :
    let c := compartmentCeiling low high first surface a b tension
    tension ≤ slidingAllowed low high first surface a b c ∧
      (∀ p, c ≤ p → tension ≤ slidingAllowed low high first surface a b p) ∧
      (∀ p, 0 ≤ p → tension ≤ slidingAllowed low high first surface a b p →
        c - tension / 2 ^ 30 ≤ p) :=
  ceilingBisect_spec _ tension 30
    (slidingAllowed_at_tension low high first surface a b tension hlow hlh ha hb0 hb1 ht)
    (fun p q hpq hp => slidingAllowed_upward_closed low high first surface a b tension p q
      hlow hlh hhigh hb0 hb1 href hpq hp)

end DecoSpec
