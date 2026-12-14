import DecoSpec.CeilingSearch

/-! Waiting at a stop does not make it harder to leave.

The planner's stop search (`HoldSearch.lean`) finds the first clearing minute
when a longer hold never makes a stop harder to leave. This file proves that
property of the model's ceiling, for the case it holds in:

* every compartment is off-gassing or at equilibrium at the start of the stop
  (its tension is at least the inspired inert pressure), so its tension only
  falls;
* each compartment's `a` and `b` stay fixed: a single inert gas, or a mix whose
  nitrogen/helium proportions in the tissue do not change. With helium and
  nitrogen leaving at different rates the blend shifts, which can move the
  M-value either way, and that case is not covered;
* the gradient-factor reference stays where it is, or is cleared. Falling
  tensions never deepen it, and clearing it only makes the ceiling more lenient
  (`clearedReference_lenient`).

The ceiling the model computes is a bisection, not the exact least safe
pressure, so the statements carry its resolution: waiting never raises a
compartment's computed ceiling by more than `tension / 2^30`. -/
namespace DecoSpec

/-! ### Tensions during a stop -/

/-- An off-gassing compartment's tension only falls. -/
theorem haldane_antitone_offgas (initial inspired k s t : ℝ) (hA : inspired ≤ initial)
    (hk : 0 ≤ k) (hst : s ≤ t) :
    haldane initial inspired k t ≤ haldane initial inspired k s := by
  unfold haldane
  have he : Real.exp (-k * t) ≤ Real.exp (-k * s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hA)]

/-- It stays between the inspired pressure and where it started. -/
theorem haldane_offgas_bounds (initial inspired k t : ℝ) (hA : inspired ≤ initial)
    (hk : 0 ≤ k) (ht : 0 ≤ t) :
    inspired ≤ haldane initial inspired k t ∧ haldane initial inspired k t ≤ initial := by
  have h := haldane_containment initial inspired k t hk ht
  rwa [min_eq_right hA, max_eq_left hA] at h

/-! ### The bisection under a falling tension -/

/-- The bisection's lower end never falls, so it stays at or above zero. -/
theorem ceilingBisect_lo_nonneg (allowed : ℝ → ℝ) (tension : ℝ) (ht : 0 ≤ tension) (n : ℕ) :
    0 ≤ (ceilingBisect allowed tension n).1 := by
  induction n with
  | zero => simp [ceilingBisect]
  | succ n ih =>
    have hw := ceilingBisect_width allowed tension n
    have hpos : 0 ≤ tension / 2 ^ n := div_nonneg ht (by positivity)
    simp only [ceilingBisect]
    split_ifs <;> simp only <;> linarith

theorem ceilingBisect_hi_nonneg (allowed : ℝ → ℝ) (tension : ℝ) (ht : 0 ≤ tension) (n : ℕ) :
    0 ≤ (ceilingBisect allowed tension n).2 := by
  have hw := ceilingBisect_width allowed tension n
  have := ceilingBisect_lo_nonneg allowed tension ht n
  have hpos : 0 ≤ tension / 2 ^ n := div_nonneg ht (by positivity)
  linarith

/-- A lower tension never raises the computed ceiling by more than the
bisection's resolution. -/
theorem ceilingBisect_settles (allowed : ℝ → ℝ) (lower higher : ℝ) (n : ℕ)
    (hle : lower ≤ higher) (hh : 0 ≤ higher)
    (h0 : higher ≤ allowed higher) (h0' : lower ≤ allowed lower)
    (hup : ∀ p q, p ≤ q → lower ≤ allowed p → lower ≤ allowed q) :
    (ceilingBisect allowed lower n).2 ≤ (ceilingBisect allowed higher n).2 + lower / 2 ^ n := by
  have hsafe := ceilingBisect_hi_safe allowed higher h0 n
  have hspec := (ceilingBisect_spec allowed lower n h0' hup).2.2
    _ (ceilingBisect_hi_nonneg allowed higher hh n) (hle.trans hsafe)
  linarith

/-! ### One compartment, and the whole model -/

/-- The planner's closed-form reference is at or below each compartment's GF Low
ceiling. That puts the reference itself within the compartment's allowance,
which is the condition `slidingAllowed_upward_closed` needs. -/
theorem reference_covers (tension a b low first : ℝ) (hb : 0 < b) (hlow0 : 0 ≤ low)
    (hlow1 : low ≤ 1) (h : constantGfCeiling tension a b low ≤ first) :
    tension ≤ allowedTension a b low first :=
  (constantGfCeiling_iff tension a b low first hb hlow0 hlow1).mp h

/-- One compartment's computed ceiling, after a lower tension. -/
theorem compartmentCeiling_settles (low high first surface a b lower higher : ℝ)
    (hlow : 0 ≤ low) (hlh : low ≤ high) (hhigh : high ≤ 1) (ha : 0 ≤ a)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hl : 0 ≤ lower) (hle : lower ≤ higher)
    (href : surface < first → higher ≤ allowedTension a b low first) :
    compartmentCeiling low high first surface a b lower ≤
      compartmentCeiling low high first surface a b higher + lower / 2 ^ 30 :=
  ceilingBisect_settles _ lower higher 30 hle (hl.trans hle)
    (slidingAllowed_at_tension low high first surface a b higher hlow hlh ha hb0 hb1
      (hl.trans hle))
    (slidingAllowed_at_tension low high first surface a b lower hlow hlh ha hb0 hb1 hl)
    (fun p q hpq hp => slidingAllowed_upward_closed low high first surface a b lower p q
      hlow hlh hhigh hb0 hb1 (fun hs => hle.trans (href hs)) hpq hp)

/-- Clearing the gradient reference, which the model does once the diver could
surface, never raises a compartment's computed ceiling by more than the
resolution: GF High alone allows at least as much as the sliding factor. -/
theorem clearedReference_lenient (low high first surface a b tension : ℝ)
    (hlow : 0 ≤ low) (hlh : low ≤ high) (hhigh : high ≤ 1) (ha : 0 ≤ a)
    (hb0 : 0 < b) (hb1 : b ≤ 1) (ht : 0 ≤ tension)
    (href : surface < first → tension ≤ allowedTension a b low first) :
    compartmentCeiling low high surface surface a b tension ≤
      compartmentCeiling low high first surface a b tension + tension / 2 ^ 30 := by
  set c := compartmentCeiling low high first surface a b tension
  have hc0 : 0 ≤ c := ceilingBisect_hi_nonneg _ tension ht 30
  have hsafe := (compartmentCeiling_spec low high first surface a b tension hlow hlh hhigh ha
    hb0 hb1 ht href).1
  -- At `c` the sliding factor is at most GF High, and the raw allowance is at
  -- least the pressure, so GF High allows at least as much.
  have hgf : gradientFactor low high c first surface ≤ high := by
    have := (gradientFactor_bounds low high c first surface).2
    rwa [max_eq_right hlh] at this
  have hallow : c ≤ a + c / b := by
    have : c ≤ c / b := by rw [le_div_iff₀ hb0]; nlinarith
    linarith
  have hhighc : slidingAllowed low high first surface a b c ≤
      slidingAllowed low high surface surface a b c := by
    unfold slidingAllowed
    rw [gradientFactor_no_span low high c surface surface le_rfl]
    exact allowedTension_gf_monotone a b c _ high hgf hallow
  have hspec := (compartmentCeiling_spec low high surface surface a b tension hlow hlh hhigh ha
    hb0 hb1 ht (fun h => absurd h (lt_irrefl _))).2.2 c hc0 (hsafe.trans hhighc)
  linarith

/-- The model's ceiling at time `t` into a stop: the deepest compartment
ceiling, each compartment's tension following Haldane towards the inspired
pressure. -/
noncomputable def stopCeiling {m : ℕ} (hm : 0 < m) (low high first surface : ℝ)
    (a b initial inspired k : Fin m → ℝ) (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun i =>
    compartmentCeiling low high first surface (a i) (b i)
      (haldane (initial i) (inspired i) (k i) t)

/-- Waiting at a stop never raises the model's computed ceiling by more than
the bisection's resolution, `M / 2^30` for tensions at most `M`: under a
nanobar. -/
theorem stopCeiling_settles {m : ℕ} (hm : 0 < m) (low high first surface : ℝ)
    (a b initial inspired k : Fin m → ℝ) (s t M : ℝ)
    (hlow : 0 ≤ low) (hlh : low ≤ high) (hhigh : high ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i ≤ 1)
    (hA0 : ∀ i, 0 ≤ inspired i) (hoff : ∀ i, inspired i ≤ initial i) (hk : ∀ i, 0 ≤ k i)
    (hM : ∀ i, initial i ≤ M) (hs : 0 ≤ s) (hst : s ≤ t)
    (href : surface < first →
      ∀ i, haldane (initial i) (inspired i) (k i) s ≤ allowedTension (a i) (b i) low first) :
    stopCeiling hm low high first surface a b initial inspired k t ≤
      stopCeiling hm low high first surface a b initial inspired k s + M / 2 ^ 30 := by
  unfold stopCeiling
  apply Finset.sup'_le
  intro i _
  have hti := haldane_offgas_bounds (initial i) (inspired i) (k i) t (hoff i) (hk i) (hs.trans hst)
  have hle := haldane_antitone_offgas (initial i) (inspired i) (k i) s t (hoff i) (hk i) hst
  have hone := compartmentCeiling_settles low high first surface (a i) (b i) _ _
    hlow hlh hhigh (ha i) (hb0 i) (hb1 i) ((hA0 i).trans hti.1) hle (fun h => href h i)
  have hsup := Finset.le_sup' (fun j => compartmentCeiling low high first surface (a j) (b j)
    (haldane (initial j) (inspired j) (k j) s)) (Finset.mem_univ i)
  have hres : haldane (initial i) (inspired i) (k i) t / 2 ^ 30 ≤ M / 2 ^ 30 :=
    div_le_div_of_nonneg_right (hti.2.trans (hM i)) (by positivity)
  linarith

/-- Once the stop is clear by more than the resolution, it stays clear: the
clearing test the planner's search runs is monotone in time, except within
`M / 2^30` of the target. -/
theorem stop_stays_clear {m : ℕ} (hm : 0 < m) (low high first surface : ℝ)
    (a b initial inspired k : Fin m → ℝ) (s t M target : ℝ)
    (hlow : 0 ≤ low) (hlh : low ≤ high) (hhigh : high ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 < b i) (hb1 : ∀ i, b i ≤ 1)
    (hA0 : ∀ i, 0 ≤ inspired i) (hoff : ∀ i, inspired i ≤ initial i) (hk : ∀ i, 0 ≤ k i)
    (hM : ∀ i, initial i ≤ M) (hs : 0 ≤ s) (hst : s ≤ t)
    (href : surface < first →
      ∀ i, haldane (initial i) (inspired i) (k i) s ≤ allowedTension (a i) (b i) low first)
    (hclear : stopCeiling hm low high first surface a b initial inspired k s + M / 2 ^ 30 ≤ target) :
    stopCeiling hm low high first surface a b initial inspired k t ≤ target :=
  (stopCeiling_settles hm low high first surface a b initial inspired k s t M hlow hlh hhigh
    ha hb0 hb1 hA0 hoff hk hM hs hst href).trans hclear

end DecoSpec
