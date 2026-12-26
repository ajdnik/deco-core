import DecoSpec.FixedOxygenClock
import DecoSpec.FixedOxygenDose

/-! Both oxygen clocks over a list of exposures in fixed point:
`accumulate_unchecked` and `expose_unchecked` in `src/oxygen.rs`.

An exposure is an oxygen pressure and a duration in milliseconds. The code's
pressure is a count of `2^-40` bar, the real one a number within `2^-38` bar of
it. Above half a bar both clocks are charged, at or below it the CNS clock
recovers. The real CNS clock jumps between the two at exactly half a bar, so the
two pressures must be on the same side of it. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- A stored exposure and the real one it stands for. -/
structure Exposure where
  /-- The stored oxygen pressure. -/
  stored : ℤ
  /-- The real one, in bar. -/
  real : ℝ
  /-- Milliseconds. -/
  t : ℕ

/-- Half a bar, `CNS_FLOOR`. -/
def oxygenFloorFx : ℤ := 2 ^ 39

/-- An addition that stops at the top of an `i64`. -/
def satAdd (a b : ℤ) : ℤ := min (a + b) (2 ^ 63 - 1)

/-- What an exposure does to the CNS clock. -/
def cnsStepFx (p : ℤ) (t : ℕ) (clock : ℤ) : ℤ :=
  if p ≤ oxygenFloorFx then cnsRecoveryFx clock t
  else if t = 0 then clock
  else satAdd clock (quotientFx t (cnsClockLimitFx p).toNat)

/-- What an exposure does to the OTU count. -/
def otuStepFx (p : ℤ) (t : ℕ) (clock : ℤ) : ℤ :=
  if t = 0 ∨ p ≤ oxygenFloorFx then clock
  else satAdd clock (otuDoseFx (p - oxygenFloorFx).toNat t)

/-- The same on the real clocks. -/
noncomputable def cnsStep (x : ℝ) (t : ℕ) (clock : ℝ) : ℝ :=
  if x ≤ 1 / 2 then cnsRecovery clock (t / 60000) else cnsCharge clock x (t / 60000) (cnsLimit x)

noncomputable def otuStep (x : ℝ) (t : ℕ) (clock : ℝ) : ℝ := otuCharge clock x (t / 60000)

/-- What a real exposure adds to each clock. -/
noncomputable def cnsAdded (x : ℝ) (t : ℕ) : ℝ := if x ≤ 1 / 2 then 0 else t / 60000 / cnsLimit x

noncomputable def otuAdded (x : ℝ) (t : ℕ) : ℝ :=
  if x ≤ 1 / 2 then 0 else t / 60000 * otuRate (x - 1 / 2)

/-- The two pressures of an exposure belong together: within `2^-38` bar, on the
same side of the floor, and no more than 16 bar. -/
def Exposure.OK (s : Exposure) : Prop :=
  |(s.stored : ℝ) / 2 ^ 40 - s.real| ≤ 1 / 2 ^ 38 ∧ (s.stored ≤ oxygenFloorFx ↔ s.real ≤ 1 / 2) ∧
    s.real ≤ 16

/-! ### The CNS clock -/

/-- How much of a charge the limit's millisecond can be: one part in 2.6 million up
to 1.6 bar, where the limit is 45 minutes or more, and one in a thousand past it,
where it falls to a second. -/
noncomputable def limitSlack (x : ℝ) : ℝ := if x ≤ 8 / 5 then 1 / 2600000 else 1 / 1000

/-- The most an exposure adds to the difference between the computed CNS clock and
the real one, for clocks up to `C`. -/
noncomputable def cnsBudget (C : ℝ) (s : Exposure) : ℝ :=
  if s.real ≤ 1 / 2 then 1 / 2 ^ 41 + (C + 1) * (((s.t : ℝ) + 8) / 2 ^ 64)
  else 1 / 2 ^ 40 + cnsAdded s.real s.t * limitSlack s.real

theorem cnsLimit_pos (x : ℝ) (p : ℤ) (h : |(p : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 38) : 0 < cnsLimit x := by
  have h1 := (abs_le.mp (cnsClockLimitFx_error p x h)).2
  have h2 : (1000 : ℝ) ≤ cnsClockLimitFx p := by exact_mod_cast (cnsClockLimitFx_range p).1
  linarith

theorem cnsAdded_nonneg (s : Exposure) (h : s.OK) : 0 ≤ cnsAdded s.real s.t := by
  have := cnsLimit_pos _ _ h.1
  unfold cnsAdded; split_ifs
  · exact le_rfl
  · positivity

theorem limitSlack_bounds (x : ℝ) : 0 < limitSlack x ∧ limitSlack x ≤ 1 / 1000 := by
  unfold limitSlack; split_ifs <;> norm_num

theorem cnsBudget_nonneg (C : ℝ) (hC : 0 ≤ C) (s : Exposure) (h : s.OK) : 0 ≤ cnsBudget C s := by
  have h1 := cnsAdded_nonneg s h
  have h2 := (limitSlack_bounds s.real).1
  unfold cnsBudget; split_ifs <;> positivity

/-- One charge, before it is added: the quotient of the duration and the limit. -/
theorem cnsCharge_error (s : Exposure) (h : s.OK) (hx : ¬s.real ≤ 1 / 2)
    (hfit : cnsAdded s.real s.t + cnsBudget 0 s < 2 ^ 23) :
    |(quotientFx s.t (cnsClockLimitFx s.stored).toNat : ℝ) / 2 ^ 40 - cnsAdded s.real s.t| ≤
      cnsBudget 0 s := by
  obtain ⟨hpx, hside, -⟩ := h
  have hL := cnsLimit_pos _ _ hpx
  have he := abs_le.mp (cnsClockLimitFx_error s.stored s.real hpx)
  obtain ⟨hr0, hr1⟩ := cnsClockLimitFx_range s.stored
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ cnsClockLimitFx s.stored)
  rw [hd] at he hr0 hr1 ⊢
  have hr0 : 1000 ≤ d := by exact_mod_cast hr0
  have hr1 : d ≤ 43200000 := by exact_mod_cast hr1
  rw [Int.cast_natCast] at he
  have hdR : (1000 : ℝ) ≤ d := by exact_mod_cast hr0
  have hd0 : (0 : ℝ) < d := by linarith
  have hadd : cnsAdded s.real s.t = s.t / 60000 / cnsLimit s.real := by
    unfold cnsAdded; rw [ite_eq_right hx]
  have hbud : cnsBudget 0 s = 1 / 2 ^ 40 + cnsAdded s.real s.t * limitSlack s.real := by
    unfold cnsBudget; rw [ite_eq_right hx]
  rw [hbud] at hfit ⊢
  have hadd0 : 0 ≤ cnsAdded s.real s.t := by rw [hadd]; positivity
  -- One over the computed limit is within the slack.
  have hslack : 1 / (d : ℝ) ≤ limitSlack s.real := by
    unfold limitSlack
    split_ifs with h85
    · refine one_div_le_one_div_of_le (by norm_num) ?_
      have h1 := (publishedLimits_error s.stored s.real hpx).1
      have h2 : (2700000 : ℝ) ≤ limitFx cnsNodes s.stored := by
        exact_mod_cast (cnsLimitFx_range s.stored).1
      have h3 : cnsLimit s.real = realLimit cnsNodes s.real := by
        unfold cnsLimit; exact cnsClockLimit_within_table _ _ h85
      rw [h3] at he
      linarith [he.1, (abs_le.mp h1).2]
    · exact one_div_le_one_div_of_le (by norm_num) hdR
  have hreal : |(s.t : ℝ) / d - cnsAdded s.real s.t| ≤ cnsAdded s.real s.t * limitSlack s.real := by
    have h1 : (s.t : ℝ) / d - cnsAdded s.real s.t =
        cnsAdded s.real s.t * ((60000 * cnsLimit s.real - d) * (1 / d)) := by
      rw [hadd]; field_simp
    rw [h1, abs_mul, abs_of_nonneg hadd0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
    refine mul_le_mul_of_nonneg_left ?_ hadd0
    have h2 : |60000 * cnsLimit s.real - d| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [he.1, he.2]
    calc _ ≤ 1 * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact hslack
  have hq := natDiv_real (s.t * 2 ^ 40) d (by omega)
  cast_powers at hq
  have hlt : s.t * 2 ^ 40 / d < 2 ^ 63 := by
    have h1 : ((s.t * 2 ^ 40 / d : ℕ) : ℝ) < ((2 ^ 63 : ℕ) : ℝ) := by
      cast_powers
      refine hq.2.trans_lt ?_
      rw [show (s.t : ℝ) * 2 ^ 40 / d = s.t / d * 2 ^ 40 by ring,
        show (2 : ℝ) ^ 63 = 2 ^ 23 * 2 ^ 40 by norm_num]
      refine mul_lt_mul_of_pos_right ?_ (by positivity)
      have : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
      linarith [(abs_le.mp hreal).2]
    exact Nat.cast_lt.mp h1
  rw [Int.toNat_natCast, quotientFx_eq _ _ (by omega) (by omega) hlt]
  generalize s.t * 2 ^ 40 / d = q at hq ⊢
  have h1 : |((q : ℝ) - s.t * 2 ^ 40 / d) / 2 ^ 40| ≤ 1 / 2 ^ 40 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
  rw [show (q : ℝ) / 2 ^ 40 - cnsAdded s.real s.t = (q - s.t * 2 ^ 40 / d) / 2 ^ 40 +
    (s.t / d - cnsAdded s.real s.t) by field_simp; ring]
  exact (abs_add_le _ _).trans (add_le_add h1 hreal)

/-- A sum that stays in range does not saturate. -/
theorem satAdd_eq (a : ℤ) (b : ℕ) (r : ℝ) (h : (a : ℝ) / 2 ^ 40 + (b : ℝ) / 2 ^ 40 ≤ r)
    (hr : r < 2 ^ 23) : satAdd a b = a + b := by
  unfold satAdd
  refine min_eq_left ?_
  have h1 : (a : ℝ) + b < 2 ^ 63 := by
    rw [← add_div, div_le_iff₀ (by positivity)] at h
    calc (a : ℝ) + b ≤ r * 2 ^ 40 := h
      _ < 2 ^ 23 * 2 ^ 40 := mul_lt_mul_of_pos_right hr (by positivity)
      _ = 2 ^ 63 := by norm_num
  have h2 : a + b < 2 ^ 63 := by exact_mod_cast h1
  omega

/-- Real recovery brings two clocks closer together. -/
theorem cnsRecovery_contract (a b t : ℝ) (ht : 0 ≤ t) :
    |cnsRecovery a t - cnsRecovery b t| ≤ |a - b| := by
  have h1 : cnsRecovery a t - cnsRecovery b t = (a - b) * Real.exp (-decayRate 90 * t) := by
    unfold cnsRecovery haldane; ring
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  have := decayRate_positive 90 (by norm_num)
  nlinarith

/-- One exposure of the CNS clock. -/
theorem cnsStep_close (C e : ℝ) (s : Exposure) (c : ℤ) (R : ℝ) (h : s.OK) (hc : 0 ≤ c)
    (hR : 0 ≤ R) (hcR : |(c : ℝ) / 2 ^ 40 - R| ≤ e) (hRC : R + cnsAdded s.real s.t ≤ C)
    (hC : C ≤ 2 ^ 22) (he : e + cnsBudget C s ≤ 1) :
    |(cnsStepFx s.stored s.t c : ℝ) / 2 ^ 40 - cnsStep s.real s.t R| ≤ e + cnsBudget C s ∧
      0 ≤ cnsStepFx s.stored s.t c ∧ 0 ≤ cnsStep s.real s.t R ∧
      cnsStep s.real s.t R ≤ R + cnsAdded s.real s.t := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans hcR
  have hadd0 := cnsAdded_nonneg s h
  have hb0 := cnsBudget_nonneg C (by linarith) s h
  have ht : (0 : ℝ) ≤ (s.t : ℝ) / 60000 := by positivity
  unfold cnsStepFx cnsStep
  by_cases hx : s.real ≤ 1 / 2
  · rw [ite_eq_left (h.2.1.mpr hx), ite_eq_left hx]
    have h1 := cnsRecoveryFx_error c s.t hc
    have h2 := cnsRecovery_contract ((c : ℝ) / 2 ^ 40) R _ ht
    have h3 := cnsRecovery_bounds R _ hR ht
    refine ⟨?_, (cnsRecoveryFx_range c s.t hc).1, h3.1, by linarith⟩
    have hcC : (c : ℝ) / 2 ^ 40 ≤ C + 1 := by linarith [(abs_le.mp hcR).2]
    have h4 : (c : ℝ) / 2 ^ 40 * (((s.t : ℝ) + 8) / 2 ^ 64) ≤ (C + 1) * (((s.t : ℝ) + 8) / 2 ^ 64) :=
      mul_le_mul_of_nonneg_right hcC (by positivity)
    have hbud : cnsBudget C s = 1 / 2 ^ 41 + (C + 1) * (((s.t : ℝ) + 8) / 2 ^ 64) := by
      unfold cnsBudget; rw [ite_eq_left hx]
    rw [hbud]
    have := abs_sub_le ((cnsRecoveryFx c s.t : ℝ) / 2 ^ 40)
      (cnsRecovery ((c : ℝ) / 2 ^ 40) ((s.t : ℝ) / 60000)) (cnsRecovery R ((s.t : ℝ) / 60000))
    linarith
  · rw [ite_eq_right (fun hp => hx (h.2.1.mp hp)), ite_eq_right hx]
    have hbud : cnsBudget C s = cnsBudget 0 s := by
      unfold cnsBudget; rw [ite_eq_right hx, ite_eq_right hx]
    have hstep : cnsCharge R s.real (s.t / 60000) (cnsLimit s.real) = R + cnsAdded s.real s.t := by
      unfold cnsCharge cnsAdded; rw [ite_eq_right hx, ite_eq_right hx]
    rw [hstep]
    refine ⟨?_, ?_, by linarith, le_rfl⟩ <;> split_ifs with h0
    · have : cnsAdded s.real s.t = 0 := by unfold cnsAdded; rw [h0]; simp
      rw [this, add_zero]; linarith
    · have h1 := cnsCharge_error s h hx (by
        have : (2 : ℝ) ^ 22 + 1 < 2 ^ 23 := by norm_num
        linarith)
      rw [← hbud] at h1
      rw [satAdd_eq c _ (C + 1) (by linarith [(abs_le.mp h1).2, (abs_le.mp hcR).2])
        (by have : (2 : ℝ) ^ 22 + 1 < 2 ^ 23 := by norm_num
            linarith)]
      rw [Int.cast_add, Int.cast_natCast, show ∀ q : ℝ, ((c : ℝ) + q) / 2 ^ 40 -
        (R + cnsAdded s.real s.t) = (c / 2 ^ 40 - R) + (q / 2 ^ 40 - cnsAdded s.real s.t) from
          fun q => by ring]
      exact (abs_add_le _ _).trans (add_le_add hcR h1)
    · exact hc
    · unfold satAdd
      exact le_min (by positivity) (by norm_num)

/-- Run a list of exposures from a starting clock. -/
def runExposures {α : Type} (step : Exposure → α → α) : List Exposure → α → α
  | [], c => c
  | s :: rest, c => runExposures step rest (step s c)

/-- The CNS clock over any list of exposures. `C` bounds the real clock's start and
everything added to it, up to 2^22, which is 400 million percent. -/
theorem cnsRun_close (C : ℝ) (hC : C ≤ 2 ^ 22) : ∀ (l : List Exposure) (c : ℤ) (R e : ℝ),
    (∀ s ∈ l, s.OK) → 0 ≤ c → 0 ≤ R → |(c : ℝ) / 2 ^ 40 - R| ≤ e →
    R + (l.map fun s => cnsAdded s.real s.t).sum ≤ C → e + (l.map (cnsBudget C)).sum ≤ 1 →
    |((runExposures (fun s => cnsStepFx s.stored s.t) l c : ℤ) : ℝ) / 2 ^ 40 -
      runExposures (fun s => cnsStep s.real s.t) l R| ≤ e + (l.map (cnsBudget C)).sum := by
  intro l
  induction l with
  | nil => intro c R e _ _ _ h _ _; simpa [runExposures] using h
  | cons s rest ih =>
    intro c R e hok hc hR hcR hRC he
    simp only [List.map_cons, List.sum_cons] at hRC he ⊢
    have hs := hok s (List.mem_cons_self ..)
    have hrest : ∀ s' ∈ rest, s'.OK := fun s' h => hok s' (List.mem_cons_of_mem _ h)
    have hA0 : 0 ≤ (rest.map fun s => cnsAdded s.real s.t).sum := List.sum_nonneg (fun y hy => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hy
      exact cnsAdded_nonneg s' (hrest s' hs'))
    have hadd0 := cnsAdded_nonneg s hs
    have hB0 : 0 ≤ (rest.map (cnsBudget C)).sum := List.sum_nonneg (fun y hy => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hy
      exact cnsBudget_nonneg C (by linarith) s' (hrest s' hs'))
    obtain ⟨h1, h2, h3, h4⟩ := cnsStep_close C e s c R hs hc hR hcR (by linarith) hC (by linarith)
    have := ih _ _ _ hrest h2 h3 h1 (by linarith) (by linarith)
    simp only [runExposures]
    linarith

/-! ### Oxygen units -/

/-- The most an exposure adds to the difference between the computed OTU count and
the real one: a step of rounding and `2^-30` units a minute. -/
noncomputable def otuBudget (s : Exposure) : ℝ :=
  if s.real ≤ 1 / 2 then 0 else 1 / 2 ^ 40 + (s.t : ℝ) / 60000 / 2 ^ 30

theorem otuBudget_nonneg (s : Exposure) : 0 ≤ otuBudget s := by
  unfold otuBudget; split_ifs <;> positivity

theorem otuAdded_nonneg (x : ℝ) (t : ℕ) : 0 ≤ otuAdded x t := by
  unfold otuAdded; split_ifs with h
  · exact le_rfl
  · have := otuRate_nonneg (x - 1 / 2) (by linarith)
    positivity

theorem otuStep_eq (x : ℝ) (t : ℕ) (R : ℝ) : otuStep x t R = R + otuAdded x t := by
  unfold otuStep otuCharge otuAdded otuRate
  split_ifs
  · ring
  · rfl

/-- One exposure of the OTU count. -/
theorem otuStep_close (e : ℝ) (s : Exposure) (c : ℤ) (R : ℝ) (h : s.OK) (hc : 0 ≤ c)
    (hR : 0 ≤ R) (hcR : |(c : ℝ) / 2 ^ 40 - R| ≤ e) (hRC : R + otuAdded s.real s.t ≤ 2 ^ 22)
    (he : e + otuBudget s ≤ 1) :
    |(otuStepFx s.stored s.t c : ℝ) / 2 ^ 40 - otuStep s.real s.t R| ≤ e + otuBudget s ∧
      0 ≤ otuStepFx s.stored s.t c := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans hcR
  have hb0 := otuBudget_nonneg s
  obtain ⟨hpx, hside, h16⟩ := h
  rw [otuStep_eq]
  unfold otuStepFx
  by_cases hx : s.real ≤ 1 / 2
  · rw [ite_eq_left (Or.inr (hside.mpr hx))]
    have : otuAdded s.real s.t = 0 := by unfold otuAdded; rw [ite_eq_left hx]
    rw [this, add_zero]
    exact ⟨by linarith, hc⟩
  · have hp : ¬s.stored ≤ oxygenFloorFx := fun hp => hx (hside.mp hp)
    by_cases h0 : s.t = 0
    · rw [ite_eq_left (Or.inl h0)]
      have : otuAdded s.real s.t = 0 := by unfold otuAdded; rw [h0]; simp
      rw [this, add_zero]
      exact ⟨by linarith, hc⟩
    rw [ite_eq_right (not_or.mpr ⟨h0, hp⟩)]
    push Not at hx hp
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ s.stored - oxygenFloorFx)
    rw [hn, Int.toNat_natCast]
    have hnR : (n : ℝ) / 2 ^ 40 = s.stored / 2 ^ 40 - 1 / 2 := by
      have h1 := (Int.cast_inj (α := ℝ)).mpr hn
      rw [Int.cast_sub, Int.cast_natCast] at h1
      rw [← h1]; unfold oxygenFloorFx; push_cast; ring
    have hpx' := abs_le.mp hpx
    have hn45 : n ≤ 2 ^ 45 := by
      have h1 : (n : ℝ) / 2 ^ 40 ≤ 32 := by
        have : (1 : ℝ) / 2 ^ 38 ≤ 1 := by norm_num
        linarith [hpx'.2]
      rw [div_le_iff₀ (by positivity)] at h1
      have h2 : (n : ℝ) ≤ ((2 ^ 45 : ℕ) : ℝ) := by cast_powers; exact h1.trans (by norm_num)
      exact Nat.cast_le.mp h2
    have hadd : otuAdded s.real s.t = s.t / 60000 * otuRate (s.real - 1 / 2) := by
      unfold otuAdded; rw [ite_eq_right (not_le.mpr hx)]
    have hbud : otuBudget s = 1 / 2 ^ 40 + (s.t : ℝ) / 60000 / 2 ^ 30 := by
      unfold otuBudget; rw [ite_eq_right (not_le.mpr hx)]
    rw [hadd] at hRC ⊢
    rw [hbud] at he hb0 ⊢
    have hu : (0 : ℝ) < 1 / 2 ^ 40 := by positivity
    have hd := otuDoseFx_error n s.t (s.real - 1 / 2) (by omega) hn45 (by linarith)
      (by rw [hnR, show ∀ a b : ℝ, a - 1 / 2 - (b - 1 / 2) = a - b from fun a b => by ring]
          exact hpx) (by linarith) (by linarith)
    rw [satAdd_eq c _ (2 ^ 22 + 1) (by linarith [(abs_le.mp hd).2, (abs_le.mp hcR).2]) (by norm_num)]
    refine ⟨?_, by positivity⟩
    rw [Int.cast_add, Int.cast_natCast, show ∀ q d : ℝ, ((c : ℝ) + q) / 2 ^ 40 - (R + d) =
      (c / 2 ^ 40 - R) + (q / 2 ^ 40 - d) from fun q d => by ring]
    exact (abs_add_le _ _).trans (add_le_add hcR hd)

/-- The OTU count over any list of exposures whose total stays under 2^22 units. -/
theorem otuRun_close : ∀ (l : List Exposure) (c : ℤ) (R e : ℝ),
    (∀ s ∈ l, s.OK) → 0 ≤ c → 0 ≤ R → |(c : ℝ) / 2 ^ 40 - R| ≤ e →
    R + (l.map fun s => otuAdded s.real s.t).sum ≤ 2 ^ 22 → e + (l.map otuBudget).sum ≤ 1 →
    |((runExposures (fun s => otuStepFx s.stored s.t) l c : ℤ) : ℝ) / 2 ^ 40 -
      runExposures (fun s => otuStep s.real s.t) l R| ≤ e + (l.map otuBudget).sum := by
  intro l
  induction l with
  | nil => intro c R e _ _ _ h _ _; simpa [runExposures] using h
  | cons s rest ih =>
    intro c R e hok hc hR hcR hRC he
    simp only [List.map_cons, List.sum_cons] at hRC he ⊢
    have hA0 : 0 ≤ (rest.map fun s => otuAdded s.real s.t).sum := List.sum_nonneg (fun y hy => by
      obtain ⟨s', -, rfl⟩ := List.mem_map.mp hy
      exact otuAdded_nonneg _ _)
    have hadd0 := otuAdded_nonneg s.real s.t
    have hB0 : 0 ≤ (rest.map otuBudget).sum := List.sum_nonneg (fun y hy => by
      obtain ⟨s', -, rfl⟩ := List.mem_map.mp hy
      exact otuBudget_nonneg s')
    obtain ⟨h1, h2⟩ := otuStep_close e s c R (hok s (List.mem_cons_self ..)) hc hR hcR
      (by linarith) (by linarith)
    have h3 := otuStep_eq s.real s.t R
    have := ih _ _ _ (fun s' h => hok s' (List.mem_cons_of_mem _ h)) h2 (by linarith) h1
      (by linarith) (by linarith)
    simp only [runExposures]
    linarith

end DecoSpec
