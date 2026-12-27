import DecoModel.Verification.Model

/-!
# Stays and moves on a rebreather loop

`DecoModel::record_loop` and `record_loop_transit` do what `DecoSpec` says one loop
segment does. A depth change is cut where the loop turns to pure oxygen or to plain
diluent, so the proof follows the loop over the two cuts. `AfterDive.computed` then
chains the segments of a whole dive.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### The loop's drive -/

/-- What `Rebreather::new` makes sure of: a setpoint above zero and at most 16 bar,
and a diluent that is a gas. -/
structure LoopValid (c : deco_core.ccr.Rebreather) : Prop where
  setpoint_pos : 0 < c.setpoint.val
  setpoint_max : c.setpoint.val ≤ 2 ^ 44
  diluent : GasValid c.diluent

theorem helium_share_spec (c : deco_core.ccr.Rebreather) (h : GasValid c.diluent) :
    deco_core.ccr.Rebreather.helium_share c ⦃ r =>
      r.val = DecoSpec.heliumShare c.diluent.o2.val c.diluent.he.val ⦄ := by
  unfold GasValid at h
  unfold deco_core.ccr.Rebreather.helium_share DecoSpec.heliumShare deco_core.gas.Gas.impl.he
    deco_core.gas.Gas.inert deco_core.units.Fraction.to_bits
  simp only [bind_ok]
  step as ⟨a, ha⟩
  step with complement_spec as ⟨f, hf⟩
  step as ⟨b, hb⟩
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  rw [hr, hs, ha, hb, hf]

theorem shallow_cut_spec (c : deco_core.ccr.Rebreather) (h : LoopValid c) :
    deco_core.ccr.Rebreather.oxygen_only_below c ⦃ r =>
      r.val = DecoSpec.shallowCutFx c.setpoint.val ⦄ := by
  have h1 := h.setpoint_max
  have h2 := h.setpoint_pos
  unfold deco_core.ccr.Rebreather.oxygen_only_below DecoSpec.shallowCutFx
  step with water_vapour_spec as ⟨v, hv⟩
  have : DecoSpec.vapourFx = 68939379062 := rfl
  step as ⟨r, hr⟩
  rw [hr, hv]

/-- `diluent_only_above` is held at `i64::MAX`, past every pressure. -/
theorem deep_cut_spec (c : deco_core.ccr.Rebreather) :
    deco_core.ccr.Rebreather.diluent_only_above c ⦃ r =>
      r.val = min (DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val) (2 ^ 63 - 1) ⦄ := by
  unfold deco_core.ccr.Rebreather.diluent_only_above DecoSpec.deepCutFx deco_core.gas.Gas.impl.o2
    deco_core.units.Bar.Insts.CoreOpsArithAddBarBar.add
  simp only [bind_ok]
  step as ⟨i, hi⟩
  step with water_vapour_spec as ⟨v, hv⟩
  have : DecoSpec.vapourFx = 68939379062 := rfl
  step with i64_saturating_add_top_spec as ⟨r, hr⟩
  rw [hr, hi, hv]

theorem oxygen_gas_spec : deco_core.gas.Gas.OXYGEN ⦃ g => g.o2.val = 2 ^ 31 ∧ g.he.val = 0 ⦄ := by
  unfold deco_core.gas.Gas.OXYGEN
  step with fraction_one_spec as ⟨f, hf⟩
  exact ⟨hf, by simp [deco_core.units.Fraction.ZERO]⟩

/-- `Rebreather::drive_at` is `DecoSpec.loopDrive` for each inert gas. -/
theorem drive_spec (c : deco_core.ccr.Rebreather) (h : LoopValid c) (a : deco_core.units.Bar)
    (ha : a.val ≤ 2 ^ 44) :
    deco_core.ccr.Rebreather.drive_at c a ⦃ shift g =>
      GasValid g ∧ 0 ≤ shift.val ∧ shift.val ≤ 2 ^ 44 ∧ ∀ helium,
        DecoSpec.loopDrive c.setpoint.val c.diluent.o2.val c.diluent.he.val helium a.val =
          (shift.val, DecoSpec.gasShare helium g.o2.val g.he.val) ⦄ := by
  have hg := h.diluent
  unfold GasValid at hg
  have hs0 := h.setpoint_pos
  have hs1 := h.setpoint_max
  have hoxygen : ∀ g : deco_core.gas.Gas, g.o2.val = 2 ^ 31 → g.he.val = 0 →
      GasValid g ∧ ∀ helium, DecoSpec.gasShare helium g.o2.val g.he.val = 0 := by
    intro g h1 h2
    refine ⟨by unfold GasValid; omega, fun helium => ?_⟩
    unfold DecoSpec.gasShare; rw [h1, h2]; cases helium <;> simp
  unfold deco_core.ccr.Rebreather.drive_at DecoSpec.loopDrive deco_core.gas.Gas.inert
  step with complement_spec as ⟨f, hf⟩
  simp only [fraction_eq_zero, bind_ok]
  by_cases h1 : c.diluent.o2.val = 2 ^ 31
  · have h1' : f.val = 0 := by omega
    simp only [h1', h1, decide_true, ite_true, true_or]
    step with oxygen_gas_spec as ⟨g, hg1, hg2⟩
    obtain ⟨v, hz⟩ := hoxygen g hg1 hg2
    exact ⟨v, by simp [bar_zero], by simp [bar_zero], fun helium => by simp [hz, bar_zero]⟩
  have h1' : ¬ f.val = 0 := by omega
  simp only [h1', h1, decide_false, Bool.false_eq_true, ite_false, false_or]
  step with shallow_cut_spec as ⟨cs, hcs⟩
  step as ⟨b, hb⟩
  rw [hcs] at hb
  by_cases h2 : a.val ≤ DecoSpec.shallowCutFx c.setpoint.val
  · simp only [h2, decide_true] at hb
    simp only [hb, h2, ite_true]
    step with oxygen_gas_spec as ⟨g, hg1, hg2⟩
    obtain ⟨v, hz⟩ := hoxygen g hg1 hg2
    exact ⟨v, by simp [bar_zero], by simp [bar_zero], fun helium => by simp [hz, bar_zero]⟩
  simp only [h2, decide_false] at hb
  simp only [hb, h2, Bool.false_eq_true, ite_false]
  step with deep_cut_spec as ⟨cd, hcd⟩
  step as ⟨b', hb'⟩
  rw [hcd] at hb'
  by_cases h3 : DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val ≤ a.val
  · have h3' : min (DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val) (2 ^ 63 - 1) ≤ a.val := by
      omega
    simp only [h3', decide_true] at hb'
    simp only [hb', h3, ite_true, WP.spec_ok]
    exact ⟨h.diluent, by simp [bar_zero], by simp [bar_zero], fun helium => by rw [bar_zero]⟩
  · have h3' : ¬ min (DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val) (2 ^ 63 - 1) ≤ a.val := by
      omega
    simp only [h3', decide_false] at hb'
    simp only [hb', h3, Bool.false_eq_true, ite_false, deco_core.gas.Gas.new_unchecked]
    step with helium_share_spec c h.diluent as ⟨s, hs⟩
    have hle := DecoSpec.heliumShare_le c.diluent.o2.val c.diluent.he.val
    have h0 : deco_core.units.Fraction.ZERO.val = 0 := by simp [deco_core.units.Fraction.ZERO]
    refine ⟨?_, by omega, hs1, fun helium => ?_⟩
    · unfold GasValid; simp only [h0]; omega
    · simp only [h0, hs]

theorem loopPpo2_bound (sp a : ℤ) (o2 : ℕ) (ho : o2 ≤ 2 ^ 31) (h0 : 0 ≤ sp) (h1 : sp ≤ 2 ^ 44)
    (ha : |a| ≤ 2 ^ 59) : |DecoSpec.loopPpo2Fx sp o2 a| ≤ 2 ^ 60 := by
  have hp := abs_le.mp (portionFx_abs a o2 (2 ^ 59) ho (by exact_mod_cast ha))
  have ha' := abs_le.mp ha
  push_cast at hp
  unfold DecoSpec.loopPpo2Fx
  rw [abs_le]
  split_ifs <;> omega

/-- `Rebreather::loop_ppo2`. -/
theorem loop_ppo2_spec (c : deco_core.ccr.Rebreather) (h : LoopValid c) (a : deco_core.units.Bar) :
    deco_core.ccr.Rebreather.loop_ppo2 c a ⦃ r =>
      r.val = DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val a.val ⦄ := by
  have hg := h.diluent
  unfold GasValid at hg
  unfold deco_core.ccr.Rebreather.loop_ppo2 DecoSpec.loopPpo2Fx deco_core.gas.Gas.inert
  step with complement_spec as ⟨f, hf⟩
  simp only [fraction_eq_zero, bind_ok]
  by_cases h1 : c.diluent.o2.val = 2 ^ 31
  · have h1' : f.val = 0 := by omega
    simp only [h1', h1, decide_true, ite_true, WP.spec_ok]
  have h1' : ¬ f.val = 0 := by omega
  simp only [h1', h1, decide_false, Bool.false_eq_true, ite_false]
  step as ⟨x, hx⟩
  step with ppo2_spec as ⟨y, hy⟩
  step as ⟨r, hr⟩
  rw [hr, hx, hy]; rfl

/-! ### Where a leg is cut -/

theorem legPressure_between (a₁ a₂ : ℤ) (t s : ℕ) :
    min a₁ a₂ ≤ DecoSpec.legPressure a₁ a₂ t s ∧ DecoSpec.legPressure a₁ a₂ t s ≤ max a₁ a₂ := by
  obtain ⟨h1, h2⟩ := DecoSpec.scaleFx_range (a₂ - a₁) (DecoSpec.shareFx s t)
    (DecoSpec.shareFx_lt _ _)
  unfold DecoSpec.legPressure
  rcases le_total a₁ a₂ with h | h
  · have := h1 (by omega); omega
  · have := h2 (by omega); omega

theorem leg_pressure_spec (p q : deco_core.units.Bar) (t s : deco_core.units.Minutes)
    (hp : 0 ≤ p.val) (hp1 : p.val ≤ 2 ^ 44) (hq : 0 ≤ q.val) (hq1 : q.val ≤ 2 ^ 44) :
    deco_core.model.leg_pressure_at p q t s ⦃ r =>
      r.val = DecoSpec.legPressure p.val q.val t.val.toNat s.val.toNat ⦄ := by
  have hb := legPressure_between p.val q.val t.val.toNat s.val.toNat
  unfold deco_core.model.leg_pressure_at
  unfold DecoSpec.legPressure at hb ⊢
  step as ⟨d, hd⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨f, hf⟩
  step as ⟨m, hm⟩
  rw [hd, hf, hx, hy] at hm
  rw [← hm] at hb ⊢
  step with bar_add_spec p m (by omega) (by omega) as ⟨r, hr⟩
  exact hr

/-- `leg_time_at` lies on the leg, and with the caller's `max(since)` it is
`DecoSpec.cutTime`. -/
theorem leg_time_spec (p q cut : deco_core.units.Bar) (t : deco_core.units.Minutes)
    (hp : 0 ≤ p.val) (hp1 : p.val ≤ 2 ^ 44) (hq : 0 ≤ q.val) (hq1 : q.val ≤ 2 ^ 44)
    (hc : 0 ≤ cut.val) (hc1 : cut.val ≤ 2 ^ 44) (ht : 0 ≤ t.val) (ht1 : t.val ≤ 2 ^ 50) :
    deco_core.model.leg_time_at p q t cut ⦃ r => 0 ≤ r.val ∧ r.val ≤ t.val ∧ ∀ since : ℕ,
      DecoSpec.cutTime p.val q.val cut.val t.val.toNat since = max r.val.toNat since ⦄ := by
  have h1 : (1#i64 : Std.I64).val = 1 := by simp
  have h1' : ((-1)#i64 : Std.I64).val = -1 := by simp
  unfold deco_core.model.leg_time_at DecoSpec.cutTime
  step as ⟨d, hd⟩
  step as ⟨part, hpart⟩
  step as ⟨e, he⟩
  step as ⟨whole, hwhole⟩
  step as ⟨f, hf⟩
  step as ⟨near, hnear⟩
  have hnr := (DecoSpec.scaleFx_range t.val f.val (by scalar_tac)).1 ht
  rw [← hnear] at hnr
  replace hnear : near.val = DecoSpec.scaleFx (t.val.toNat : ℤ)
      (DecoSpec.shareFx (cut.val - p.val).natAbs (q.val - p.val).natAbs) := by
    rw [hnear, hf, hpart, hwhole, hd, he, Int.toNat_of_nonneg ht]
  rw [← hnear]
  step as ⟨b, hb⟩
  have hdir : (if b = true then ok 1#i64 else ok (-1)#i64 : RustM Std.I64) ⦃ s =>
      s.val = if p.val < q.val then 1 else -1 ⦄ := by
    by_cases h : p.val < q.val
    · simp only [h, decide_true] at hb; simp [hb, h]
    · simp only [h, decide_false] at hb; simp [hb, h]
  step with hdir as ⟨dir, hdir'⟩
  have hdr : -1 ≤ dir.val ∧ dir.val ≤ 1 := by rw [hdir']; split_ifs <;> omega
  step with leg_pressure_spec as ⟨at_, hat⟩
  step as ⟨b', hb'⟩
  rw [hat] at hb'
  have hside : (if b' = true then
      deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add near dir else ok near) ⦃ s =>
      s.val = if DecoSpec.legPressure p.val q.val t.val.toNat near.val.toNat < cut.val then
        near.val + (if p.val < q.val then 1 else -1) else near.val ⦄ := by
    by_cases h : DecoSpec.legPressure p.val q.val t.val.toNat near.val.toNat < cut.val
    · simp only [h, decide_true] at hb'
      simp only [hb', h, ite_true]
      step as ⟨s, hs⟩
      rw [hs, hdir']
    · simp only [h, decide_false] at hb'
      simp only [hb', h, Bool.false_eq_true, ite_false, WP.spec_ok]
  step with hside as ⟨side, hside'⟩
  rw [← hside']
  unfold deco_core.units.Minutes.non_negative
  step as ⟨m, hm⟩
  step as ⟨n, hn⟩
  refine ⟨by omega, by omega, fun since => ?_⟩
  omega

/-! ### One piece of a leg on the loop -/

/-- A little over the greatest inspired pressure, in steps: 16 bar and an eighth. -/
def inspiredMax : ℤ := 2 ^ 44 + 2 ^ 37

theorem inspiredFx_max (a : ℤ) (s : ℕ) (hs : s ≤ 2 ^ 31) (h0 : -2 ^ 44 ≤ a) (h1 : a ≤ 2 ^ 44) :
    |DecoSpec.inspiredFx a s| ≤ inspiredMax := by
  unfold DecoSpec.inspiredFx inspiredMax
  exact_mod_cast portionFx_abs _ s (2 ^ 44 + 2 ^ 37) hs
    (by rw [abs_le]; unfold DecoSpec.vapourFx; push_cast; omega)

/-- One step moves the bound on a tension by at most twice the inspired one. -/
theorem fxStep_growth (P A E B : ℤ) (t h : ℕ) (hh : 0 < h) (hh1 : h ≤ 2 ^ 26) (ht : t ≤ 2 ^ 50)
    (hB : inspiredMax ≤ B) (hP : |P| ≤ B) (hA : |A| ≤ inspiredMax)
    (hE : |E| ≤ inspiredMax) : |DecoSpec.fxStep P A E t h| ≤ B + 2 * inspiredMax := by
  have hP' := abs_le.mp hP
  have hA' := abs_le.mp hA
  have hE' := abs_le.mp hE
  have hI : inspiredMax = 2 ^ 44 + 2 ^ 37 := rfl
  unfold DecoSpec.fxStep
  split_ifs with ht0
  · rw [abs_le]; omega
  obtain ⟨u1, u2⟩ := DecoSpec.scaleFx_range (A - P) _ (DecoSpec.uptakeOf_error t h hh).1
  have b2 := abs_le.mp (scaleFx_abs (E - A) _ (2 * (2 ^ 44 + 2 ^ 37))
    (DecoSpec.rampOf_error t h (by omega) ht hh hh1).1 (by rw [abs_le]; push_cast; omega))
  push_cast at b2
  rw [abs_le]
  rcases le_total P A with h | h
  · have := u1 (by omega); omega
  · have := u2 (by omega); omega

/-- `r` is `m` with its tissues and clocks run on: `step` for each gas of each
compartment, and both clocks over the exposures `l`. The reference is not yet
refreshed. -/
structure Loaded (m r : deco_core.model.DecoModel) (step : ℕ → Bool → ℤ → ℤ)
    (l : List DecoSpec.Exposure) : Prop where
  nitrogen : ∀ i, (entryAt r.tissues.n2 i).val =
    step ((nitrogenFigures m.variant).millis i) false (entryAt m.tissues.n2 i).val
  helium : ∀ i, (entryAt r.tissues.he i).val =
    step ((heliumFigures m.variant).millis i) true (entryAt m.tissues.he i).val
  cns : r.oxygen.cns_fraction.val =
    DecoSpec.runExposures (fun s => DecoSpec.cnsStepFx s.stored s.t) l m.oxygen.cns_fraction.val
  otu : r.oxygen.otu.val =
    DecoSpec.runExposures (fun s => DecoSpec.otuStepFx s.stored s.t) l m.oxygen.otu.val
  rest : r = { m with tissues := r.tissues, oxygen := r.oxygen }

/-- Every tension is within `B` steps of zero. -/
def Within (m : deco_core.model.DecoModel) (B : ℤ) : Prop :=
  ∀ i, |(entryAt m.tissues.n2 i).val| ≤ B ∧ |(entryAt m.tissues.he i).val| ≤ B

/-- `loop_piece_unchecked`. -/
theorem loop_piece_spec (m : deco_core.model.DecoModel) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) (B : ℤ) (hm : Within m B) (hB : inspiredMax ≤ B) (hB1 : B ≤ 2 ^ 50)
    (p q : deco_core.units.Bar) (t : deco_core.units.Minutes) (hp : 0 ≤ p.val)
    (hp1 : p.val ≤ 2 ^ 44) (hq : 0 ≤ q.val) (hq1 : q.val ≤ 2 ^ 44) (ht : 0 ≤ t.val)
    (ht1 : t.val ≤ 2 ^ 50) (G : ℝ → ℝ) (x y : ℝ) :
    deco_core.model.DecoModel.loop_piece_unchecked m p q t c ⦃ r =>
      Loaded m r (fun h helium P => DecoSpec.loopPiece c.setpoint.val c.diluent.o2.val
          c.diluent.he.val helium h P p.val q.val t.val.toNat)
        (DecoSpec.sliceExposures (DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val) G p.val q.val
          x y t.val.toNat) ∧ Within r (B + 2 * inspiredMax) ⦄ := by
  have hg := hc.diluent
  unfold GasValid at hg
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  have hs0 := hc.setpoint_pos
  have hs1 := hc.setpoint_max
  unfold deco_core.model.DecoModel.loop_piece_unchecked
  step as ⟨d, hd⟩
  step as ⟨half, hhalf⟩
  replace hhalf : half.val = (q.val - p.val).tdiv 2 := by rw [hhalf, hd]
  have hmid : min p.val q.val ≤ p.val + half.val ∧ p.val + half.val ≤ max p.val q.val := by
    rw [hhalf]
    rcases le_total p.val q.val with h | h
    · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    · have : (q.val - p.val).tdiv 2 = -((p.val - q.val) / 2) := by
        rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), ← Int.neg_tdiv]; congr 1; ring
      rw [this]; omega
  step with bar_add_spec p half (by omega) (by omega) as ⟨middle, hmiddle⟩
  step with drive_spec c hc middle (by omega) as ⟨shift, g, hgas, hsh0, hsh1, hdrive⟩
  rw [hmiddle, hhalf] at hdrive
  step as ⟨b, hb⟩
  have hb' : b = true := by rw [hb, hz]; simpa using ht
  subst hb'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step with bar_sub_spec p shift (by omega) (by omega) as ⟨A, hA⟩
  step with bar_sub_spec q shift (by omega) (by omega) as ⟨E, hE⟩
  have hmod : ∀ i, Moderate (entryAt m.tissues.n2 i) ∧ Moderate (entryAt m.tissues.he i) := by
    intro i; unfold Moderate; have := hm i; omega
  step with transit_spec m.tissues A E g t m.variant (fun i => (hmod i).1) (fun i => (hmod i).2)
    (by rw [abs_le]; omega) (by rw [abs_le]; omega) hgas as ⟨t', ht'⟩
  have hf : GivesPpo2 deco_core.model.DecoModel.loop_piece_unchecked.closure.Insts.CoreOpsFunctionFnTupleBarBar
      c (DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val) := by
    intro a ha
    simp only [deco_core.model.DecoModel.loop_piece_unchecked.closure.Insts.CoreOpsFunctionFnTupleBarBar.call]
    step with loop_ppo2_spec c hc a as ⟨r, hr⟩
    exact ⟨hr, by rw [hr]; exact loopPpo2_bound _ _ _ (by omega) (by omega) hs1 ha⟩
  step with charge_slices_spec _ c _ hf m.oxygen p q t (by rw [abs_le]; omega)
    (by rw [abs_le]; omega) ht (by omega) G x y as ⟨o', hcns, hotu⟩
  have hgv : g.o2.val + g.he.val ≤ 2 ^ 31 := hgas
  refine ⟨⟨fun i => ?_, fun i => ?_, hcns, hotu, rfl⟩, fun i => ?_⟩
  · simp only [DecoSpec.loopPiece, hdrive]
    rw [← hA, ← hE]; exact (ht' i).1
  · simp only [DecoSpec.loopPiece, hdrive]
    rw [← hA, ← hE]; exact (ht' i).2
  · obtain ⟨⟨k1, k2⟩, k3, k4⟩ := millis_range m.variant i
    have hs : nitrogenShare g ≤ 2 ^ 31 := by unfold nitrogenShare; omega
    have hh : g.he.val ≤ 2 ^ 31 := by omega
    have a1 := inspiredFx_max A.val _ hs (by omega) (by omega)
    have a2 := inspiredFx_max E.val _ hs (by omega) (by omega)
    have a3 := inspiredFx_max A.val _ hh (by omega) (by omega)
    have a4 := inspiredFx_max E.val _ hh (by omega) (by omega)
    simp only [(ht' i).1, (ht' i).2]
    exact ⟨fxStep_growth _ _ _ B _ _ k1 k2 (by omega) hB (hm i).1 a1 a2,
      fxStep_growth _ _ _ B _ _ k3 k4 (by omega) hB (hm i).2 a3 a4⟩

/-- `hold_loop_unchecked`. -/
theorem loop_hold_spec (m : deco_core.model.DecoModel) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) (hm : ModelValid m) (p : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (hp : 0 ≤ p.val) (hp1 : p.val ≤ 2 ^ 44) (x : ℝ) :
    deco_core.model.DecoModel.hold_loop_unchecked m p t c ⦃ r =>
      Loaded m r (fun h helium P => DecoSpec.loopHold c.setpoint.val c.diluent.o2.val
          c.diluent.he.val helium h P p.val t.val.toNat)
        [⟨DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val p.val, x, t.val.toNat⟩] ∧
      Bounded r.tissues ⦄ := by
  have hg := hc.diluent
  unfold GasValid at hg
  have hmod := hm.holds.bounded.moderate
  unfold deco_core.model.DecoModel.hold_loop_unchecked
  step with drive_spec c hc p hp1 as ⟨shift, g, hgas, hsh0, hsh1, hdrive⟩
  step with bar_sub_spec p shift (by omega) (by omega) as ⟨A, hA⟩
  step with constant_depth_spec m.tissues A g t m.variant (fun i => (hmod i).1)
    (fun i => (hmod i).2) (by rw [abs_le]; omega) hgas as ⟨t', ht'⟩
  step with loop_ppo2_spec c hc p as ⟨b, hb⟩
  step with expose_spec as ⟨o', hcns, hotu⟩
  have hgv : g.o2.val + g.he.val ≤ 2 ^ 31 := hgas
  refine ⟨⟨fun i => ?_, fun i => ?_, by rw [← hb]; exact hcns, by rw [← hb]; exact hotu, rfl⟩,
    fun i => ?_⟩
  · simp only [DecoSpec.loopHold, hdrive]
    rw [← hA]; exact (ht' i).1
  · simp only [DecoSpec.loopHold, hdrive]
    rw [← hA]; exact (ht' i).2
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hm.holds.bounds i
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := millis_range m.variant i
    have hn := inspiredFx_bound A.val (nitrogenShare g) (by unfold nitrogenShare; omega) (by omega)
      (by omega)
    have hh := inspiredFx_bound A.val g.he.val (by omega) (by omega) (by omega)
    simp only [(ht' i).1, (ht' i).2]
    exact ⟨fxStep_bound _ _ _ _ _ k1 k2 (.inl rfl) a1 a2 hn hn,
      fxStep_bound _ _ _ _ _ k3 k4 (.inl rfl) b1 b2 hh hh⟩

/-! ### The cuts -/

/-- Where the loop over the cuts is once it has met the cuts `taken`, on a leg from
`a₁` to `a₂` in `T` milliseconds: at `p`, `s` milliseconds in, with the tissues and
clocks `DecoSpec` has there. -/
structure RunTo (m now : deco_core.model.DecoModel) (c : deco_core.ccr.Rebreather) (a₁ a₂ : ℤ)
    (T : ℕ) (G : ℝ → ℝ) (x y : ℝ) (taken : List ℤ) (p : ℤ) (s : ℕ) : Prop where
  nitrogen : ∀ i, taken.foldl (DecoSpec.loopCut c.setpoint.val c.diluent.o2.val c.diluent.he.val
      false ((nitrogenFigures m.variant).millis i) a₁ a₂ T) ((entryAt m.tissues.n2 i).val, a₁, 0) =
    ((entryAt now.tissues.n2 i).val, p, s)
  helium : ∀ i, taken.foldl (DecoSpec.loopCut c.setpoint.val c.diluent.o2.val c.diluent.he.val
      true ((heliumFigures m.variant).millis i) a₁ a₂ T) ((entryAt m.tissues.he i).val, a₁, 0) =
    ((entryAt now.tissues.he i).val, p, s)
  clocks : ∃ es, taken.foldl (DecoSpec.loopCutExposures (DecoSpec.loopPpo2Fx c.setpoint.val
      c.diluent.o2.val) G a₁ a₂ x y T) ([], a₁, 0) = (es, p, s) ∧
    now.oxygen.cns_fraction.val = DecoSpec.runExposures
      (fun s => DecoSpec.cnsStepFx s.stored s.t) es m.oxygen.cns_fraction.val ∧
    now.oxygen.otu.val = DecoSpec.runExposures
      (fun s => DecoSpec.otuStepFx s.stored s.t) es m.oxygen.otu.val
  rest : now = { m with tissues := now.tissues, oxygen := now.oxygen }
  within : Within now ((1 + 2 * taken.length) * inspiredMax)
  on_leg : min a₁ a₂ ≤ p ∧ p ≤ max a₁ a₂
  in_time : s ≤ T

/-- The code's cut is `DecoSpec`'s, held at `i64::MAX`. -/
def SameCut (c : deco_core.units.Bar) (z : ℤ) : Prop := c.val = min z (2 ^ 63 - 1)

/-- One turn of the loop: a cut that does not lie ahead changes nothing. -/
theorem RunTo.skip {m now : deco_core.model.DecoModel} {c : deco_core.ccr.Rebreather} {a₁ a₂ : ℤ}
    {T : ℕ} {G : ℝ → ℝ} {x y : ℝ} {taken : List ℤ} {p : ℤ} {s : ℕ}
    (h : RunTo m now c a₁ a₂ T G x y taken p s) (z : ℤ)
    (hz : ¬ ((p < z ∧ z < a₂) ∨ (z < p ∧ a₂ < z))) :
    RunTo m now c a₁ a₂ T G x y (taken ++ [z]) p s := by
  obtain ⟨es, he, hcns, hotu⟩ := h.clocks
  refine ⟨fun i => ?_, fun i => ?_, ⟨es, ?_, hcns, hotu⟩, h.rest, fun i => ?_, h.on_leg, h.in_time⟩
  · rw [List.foldl_append, h.nitrogen i]
    simp only [List.foldl_cons, List.foldl_nil, DecoSpec.loopCut, hz, ite_false]
  · rw [List.foldl_append, h.helium i]
    simp only [List.foldl_cons, List.foldl_nil, DecoSpec.loopCut, hz, ite_false]
  · rw [List.foldl_append, he]
    simp only [List.foldl_cons, List.foldl_nil, DecoSpec.loopCutExposures, hz, ite_false]
  · have hI : inspiredMax = 2 ^ 44 + 2 ^ 37 := rfl
    have := h.within i
    rw [List.length_append, List.length_singleton]
    push_cast
    constructor
    · exact this.1.trans (by rw [hI]; ring_nf; omega)
    · exact this.2.trans (by rw [hI]; ring_nf; omega)

/-- One turn of the loop: the leg runs on to a cut ahead. -/
theorem RunTo.cut {m now next : deco_core.model.DecoModel} {c : deco_core.ccr.Rebreather}
    {a₁ a₂ : ℤ} {T : ℕ} {G : ℝ → ℝ} {x y : ℝ} {taken : List ℤ} {p : ℤ} {s : ℕ}
    (h : RunTo m now c a₁ a₂ T G x y taken p s) (z : ℤ)
    (hz : (p < z ∧ z < a₂) ∨ (z < p ∧ a₂ < z)) (reached : ℤ) (w n : ℕ)
    (hw : w = DecoSpec.cutTime a₁ a₂ z T s) (hr : reached = DecoSpec.legPressure a₁ a₂ T w)
    (hn : n = w - s) (hwT : w ≤ T)
    (hstep : Loaded now next (fun h helium P => DecoSpec.loopPiece c.setpoint.val
        c.diluent.o2.val c.diluent.he.val helium h P p reached n)
      (DecoSpec.sliceExposures (DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val) G p reached
        (DecoSpec.realLeg x y T s) (DecoSpec.realLeg x y T w) n))
    (hin : Within next ((1 + 2 * taken.length) * inspiredMax + 2 * inspiredMax)) :
    RunTo m next c a₁ a₂ T G x y (taken ++ [z]) reached w := by
  subst hn
  have hv : now.variant = m.variant := by rw [h.rest]
  obtain ⟨es, he, hcns, hotu⟩ := h.clocks
  refine ⟨fun i => ?_, fun i => ?_, ⟨es ++ DecoSpec.sliceExposures
    (DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val) G p reached (DecoSpec.realLeg x y T s)
    (DecoSpec.realLeg x y T w) (w - s), ?_, ?_, ?_⟩, ?_, ?_, ?_, hwT⟩
  · rw [List.foldl_append, h.nitrogen i, hstep.nitrogen i, hv]
    simp only [List.foldl_cons, List.foldl_nil, DecoSpec.loopCut, hz, ite_true]
    rw [← hw, ← hr]
  · rw [List.foldl_append, h.helium i, hstep.helium i, hv]
    simp only [List.foldl_cons, List.foldl_nil, DecoSpec.loopCut, hz, ite_true]
    rw [← hw, ← hr]
  · rw [List.foldl_append, he]
    simp only [List.foldl_cons, List.foldl_nil, DecoSpec.loopCutExposures, hz, ite_true]
    rw [← hw, ← hr]
  · rw [runExposures_append, ← hcns]; exact hstep.cns
  · rw [runExposures_append, ← hotu]; exact hstep.otu
  · rw [hstep.rest, h.rest]
  · intro i
    have := hin i
    rw [List.length_append, List.length_singleton]
    push_cast
    rw [show (1 + 2 * ((taken.length : ℤ) + 1)) * inspiredMax =
      (1 + 2 * (taken.length : ℤ)) * inspiredMax + 2 * inspiredMax by ring]
    exact this
  · rw [hr]; exact legPressure_between _ _ _ _

/-- What the loop does at a cut that lies ahead. -/
theorem cut_turn_spec (m now : deco_core.model.DecoModel) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) (p q : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (hp : 0 ≤ p.val) (hp1 : p.val ≤ 2 ^ 44) (hq : 0 ≤ q.val)
    (hq1 : q.val ≤ 2 ^ 44) (ht : 0 ≤ t.val) (ht1 : t.val ≤ 2 ^ 50) (G : ℝ → ℝ) (x y : ℝ)
    (it : core.array.iter.IntoIter deco_core.units.Bar 2#usize) (taken : List ℤ)
    (htaken : taken.length ≤ 1) (at_ cut : deco_core.units.Bar) (since : deco_core.units.Minutes)
    (hs0 : 0 ≤ since.val)
    (hrun : RunTo m now c p.val q.val t.val.toNat G x y taken at_.val since.val.toNat)
    (ha : (at_.val < cut.val ∧ cut.val < q.val) ∨ (cut.val < at_.val ∧ q.val < cut.val)) :
    (do
      let m ← deco_core.model.leg_time_at p q t cut
      let when_ ← core.cmp.Ord.max.default deco_core.units.Minutes.Insts.CoreCmpOrd m since
      let reached ← deco_core.model.leg_pressure_at p q t when_
      let m1 ← deco_core.units.Minutes.Insts.CoreOpsArithSubMinutesMinutes.sub when_ since
      let self1 ← deco_core.model.DecoModel.loop_piece_unchecked now at_ reached m1 c
      ok (ControlFlow.cont (it, self1, reached, when_)) :
      RustM (ControlFlow (core.array.iter.IntoIter deco_core.units.Bar 2#usize ×
        deco_core.model.DecoModel × deco_core.units.Bar × deco_core.units.Minutes)
        (deco_core.model.DecoModel × deco_core.units.Bar × deco_core.units.Minutes))) ⦃ r =>
      ∃ next reached when_, r = ControlFlow.cont (it, next, reached, when_) ∧ 0 ≤ when_.val ∧
        RunTo m next c p.val q.val t.val.toNat G x y (taken ++ [cut.val]) reached.val
          when_.val.toNat ⦄ := by
  have hI : inspiredMax = 2 ^ 44 + 2 ^ 37 := rfl
  have hleg := hrun.on_leg
  have htime := hrun.in_time
  step with leg_time_spec p q cut t hp hp1 hq hq1 (by omega) (by omega) ht ht1 as ⟨w, hw0, hw1, hw⟩
  step as ⟨when_, hwhen⟩
  step with leg_pressure_spec p q t when_ hp hp1 hq hq1 as ⟨reached, hreached⟩
  have hb := legPressure_between p.val q.val t.val.toNat when_.val.toNat
  rw [← hreached] at hb
  step with minutes_sub_spec when_ since (by omega) (by omega) as ⟨n, hn⟩
  have hB : inspiredMax ≤ (1 + 2 * (taken.length : ℤ)) * inspiredMax ∧
      (1 + 2 * (taken.length : ℤ)) * inspiredMax ≤ 2 ^ 50 := by rw [hI]; omega
  step with loop_piece_spec now c hc _ hrun.within hB.1 hB.2 at_ reached n (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) G
    (DecoSpec.realLeg x y t.val.toNat since.val.toNat)
    (DecoSpec.realLeg x y t.val.toNat when_.val.toNat) as ⟨next, hnext, hin⟩
  exact ⟨next, reached, when_, rfl, by omega, hrun.cut cut.val ha reached.val when_.val.toNat n.val.toNat
    (by rw [hw]; omega) hreached (by omega) (by omega) hnext hin⟩

/-- The loop over the cuts. -/
theorem cuts_loop_spec (m : deco_core.model.DecoModel) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) (hm : Within m inspiredMax) (p q : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (hp : 0 ≤ p.val) (hp1 : p.val ≤ 2 ^ 44) (hq : 0 ≤ q.val)
    (hq1 : q.val ≤ 2 ^ 44) (ht : 0 ≤ t.val) (ht1 : t.val ≤ 2 ^ 50) (G : ℝ → ℝ) (x y : ℝ)
    (it : core.array.iter.IntoIter deco_core.units.Bar 2#usize) (cuts : List ℤ)
    (hcuts : List.Forall₂ SameCut (pending it) cuts) (hlen : cuts.length = 2) :
    deco_core.model.DecoModel.ramp_loop_unchecked_loop it m p q t c p deco_core.units.Minutes.ZERO
      ⦃ now at_ since => 0 ≤ since.val ∧
        RunTo m now c p.val q.val t.val.toNat G x y cuts at_.val since.val.toNat ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  have hI : inspiredMax = 2 ^ 44 + 2 ^ 37 := rfl
  unfold deco_core.model.DecoModel.ramp_loop_unchecked_loop
  apply loop.spec_decr_nat (fun z => (pending z.1).length)
    (fun z => 0 ≤ z.2.2.2.val ∧ ∃ taken rest, cuts = taken ++ rest ∧
      List.Forall₂ SameCut (pending z.1) rest ∧
      RunTo m z.2.1 c p.val q.val t.val.toNat G x y taken z.2.2.1.val z.2.2.2.val.toNat)
  · rintro ⟨it, now, at_, since⟩ ⟨hs0, taken, rest, hsplit, hrest, hrun⟩
    simp only at hs0 hrest hrun ⊢
    unfold deco_core.model.DecoModel.ramp_loop_unchecked_loop.body
    step with into_iter_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨cut, hcons, ho⟩
    · subst ho
      rw [hnil] at hrest
      cases hrest
      refine WP.spec_ok _ |>.mpr ?_
      rw [hsplit, List.append_nil]
      exact ⟨hs0, hrun⟩
    subst ho
    simp only
    rw [hcons] at hrest
    cases hrest with
    | @cons _ z _ rest' hcut hrest' =>
    have hsplit' : cuts = (taken ++ [z]) ++ rest' := by rw [hsplit]; simp
    have hshort : (pending it1).length < (pending it).length := by rw [hcons]; simp
    have htaken : taken.length ≤ 1 := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons] at this
      omega
    unfold SameCut at hcut
    have hleg := hrun.on_leg
    simp only [bar_gt_eq, bar_lt_eq, bind_ok]
    by_cases ha : (at_.val < z ∧ z < q.val) ∨ (z < at_.val ∧ q.val < z)
    · have hcz : cut.val = z := by omega
      rw [← hcz] at ha hsplit'
      have hturn := cut_turn_spec m now c hc p q t hp hp1 hq hq1 ht ht1 G x y it1 taken htaken at_
        cut since hs0 hrun ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, decide_true, ite_true, bind_ok]
        refine WP.spec_mono hturn ?_
        rintro _ ⟨next, reached, when_, rfl, hw0, hnext⟩
        exact ⟨hw0, ⟨_, rest', hsplit', hrest', hnext⟩, hshort⟩
      · have h3 : ¬ at_.val < cut.val := by omega
        simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true,
          bind_ok]
        refine WP.spec_mono hturn ?_
        rintro _ ⟨next, reached, when_, rfl, hw0, hnext⟩
        exact ⟨hw0, ⟨_, rest', hsplit', hrest', hnext⟩, hshort⟩
    · have hskip := hrun.skip z ha
      by_cases h1 : at_.val < cut.val
      · have h2 : ¬ cut.val < q.val := by omega
        have h3 : ¬ cut.val < at_.val := by omega
        simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true,
          bind_ok]
        refine WP.spec_ok _ |>.mpr ?_
        exact ⟨hs0, ⟨_, rest', hsplit', hrest', hskip⟩, hshort⟩
      by_cases h3 : cut.val < at_.val
      · have h2 : ¬ q.val < cut.val := by omega
        simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ite_false, ite_true,
          bind_ok]
        refine WP.spec_ok _ |>.mpr ?_
        exact ⟨hs0, ⟨_, rest', hsplit', hrest', hskip⟩, hshort⟩
      · simp only [h1, h3, decide_false, Bool.false_eq_true, ite_false, bind_ok]
        refine WP.spec_ok _ |>.mpr ?_
        exact ⟨hs0, ⟨_, rest', hsplit', hrest', hskip⟩, hshort⟩
  · refine ⟨by simp [hz], [], cuts, rfl, hcuts, ?_⟩
    refine ⟨fun i => by rw [hz]; rfl, fun i => by rw [hz]; rfl, ⟨[], by rw [hz]; rfl, rfl, rfl⟩, rfl, ?_,
      by simp only; omega, by rw [hz]; simp⟩
    simpa using hm

/-! ### A whole leg on the loop -/

/-- `ramp_loop_unchecked`. -/
theorem loop_ramp_spec (m : deco_core.model.DecoModel) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) (hm : ModelValid m) (p q : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (hp : 0 ≤ p.val) (hp1 : p.val ≤ 2 ^ 44) (hq : 0 ≤ q.val)
    (hq1 : q.val ≤ 2 ^ 44) (ht : 0 ≤ t.val) (ht1 : t.val ≤ 2 ^ 50) (G : ℝ → ℝ) (x y : ℝ) :
    deco_core.model.DecoModel.ramp_loop_unchecked m p q t c ⦃ r =>
      Loaded m r (fun h helium P => DecoSpec.loopRamp c.setpoint.val c.diluent.o2.val
          c.diluent.he.val helium h P p.val q.val t.val.toNat)
        (DecoSpec.loopLegExposures (DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val) G
          (DecoSpec.shallowCutFx c.setpoint.val)
          (DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val) p.val q.val x y t.val.toNat) ∧
      Bounded r.tissues ⦄ := by
  have hI : inspiredMax = 2 ^ 44 + 2 ^ 37 := rfl
  have hv : DecoSpec.vapourFx = 68939379062 := rfl
  have hs0 := hc.setpoint_pos
  have hs1 := hc.setpoint_max
  unfold deco_core.model.DecoModel.ramp_loop_unchecked DecoSpec.loopRamp DecoSpec.loopLegExposures
  simp only [bar_eq, bind_ok]
  by_cases heq : p.val = q.val
  · simp only [heq, decide_true, ite_true]
    rw [← heq]
    exact loop_hold_spec m c hc hm p t hp hp1 (G x)
  simp only [heq, decide_false, Bool.false_eq_true, ite_false]
  step with shallow_cut_spec c hc as ⟨cs, hcs⟩
  step with deep_cut_spec c as ⟨cd, hcd⟩
  have hsame1 : SameCut cs (DecoSpec.shallowCutFx c.setpoint.val) := by
    unfold SameCut; rw [hcs]; unfold DecoSpec.shallowCutFx; omega
  simp only [bar_gt_eq, bind_ok]
  have hcuts : (if decide (p.val < q.val) = true then
        ok (Array.make 2#usize [cs, cd] : Array deco_core.units.Bar 2#usize)
      else ok (Array.make 2#usize [cd, cs] : Array deco_core.units.Bar 2#usize)) ⦃ a =>
      List.Forall₂ SameCut a.val (if p.val < q.val then
          [DecoSpec.shallowCutFx c.setpoint.val, DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val]
        else
          [DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val, DecoSpec.shallowCutFx c.setpoint.val]) ⦄ := by
    by_cases h : p.val < q.val
    · simp only [h, decide_true, ite_true, WP.spec_ok]
      exact .cons hsame1 (.cons hcd .nil)
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact .cons hcd (.cons hsame1 .nil)
  step with hcuts as ⟨a, ha⟩
  step with into_iter_spec as ⟨it, hit⟩
  rw [← hit] at ha
  have hwithin : Within m inspiredMax := by
    intro i
    have := hm.holds.bounds i
    constructor <;> rw [abs_le] <;> omega
  step with cuts_loop_spec m c hc hwithin p q t hp hp1 hq hq1 ht ht1 G x y it _ ha
    (by split_ifs <;> rfl) as ⟨now, at_, since, hsince, hrun⟩
  have hleg := hrun.on_leg
  have htime := hrun.in_time
  step as ⟨lo, hlo⟩
  step as ⟨b1, hb1⟩
  have hb1' : b1 = true := by rw [hb1, hlo]; simpa using hleg.1
  subst hb1'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step as ⟨hi, hhi⟩
  step as ⟨b2, hb2⟩
  have hb2' : b2 = true := by rw [hb2, hhi]; simpa using hleg.2
  subst hb2'
  simp only [ite_true]
  refine spec_ok_bind ?_
  step with minutes_sub_spec t since (by omega) (by omega) as ⟨n, hn⟩
  have hB : ((1 + 2 * ((if p.val < q.val then
          [DecoSpec.shallowCutFx c.setpoint.val, DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val]
        else
          [DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val, DecoSpec.shallowCutFx c.setpoint.val]).length : ℤ)) * inspiredMax) =
      5 * inspiredMax := by split_ifs <;> rfl
  have hwith := hrun.within
  rw [hB] at hwith
  step with loop_piece_spec now c hc (5 * inspiredMax) hwith (by omega) (by omega) at_ q n (by omega)
    (by omega) hq hq1 (by omega) (by omega) G (DecoSpec.realLeg x y t.val.toNat since.val.toNat) y
    as ⟨r, hr, hrin⟩
  have hn' : n.val.toNat = t.val.toNat - since.val.toNat := by omega
  rw [hn'] at hr
  have hv : now.variant = m.variant := by rw [hrun.rest]
  obtain ⟨es, he, hcns, hotu⟩ := hrun.clocks
  refine ⟨⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · simp only [hrun.nitrogen i]; rw [hr.nitrogen i, hv]
  · simp only [hrun.helium i]; rw [hr.helium i, hv]
  · simp only [he]; rw [runExposures_append, ← hcns]; exact hr.cns
  · simp only [he]; rw [runExposures_append, ← hotu]; exact hr.otu
  · rw [hr.rest, hrun.rest]
  · have := hrin i
    constructor
    · exact this.1.trans (by omega)
    · exact this.2.trans (by omega)

/-! ### The public calls -/

/-- The refresh of the reference completes a step. -/
theorem Loaded.refresh {m r : deco_core.model.DecoModel} {step : ℕ → Bool → ℤ → ℤ}
    {l : List DecoSpec.Exposure} (h : Loaded m r step l) (hm : ModelValid m)
    (hb : Bounded r.tissues) :
    deco_core.model.DecoModel.refresh_gradient_reference r ⦃ r' => Stepped m r' step l ⦄ := by
  have hrest := h.rest
  have he : r.environment = m.environment := by rw [hrest]
  have hv : r.variant = m.variant := by rw [hrest]
  have hf : r.gradient_factors = m.gradient_factors := by rw [hrest]
  have hg : r.gradient_reference = m.gradient_reference := by rw [hrest]
  step with refresh_spec r hb (hf ▸ hm.low) (hf ▸ hm.high) (he ▸ hm.environment.surface_pos)
    (he ▸ hm.environment.surface_max) as ⟨r', g, hr, href⟩
  subst hr
  rw [he, hv, hf, hg] at href
  exact ⟨h.nitrogen, h.helium, h.cns, h.otu, href, he, hv, hf⟩

/-- What a call that records `t` milliseconds may do, when `After` says what a model is
like after them. `Recorded` is this for a segment of a dive. -/
def Outcome (m : deco_core.model.DecoModel) (After : deco_core.model.DecoModel → Prop) (t : ℕ)
    (Refused : Prop) (outcome : core.result.Result Unit deco_core.error.Error)
    (r : deco_core.model.DecoModel) : Prop :=
  (outcome = .Ok () ∧ ¬ Refused ∧ ModelValid r ∧ ((t = 0 ∧ r = m) ∨ (0 < t ∧ After r))) ∨
    ((∃ e, outcome = .Err e) ∧ r = m ∧
      (Refused ∨ ∃ next, After next ∧ ¬ Holds next.tissues next.oxygen))

theorem Outcome.recorded {m r : deco_core.model.DecoModel} {s : DecoSpec.Segment}
    {After : deco_core.model.DecoModel → Prop} {Refused Refused' : Prop}
    {outcome : core.result.Result Unit deco_core.error.Error}
    (h : Outcome m After s.duration Refused outcome r) (hafter : ∀ r, After r → AfterSegment m r s)
    (hrefused : Refused ↔ Refused') : Recorded m s Refused' outcome r := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨h1, fun h => h2 (hrefused.mpr h), h3, h4.imp id fun h => ⟨h.1, hafter _ h.2⟩⟩
  · exact .inr ⟨h1, h2, h3.imp hrefused.mp fun ⟨n, h, h'⟩ => ⟨n, hafter _ h, h'⟩⟩

/-- `DecoModel::record_loop_pressure`: a stay on the loop at an absolute pressure. -/
theorem record_loop_pressure_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (t : deco_core.units.Minutes) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) (x : ℝ) :
    deco_core.model.DecoModel.record_loop_pressure m p t c ⦃ outcome r =>
      Outcome m (fun r => Stepped m r (fun h helium P => DecoSpec.loopHold c.setpoint.val
            c.diluent.o2.val c.diluent.he.val helium h P p.val t.val.toNat)
          [⟨DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val p.val, x, t.val.toNat⟩])
        t.val.toNat (¬ (0 < p.val ∧ p.val ≤ 2 ^ 44) ∨ t.val < 0) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.record_loop_pressure
  simp only [pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · simp only [hp, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inl (by simp))⟩
  simp only [hp, and_self, ite_true, result_branch_ok, bind_ok, nonnegative_eq]
  by_cases ht : 0 ≤ t.val
  swap
  · simp only [ht, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (by omega))⟩
  simp only [ht, ite_true, result_branch_ok, bind_ok, minutes_eq_zero]
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true, WP.spec_ok]
    exact .inl ⟨rfl, by simp, hm, .inl ⟨by simp, rfl⟩⟩
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step as ⟨b, hb⟩
  have hb' : b = true := by rw [hb, hz]; simp; omega
  subst hb'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step with loop_hold_spec m c hc hm p t (by omega) hp.2 x as ⟨r, hr, hrb⟩
  step with hr.refresh hm hrb as ⟨next, hafter⟩
  step with validate_spec as ⟨v, hv⟩
  rcases hv with ⟨hv, hholds⟩ | ⟨⟨e, hv⟩, hbad⟩
  · subst hv
    simp only [result_branch_ok, bind_ok, WP.spec_ok]
    exact .inl ⟨rfl, by simp; omega, hafter.valid hm hholds, .inr ⟨by omega, hafter⟩⟩
  · subst hv
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inr ⟨next, hafter, hbad⟩⟩

/-- `DecoModel::record_loop_transit_pressure`: a change of absolute pressure on the loop. -/
theorem record_loop_transit_pressure_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p q : deco_core.units.Bar) (t : deco_core.units.Minutes) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) (htop : t.val ≤ 2 ^ 50) (G : ℝ → ℝ) (x y : ℝ) :
    deco_core.model.DecoModel.record_loop_transit_pressure m p q t c ⦃ outcome r =>
      Outcome m (fun r => Stepped m r (fun h helium P => DecoSpec.loopRamp c.setpoint.val
            c.diluent.o2.val c.diluent.he.val helium h P p.val q.val t.val.toNat)
          (DecoSpec.loopLegExposures (DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val) G
            (DecoSpec.shallowCutFx c.setpoint.val)
            (DecoSpec.deepCutFx c.setpoint.val c.diluent.o2.val) p.val q.val x y t.val.toNat))
        t.val.toNat (¬ (0 < p.val ∧ p.val ≤ 2 ^ 44) ∨ ¬ (0 < q.val ∧ q.val ≤ 2 ^ 44) ∨ t.val < 0 ∨
          (t.val = 0 ∧ p.val ≠ q.val)) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.record_loop_transit_pressure
  simp only [pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · simp only [hp, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inl (by simp))⟩
  simp only [hp, and_self, ite_true, result_branch_ok, bind_ok]
  by_cases hq : 0 < q.val ∧ q.val ≤ 2 ^ 44
  swap
  · simp only [hq, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inl (by simp)))⟩
  simp only [hq, and_self, ite_true, result_branch_ok, bind_ok, nonnegative_eq]
  by_cases ht : 0 ≤ t.val
  swap
  · simp only [ht, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inl (by omega))))⟩
  simp only [ht, ite_true, result_branch_ok, bind_ok, minutes_eq_zero, bar_eq]
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true]
    by_cases hsame : p.val = q.val
    · simp only [hsame, decide_true, ite_true, WP.spec_ok]
      exact .inl ⟨rfl, by simp, hm, .inl ⟨by simp, rfl⟩⟩
    · simp only [hsame, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inr ⟨trivial, hsame⟩)))⟩
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step as ⟨b, hb⟩
  have hb' : b = true := by rw [hb, hz]; simp; omega
  subst hb'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step with loop_ramp_spec m c hc hm p q t (by omega) hp.2 (by omega) hq.2 ht htop G x y
    as ⟨r, hr, hrb⟩
  step with hr.refresh hm hrb as ⟨next, hafter⟩
  step with validate_spec as ⟨v, hv⟩
  rcases hv with ⟨hv, hholds⟩ | ⟨⟨e, hv⟩, hbad⟩
  · subst hv
    simp only [result_branch_ok, bind_ok, WP.spec_ok]
    exact .inl ⟨rfl, by simp; omega, hafter.valid hm hholds, .inr ⟨by omega, hafter⟩⟩
  · subst hv
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inr ⟨next, hafter, hbad⟩⟩

/-- `DecoModel::record_loop`: a stay at one depth on the loop. -/
theorem record_loop_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (t : deco_core.units.Minutes) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) :
    deco_core.model.DecoModel.record_loop m d t c ⦃ outcome r =>
      Recorded m (.loopStay d.val c.setpoint.val c.diluent.o2.val c.diluent.he.val t.val.toNat)
        (d.val < 0 ∨ t.val < 0 ∨ (t.val ≠ 0 ∧ ¬ Accepted m d)) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.record_loop
  simp only [nonnegative_eq, bind_ok]
  by_cases hd : 0 ≤ d.val
  swap
  · simp only [hd, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inl (by omega))⟩
  by_cases ht : 0 ≤ t.val
  swap
  · simp only [hd, ht, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inl (by omega)))⟩
  simp only [hd, ht, ite_true, result_branch_ok, bind_ok, minutes_eq_zero]
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true, WP.spec_ok]
    exact .inl ⟨rfl, by omega, hm, .inl ⟨by simp [DecoSpec.Segment.duration], rfl⟩⟩
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step with ambient_at_spec m.environment d hm.environment hd as ⟨P, hP, hP0⟩
  have hacc : Accepted m d ↔ 0 < P.val ∧ P.val ≤ 2 ^ 44 := by unfold Accepted; omega
  simp only [pressure_eq, bind_ok]
  by_cases ha : 0 < P.val ∧ P.val ≤ 2 ^ 44
  swap
  · simp only [ha, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr ⟨ht0, by rw [hacc]; exact ha⟩))⟩
  simp only [ha, and_self, ite_true, result_branch_ok, bind_ok]
  step as ⟨b, hb⟩
  have hb' : b = true := by rw [hb, hz]; simp; omega
  subst hb'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  replace hP : DecoSpec.ambientFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d.val = P.val := by omega
  refine WP.spec_mono (record_loop_pressure_spec m hm P t c hc
    (DecoSpec.loopPpo2 ((c.setpoint.val : ℝ) / 2 ^ 40)
      ((c.diluent.o2.val : ℝ) / 2 ^ 31) (DecoSpec.realAmbient m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d.val))) ?_
  rintro ⟨outcome, r⟩ h
  simp only [WP.uncurry'] at h ⊢
  refine Outcome.recorded (s := .loopStay _ _ _ _ _) h (fun r hr => ?_) ?_
  · rw [← hP] at hr; exact hr
  · rw [hacc]; constructor <;> intro h <;> omega

/-- `DecoModel::record_loop_transit`: a depth change on the loop. -/
theorem record_loop_transit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d₁ d₂ : deco_core.units.Meters) (t : deco_core.units.Minutes) (c : deco_core.ccr.Rebreather)
    (hc : LoopValid c) (htop : t.val ≤ 2 ^ 50) :
    deco_core.model.DecoModel.record_loop_transit m d₁ d₂ t c ⦃ outcome r =>
      Recorded m
        (.loopMove d₁.val d₂.val c.setpoint.val c.diluent.o2.val c.diluent.he.val t.val.toNat)
        (d₁.val < 0 ∨ d₂.val < 0 ∨ t.val < 0 ∨ (t.val = 0 ∧ d₁ ≠ d₂) ∨
          (t.val ≠ 0 ∧ ¬ (Accepted m d₁ ∧ Accepted m d₂))) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.record_loop_transit
  simp only [nonnegative_eq, bind_ok]
  by_cases hd₁ : 0 ≤ d₁.val
  swap
  · simp only [hd₁, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inl (by omega))⟩
  by_cases hd₂ : 0 ≤ d₂.val
  swap
  · simp only [hd₁, hd₂, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inl (by omega)))⟩
  by_cases ht : 0 ≤ t.val
  swap
  · simp only [hd₁, hd₂, ht, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inl (by omega))))⟩
  simp only [hd₁, hd₂, ht, ite_true, result_branch_ok, bind_ok, minutes_eq_zero,
    deco_core.units.Meters.Insts.CoreCmpPartialEqMeters.eq]
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true]
    by_cases hsame : d₁ = d₂
    · simp only [hsame, decide_true, ite_true, WP.spec_ok]
      refine .inl ⟨rfl, ?_, hm, .inl ⟨by simp [DecoSpec.Segment.duration], rfl⟩⟩
      simp; omega
    · simp only [hsame, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inr (.inl ⟨trivial, hsame⟩))))⟩
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step with ambient_at_spec m.environment d₁ hm.environment hd₁ as ⟨P, hP, hP0⟩
  step with ambient_at_spec m.environment d₂ hm.environment hd₂ as ⟨Q, hQ, hQ0⟩
  have hacc₁ : Accepted m d₁ ↔ 0 < P.val ∧ P.val ≤ 2 ^ 44 := by unfold Accepted; omega
  have hacc₂ : Accepted m d₂ ↔ 0 < Q.val ∧ Q.val ≤ 2 ^ 44 := by unfold Accepted; omega
  simp only [pressure_eq, bind_ok]
  by_cases ha : 0 < P.val ∧ P.val ≤ 2 ^ 44
  swap
  · simp only [ha, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl,
      .inl (.inr (.inr (.inr (.inr ⟨ht0, fun h => ha (hacc₁.mp h.1)⟩))))⟩
  simp only [ha, and_self, ite_true, result_branch_ok, bind_ok]
  by_cases hb : 0 < Q.val ∧ Q.val ≤ 2 ^ 44
  swap
  · simp only [hb, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl,
      .inl (.inr (.inr (.inr (.inr ⟨ht0, fun h => hb (hacc₂.mp h.2)⟩))))⟩
  simp only [hb, and_self, ite_true, result_branch_ok, bind_ok]
  step as ⟨b, hb₀⟩
  have hb' : b = true := by rw [hb₀, hz]; simp; omega
  subst hb'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  replace hP : DecoSpec.ambientFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d₁.val = P.val := by omega
  replace hQ : DecoSpec.ambientFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d₂.val = Q.val := by omega
  refine WP.spec_mono (record_loop_transit_pressure_spec m hm P Q t c hc htop
    (DecoSpec.loopPpo2 ((c.setpoint.val : ℝ) / 2 ^ 40) ((c.diluent.o2.val : ℝ) / 2 ^ 31))
    (DecoSpec.realAmbient m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d₁.val)
    (DecoSpec.realAmbient m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d₂.val)) ?_
  rintro ⟨outcome, r⟩ h
  simp only [WP.uncurry'] at h ⊢
  refine Outcome.recorded (s := .loopMove _ _ _ _ _ _) h (fun r hr => ?_) ?_
  · rw [← hP, ← hQ] at hr; exact hr
  · rw [hacc₁, hacc₂]
    simp only [ht0, false_and, false_or, or_false, ne_eq, not_false_eq_true, true_and]
    constructor <;> intro h <;> omega

/-! ### A whole dive -/

/-- `r` is `m` after the segments of a dive, one call at a time. -/
inductive AfterDive : deco_core.model.DecoModel → List DecoSpec.Segment →
    deco_core.model.DecoModel → Prop
  | nil (m) : AfterDive m [] m
  | cons {m next r s rest} : AfterSegment m next s → AfterDive next rest r →
      AfterDive m (s :: rest) r

/-- A dive on any mix of open circuit and the loop: the 32 tensions and both clocks
are what `DecoSpec` computes for the whole list of segments, which is what its error
bounds are about. -/
theorem AfterDive.computed {m r : deco_core.model.DecoModel} {dive : List DecoSpec.Segment}
    (h : AfterDive m dive r) :
    (∀ i, (entryAt r.tissues.n2 i).val =
      DecoSpec.runDive (DecoSpec.segmentFx m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat ((nitrogenFigures m.variant).millis i) false) dive
        (entryAt m.tissues.n2 i).val) ∧
    (∀ i, (entryAt r.tissues.he i).val =
      DecoSpec.runDive (DecoSpec.segmentFx m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat ((heliumFigures m.variant).millis i) true) dive
        (entryAt m.tissues.he i).val) ∧
    r.oxygen.cns_fraction.val = DecoSpec.runExposures (fun s => DecoSpec.cnsStepFx s.stored s.t)
      (dive.flatMap (DecoSpec.segmentExposures m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat)) m.oxygen.cns_fraction.val ∧
    r.oxygen.otu.val = DecoSpec.runExposures (fun s => DecoSpec.otuStepFx s.stored s.t)
      (dive.flatMap (DecoSpec.segmentExposures m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat)) m.oxygen.otu.val := by
  induction h with
  | nil m => exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  | cons hs _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [hs.environment, hs.variant] at h1 h2
    rw [hs.environment] at h3 h4
    refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
    · rw [h1 i, hs.nitrogen i]; rfl
    · rw [h2 i, hs.helium i]; rfl
    · rw [h3, hs.cns, List.flatMap_cons, runExposures_append]
    · rw [h4, hs.otu, List.flatMap_cons, runExposures_append]

end DecoLink
