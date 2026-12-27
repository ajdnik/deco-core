import DecoModel.Verification.Gases

/-!
# The planner's travel

The half of `AscentPlanner::step` that goes up: a leg planned and taken on open
circuit (`travel`) or a loop (`travel_loop`), and what the planner does where the leg
ends. It surfaces, starts to look for a stop, holds the time of a gas switch, or
travels on.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

theorem minutes_add_top_spec (x y : deco_core.units.Minutes) (h : 0 ≤ y.val) :
    deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add x y ⦃ r =>
      r.val = min (x.val + y.val) (2 ^ 63 - 1) ⦄ := by
  unfold deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add
  step with i64_saturating_add_top_spec x y h as ⟨r, hr⟩
  exact hr

/-! ### Stop depths -/

/-- A depth stops are made at: a multiple of the stop interval, or the last stop. -/
def OnStop (c : deco_core.plan.AscentConfig) (depth : ℤ) : Prop :=
  c.stop_interval.val ∣ depth ∨ depth = c.last_stop.val

theorem nextStopFx_onStop (c : deco_core.plan.AscentConfig) (ceil : ℤ)
    (h : nextStopFx ceil c.stop_interval.val < 2 ^ 63 - 1) :
    OnStop c (nextStopFx ceil c.stop_interval.val) := by
  unfold nextStopFx at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with hc
  · rw [min_eq_left (by omega)]
    exact .inl (dvd_add (Dvd.intro_left _ rfl) dvd_rfl)
  · exact .inl (Dvd.intro_left _ rfl)

theorem lastBefore_keeps {P : ℤ → Prop} (changes : ℤ → Prop) (depth : ℤ) (l : List ℤ) :
    ∀ e, (∀ b ∈ l, b < depth → P b) → (e < depth → P e) →
      lastBefore changes depth l e < depth → P (lastBefore changes depth l e) := by
  induction l with
  | nil => intro e _ he h; exact he h
  | cons x l ih =>
    intro e hl he
    rw [lastBefore_cons]
    refine ih _ (fun b hb => hl b (List.mem_cons_of_mem _ hb)) ?_
    by_cases hx : e < x ∧ x < depth ∧ changes x
    · rw [lastBefore_takes hx]; exact hl x (List.mem_cons_self ..)
    · rw [lastBefore_skips hx]; exact he

theorem rateEnd_onStop (c : deco_core.plan.AscentConfig) (depth finish : ℤ) (hd : depth ≤ 2 ^ 34)
    (hf : finish < depth → OnStop c finish) (h : rateEnd c depth finish < depth) :
    OnStop c (rateEnd c depth finish) := by
  refine lastBefore_keeps _ depth _ finish ?_ hf h
  intro b hb hlt
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hb
    exact nextStopFx_onStop c _ (by omega)
  · exact .inr (List.mem_singleton.mp hb)

theorem legEndFx_onStop (c : deco_core.plan.AscentConfig)
    (e : deco_core.environment.Environment) (gases : List deco_core.gas.Gas)
    (g : deco_core.gas.Gas) (depth target : ℤ) (hd : depth ≤ 2 ^ 34)
    (ht : target < depth → OnStop c target) (h : legEndFx c e gases g depth target < depth) :
    OnStop c (legEndFx c e gases g depth target) := by
  refine rateEnd_onStop c depth _ hd (fun h => ?_) h
  refine lastBefore_keeps _ depth _ target ?_ ht h
  intro b hb hlt
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hb
    split_ifs at hx
    · cases hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl (Dvd.intro_left _ rfl)
      · rw [List.mem_singleton.mp hx] at hlt ⊢
        exact nextStopFx_onStop c _ (by unfold hypoxicFx at hlt; omega)
  · exact .inr (List.mem_singleton.mp hb)

/-! ### A leg -/

/-- A leg up, whatever is breathed on it: where it ends, how long it takes, and
the model after it. A leg that goes up ends no shallower than the ceiling is there,
and at a stop depth. `segment` is the leg as a segment of a dive, from its end and its time. -/
structure LegTaken (p : deco_core.plan.AscentPlanner) (segment : ℤ → ℕ → DecoSpec.Segment)
    (finish : deco_core.units.Meters) (t : deco_core.units.Minutes)
    (after : deco_core.model.DecoModel) : Prop where
  up : finish.val ≤ p.depth.val
  below_ceiling : targetFx (ceilingOf p.probe) p.config.stop_interval.val p.config.last_stop.val
    p.depth.val ≤ finish.val
  below_surface : 0 ≤ finish.val
  time : t.val = timeForFx (p.depth.val - finish.val) (rateAt p.config p.depth.val).val
  model : (finish.val = p.depth.val ∧ after = p.probe) ∨ (finish.val < p.depth.val ∧
    AfterSegment p.probe after (segment finish.val t.val.toNat))
  valid : ModelValid after
  arrival : finish.val < p.depth.val → ceilingOf after ≤ finish.val
  stop : finish.val < p.depth.val → OnStop p.config finish.val

theorem ceiling_after_transit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d₁ d₂ : deco_core.units.Meters) (t : deco_core.units.Minutes) (g : deco_core.gas.Gas)
    (hg : GasValid g) (htop : t.val ≤ 2 ^ 50) :
    deco_core.model.DecoModel.ceiling_after_transit m d₁ d₂ t g ⦃ r =>
      (∃ c after, r = .Ok c ∧ deco_core.model.DecoModel.record_transit m d₁ d₂ t g = ok (.Ok (), after) ∧
        c.val = ceilingOf after) ∨ ∃ e, r = .Err e ⦄ := by
  unfold deco_core.model.DecoModel.ceiling_after_transit
  obtain ⟨⟨outcome, next⟩, heq, h⟩ := WP.spec_imp_exists (record_transit_spec m hm d₁ d₂ t g hg htop)
  simp only [heq, bind_ok, uncurry_apply_pair]
  rcases h with ⟨ho, -, hv, -⟩ | ⟨⟨e, ho⟩, -, -⟩
  · subst ho
    simp only [result_branch_ok, bind_ok]
    step with ceiling_depth_spec next hv as ⟨c, hc⟩
    exact .inl ⟨c, next, rfl, rfl, hc⟩
  · subst ho
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨e, rfl⟩

theorem ceiling_after_loop_transit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d₁ d₂ : deco_core.units.Meters) (t : deco_core.units.Minutes) (l : deco_core.ccr.Rebreather)
    (hl : LoopValid l) (htop : t.val ≤ 2 ^ 50) :
    deco_core.model.DecoModel.ceiling_after_loop_transit m d₁ d₂ t l ⦃ r =>
      (∃ c after, r = .Ok c ∧ deco_core.model.DecoModel.record_loop_transit m d₁ d₂ t l = ok (.Ok (), after) ∧
        c.val = ceilingOf after) ∨ ∃ e, r = .Err e ⦄ := by
  unfold deco_core.model.DecoModel.ceiling_after_loop_transit
  obtain ⟨⟨outcome, next⟩, heq, h⟩ := WP.spec_imp_exists (record_loop_transit_spec m hm d₁ d₂ t l hl htop)
  simp only [heq, bind_ok, uncurry_apply_pair]
  rcases h with ⟨ho, -, hv, -⟩ | ⟨⟨e, ho⟩, -, -⟩
  · subst ho
    simp only [result_branch_ok, bind_ok]
    step with ceiling_depth_spec next hv as ⟨c, hc⟩
    exact .inl ⟨c, next, rfl, rfl, hc⟩
  · subst ho
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨e, rfl⟩

theorem error_blanket {T : Type} (e : deco_core.error.PlanError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual T
      (core.convert.From.Blanket deco_core.error.PlanError) (.Err e) = ok (.Err e) :=
  result_from_residual e

theorem refinements : deco_core.plan.LEG_REFINEMENTS.val = 64 := by
  simp [deco_core.plan.LEG_REFINEMENTS]

theorem targetFx_range (c i l d : ℤ) (hi : 0 < i) (hl : 0 < l) (hd : 0 ≤ d) :
    0 ≤ targetFx c i l d ∧ targetFx c i l d ≤ d := by
  obtain ⟨h1, h2, h3⟩ := grid_above (max c 0) i (by omega) hi
  unfold targetFx stopFx nextStopFx
  simp only
  generalize max c 0 / i * i = a at h1 h2 h3 ⊢
  split_ifs <;> omega

/-- A target above the diver is a stop depth. -/
theorem targetFx_onStop (c : deco_core.plan.AscentConfig) (ceil d : ℤ)
    (hd : d ≤ 2 ^ 34) (h : targetFx ceil c.stop_interval.val c.last_stop.val d < d) :
    OnStop c (targetFx ceil c.stop_interval.val c.last_stop.val d) := by
  have hmin : targetFx ceil c.stop_interval.val c.last_stop.val d =
      stopFx ceil c.stop_interval.val c.last_stop.val := by
    unfold targetFx at h ⊢; omega
  rw [hmin] at h ⊢
  unfold stopFx at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢
  · exact .inr rfl
  · exact nextStopFx_onStop c ceil (by omega)

/-- A target above the diver is no shallower than the ceiling it came from. -/
theorem targetFx_deep (c i l d : ℤ) (hi : 0 < i) (hl : 0 < l) (hc : c ≤ 2 ^ 63 - 1)
    (h : targetFx c i l d < d) : c ≤ targetFx c i l d := by
  obtain ⟨h1, h2, h3⟩ := grid_above (max c 0) i (by omega) hi
  unfold targetFx stopFx nextStopFx at h ⊢
  simp only at h ⊢
  generalize max c 0 / i * i = a at h h1 h2 h3 ⊢
  split_ifs at h ⊢ <;> omega

/-- `settle_leg`: a leg ends no shallower than asked, and no shallower than the ceiling on
arrival, or there is an error. -/
theorem settle_leg_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d finish : deco_core.units.Meters) (g : deco_core.gas.Gas) (hg : GasValid g)
    (c : deco_core.plan.AscentConfig) (hc : ConfigValid c) (h0 : 0 ≤ finish.val)
    (h1 : finish.val ≤ d.val) (hd1 : d.val ≤ 2 ^ 34)
    (hstop : finish.val < d.val → OnStop c finish.val) :
    deco_core.plan.settle_leg m d finish g c ⦃ r =>
      (∃ stop t, r = .Ok (stop, t) ∧ finish.val ≤ stop.val ∧ stop.val ≤ d.val ∧
        t.val = timeForFx (d.val - stop.val) (rateAt c d.val).val ∧
        (stop.val < d.val → ∀ after,
          deco_core.model.DecoModel.record_transit m d stop t g = ok (.Ok (), after) →
          ceilingOf after ≤ stop.val) ∧ (stop.val < d.val → OnStop c stop.val)) ∨ ∃ e, r = .Err e ⦄ := by
  unfold deco_core.plan.settle_leg
  step with ascent_rate_at_spec c hc d as ⟨rate, hrate⟩
  have hpos : 0 < rate.val := by rw [hrate]; exact rateAt_pos c hc _
  have h64 := refinements
  unfold deco_core.plan.settle_leg_loop
  apply loop.spec_decr_nat (fun z => 64 - z.1.start.val)
    (fun z => z.1.«end» = deco_core.plan.LEG_REFINEMENTS ∧ z.1.start.val ≤ 64 ∧
      finish.val ≤ z.2.val ∧ z.2.val ≤ d.val ∧ (z.2.val < d.val → OnStop c z.2.val))
  · rintro ⟨⟨s, e'⟩, to1⟩ ⟨he', hs, h2, h3, h4⟩
    simp only at he' hs h2 h3 h4 ⊢
    subst he'
    unfold deco_core.plan.settle_leg_loop.body
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hend, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
    subst ho hit
    simp only
    step with meters_sub_spec d to1 (by omega) (by omega) as ⟨span, hspan⟩
    step with time_for_spec span rate hpos (by omega) as ⟨t, ht⟩
    have htop := (timeForFx_range span.val rate.val hpos (by omega)).2.1
    step with ceiling_after_transit_spec m hm d to1 t g hg (by omega) as ⟨r2, hr2⟩
    rcases hr2 with ⟨c2, after, hr2, hrec, hc2⟩ | ⟨x, hr2⟩
    swap
    · subst hr2
      simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
    subst hr2
    simp only [result_branch_ok, bind_ok]
    step with next_target_spec c2 d c hc.interval hc.last (by omega)
      as ⟨deeper, hdv, _hd0, hd2⟩
    simp only [meters_le_eq, bind_ok]
    by_cases hdeep : deeper.val ≤ to1.val
    · simp only [meters_ge_eq, bind_ok, hdeep, h2, decide_true, massert, ite_true, WP.spec_ok]
      refine .inl ⟨to1, t, rfl, h2, h3, by rw [ht, hspan, hrate], ?_, h4⟩
      intro hup after' hrec'
      rw [hrec] at hrec'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (RustM.ok_injective hrec')
      rw [hc2] at hdv
      have hmax : c2.val ≤ 2 ^ 63 - 1 := by scalar_tac
      have hdeepest := targetFx_deep (ceilingOf after) _ _ _ hc.interval hc.last (hc2 ▸ hmax)
        (hdv ▸ hdeep.trans_lt hup)
      exact hdeepest.trans (hdv ▸ hdeep)
    · simp only [hdeep, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      refine ⟨by trivial, by omega, by omega, hd2, fun h => ?_, by omega⟩
      rw [hdv] at h ⊢
      exact targetFx_onStop c _ _ hd1 h
  · exact ⟨rfl, by simp, le_rfl, h1, hstop⟩

/-- `settle_loop_leg`: a leg ends no shallower than asked, and no shallower than the ceiling on
arrival, or there is an error. -/
theorem settle_loop_leg_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d finish : deco_core.units.Meters) (l : deco_core.ccr.Rebreather) (hl : LoopValid l)
    (c : deco_core.plan.AscentConfig) (hc : ConfigValid c) (h0 : 0 ≤ finish.val)
    (h1 : finish.val ≤ d.val) (hd1 : d.val ≤ 2 ^ 34)
    (hstop : finish.val < d.val → OnStop c finish.val) :
    deco_core.plan.settle_loop_leg m d finish l c ⦃ r =>
      (∃ stop t, r = .Ok (stop, t) ∧ finish.val ≤ stop.val ∧ stop.val ≤ d.val ∧
        t.val = timeForFx (d.val - stop.val) (rateAt c d.val).val ∧
        (stop.val < d.val → ∀ after,
          deco_core.model.DecoModel.record_loop_transit m d stop t l = ok (.Ok (), after) →
          ceilingOf after ≤ stop.val) ∧ (stop.val < d.val → OnStop c stop.val)) ∨ ∃ e, r = .Err e ⦄ := by
  unfold deco_core.plan.settle_loop_leg
  step with ascent_rate_at_spec c hc d as ⟨rate, hrate⟩
  have hpos : 0 < rate.val := by rw [hrate]; exact rateAt_pos c hc _
  have h64 := refinements
  unfold deco_core.plan.settle_loop_leg_loop
  apply loop.spec_decr_nat (fun z => 64 - z.1.start.val)
    (fun z => z.1.«end» = deco_core.plan.LEG_REFINEMENTS ∧ z.1.start.val ≤ 64 ∧
      finish.val ≤ z.2.val ∧ z.2.val ≤ d.val ∧ (z.2.val < d.val → OnStop c z.2.val))
  · rintro ⟨⟨s, e'⟩, to1⟩ ⟨he', hs, h2, h3, h4⟩
    simp only at he' hs h2 h3 h4 ⊢
    subst he'
    unfold deco_core.plan.settle_loop_leg_loop.body
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hend, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
    subst ho hit
    simp only
    step with meters_sub_spec d to1 (by omega) (by omega) as ⟨span, hspan⟩
    step with time_for_spec span rate hpos (by omega) as ⟨t, ht⟩
    have htop := (timeForFx_range span.val rate.val hpos (by omega)).2.1
    step with ceiling_after_loop_transit_spec m hm d to1 t l hl (by omega) as ⟨r2, hr2⟩
    rcases hr2 with ⟨c2, after, hr2, hrec, hc2⟩ | ⟨x, hr2⟩
    swap
    · subst hr2
      simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
    subst hr2
    simp only [result_branch_ok, bind_ok]
    step with next_target_spec c2 d c hc.interval hc.last (by omega)
      as ⟨deeper, hdv, _hd0, hd2⟩
    simp only [meters_le_eq, bind_ok]
    by_cases hdeep : deeper.val ≤ to1.val
    · simp only [meters_ge_eq, bind_ok, hdeep, h2, decide_true, massert, ite_true, WP.spec_ok]
      refine .inl ⟨to1, t, rfl, h2, h3, by rw [ht, hspan, hrate], ?_, h4⟩
      intro hup after' hrec'
      rw [hrec] at hrec'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (RustM.ok_injective hrec')
      rw [hc2] at hdv
      have hmax : c2.val ≤ 2 ^ 63 - 1 := by scalar_tac
      have hdeepest := targetFx_deep (ceilingOf after) _ _ _ hc.interval hc.last (hc2 ▸ hmax)
        (hdv ▸ hdeep.trans_lt hup)
      exact hdeepest.trans (hdv ▸ hdeep)
    · simp only [hdeep, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      refine ⟨by trivial, by omega, by omega, hd2, fun h => ?_, by omega⟩
      rw [hdv] at h ⊢
      exact targetFx_onStop c _ _ hd1 h
  · exact ⟨rfl, by simp, le_rfl, h1, hstop⟩

/-- What a planned leg is. The gas is the best one here for a diver the ceiling holds,
and otherwise the best one for this depth and the next stop up. -/
def LegPlanned (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (leg : deco_core.plan.Leg) : Prop :=
  let c := p.config
  let target := targetFx (ceilingOf p.probe) c.stop_interval.val c.last_stop.val p.depth.val
  target ≤ leg.to.val ∧ leg.to.val ≤ p.depth.val ∧
    leg.duration.val = timeForFx (p.depth.val - leg.to.val) (rateAt c p.depth.val).val ∧
    ((target = p.depth.val ∧ bestGas c p.probe.environment gases p.depth.val p.depth.val = some leg.gas) ∨
      (target < p.depth.val ∧ legEndFx c p.probe.environment gases leg.gas p.depth.val target ≤ leg.to.val ∧
        bestGas c p.probe.environment gases p.depth.val
          (nextUpFx c.stop_interval.val c.last_stop.val p.depth.val) = some leg.gas))

/-- `plan_leg`: a leg as `LegPlanned` says, whose end is no shallower than the ceiling on
arrival. -/
theorem plan_leg_spec (p : deco_core.plan.AscentPlanner) (hm : ModelValid p.probe)
    (hc : ConfigValid p.config) (hd : 0 ≤ p.depth.val) (hd1 : p.depth.val ≤ 2 ^ 34)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g) :
    deco_core.plan.plan_leg p.probe gases p.depth p.config p.probe.environment ⦃ r =>
      (∃ leg, r = .Ok leg ∧ LegPlanned p gases.val leg ∧ (leg.to.val < p.depth.val → ∀ after,
        deco_core.model.DecoModel.record_transit p.probe p.depth leg.to leg.duration leg.gas =
          ok (.Ok (), after) → ceilingOf after ≤ leg.to.val) ∧
        (leg.to.val < p.depth.val → OnStop p.config leg.to.val)) ∨ ∃ e, r = .Err e ⦄ := by
  have he := hm.environment
  unfold deco_core.plan.plan_leg LegPlanned
  step with ceiling_depth_spec p.probe hm as ⟨ceil, hceil⟩
  step with next_target_spec ceil p.depth p.config hc.interval hc.last hd as ⟨target, ht, ht0, ht1⟩
  simp only [meters_ge_eq, bind_ok]
  rw [hceil] at ht
  simp only [← ht]
  by_cases h : p.depth.val ≤ target.val
  · simp only [h, decide_true, ite_true]
    step with usable_gas_spec p.config hc p.probe.environment he gases hg p.depth p.depth hd
      as ⟨r, hr⟩
    cases r with
    | Err x =>
      simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
      exact .inr ⟨x, rfl⟩
    | Ok g =>
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      have hzero : deco_core.units.Minutes.ZERO.val =
          timeForFx (p.depth.val - p.depth.val) (rateAt p.config p.depth.val).val := by
        simp only [sub_self, timeForFx, le_refl, ite_true]
        exact minutes_zero
      exact .inl ⟨_, rfl, ht1, le_rfl, hzero, .inl ⟨by omega, chooseFx_ok hr.symm⟩,
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  simp only [h, decide_false, Bool.false_eq_true, ite_false]
  step with travel_gas_spec p.config hc p.probe.environment he gases hg p.depth (by omega)
    as ⟨r, hr⟩
  cases r with
  | Err x =>
    simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
    exact .inr ⟨x, rfl⟩
  | Ok g =>
  simp only [result_branch_ok, bind_ok]
  have hbest := chooseFx_ok hr.symm
  have hgv : GasValid g := hg g (bestGas_spec hbest).1
  step with leg_end_spec p.config hc p.probe.environment he gases hg g p.depth target ht0 ht1
    as ⟨to0, hto, hto1, hto2⟩
  have hton : OnStop p.config target.val := by
    rw [ht] at h ⊢; exact targetFx_onStop p.config _ _ hd1 (not_le.mp h)
  step with settle_leg_spec p.probe hm p.depth to0 g hgv p.config hc (by omega) hto2 hd1
    (fun h => by rw [hto] at h ⊢; exact legEndFx_onStop p.config _ _ _ _ _ hd1 (fun _ => hton) h) as ⟨r1, hr1⟩
  rcases hr1 with ⟨to1, t, hr1, h1, h2, h3, h4, h5⟩ | ⟨x, hr1⟩
  swap
  · subst hr1
    simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
    exact .inr ⟨x, rfl⟩
  subst hr1
  have hlo : target.val ≤ to1.val := by omega
  simp only [result_branch_ok, uncurry_apply_pair, meters_le_eq, bind_ok, hlo, h2, decide_true,
    massert, ite_true, WP.spec_ok]
  exact .inl ⟨_, rfl, hlo, h2, h3, .inr ⟨by omega, by rw [← hto]; exact h1, hbest⟩, h4, h5⟩

/-! ### Travelling -/

/-- What every planner is between two calls: its model and settings are valid, the
diver is no deeper than 17 km, far past the 16 bar the model accepts, and a stop that
is being searched for is a valid search on something that may be breathed. -/
structure PlannerValid (p : deco_core.plan.AscentPlanner) : Prop where
  probe : ModelValid p.probe
  config : ConfigValid p.config
  below_surface : 0 ≤ p.depth.val
  depth : p.depth.val ≤ 2 ^ 34
  stop_time : 0 ≤ p.stop_time.val
  travel_time : 0 ≤ p.travel_time.val
  loop : ∀ l, p.ccr = some l → LoopValid l
  hold : ∀ breath nextUp floor search, p.phase = .Hold breath nextUp floor search →
    BreathValid breath ∧ floor.val ≤ 20160 ∧ SearchValid search p.config.max_stop_minutes.val

/-- The planner after a leg. -/
def arrivedAt (p : deco_core.plan.AscentPlanner) (finish : deco_core.units.Meters)
    (time : deco_core.units.Minutes) (after : deco_core.model.DecoModel)
    (phase : deco_core.plan.Phase) : deco_core.plan.AscentPlanner :=
  { p with probe := after, depth := finish, travel_time := time, phase := phase }

/-- The planner has surfaced: no ceiling is left, and the totals are what it kept. -/
def SurfacedAt (p : deco_core.plan.AscentPlanner) (finish : deco_core.units.Meters)
    (time : deco_core.units.Minutes) (after : deco_core.model.DecoModel)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  finish.val = 0 ∧ ceilingPressureOf after ≤ after.environment.surface_pressure.val ∧
    ∃ totals, outcome = .Ok (.Surfaced totals) ∧ p' = arrivedAt p finish time after (.Surfaced totals) ∧
      totals.time_to_surface.val = min (p.stop_time.val + time.val) (2 ^ 63 - 1) ∧
      totals.stop_time = p.stop_time ∧ totals.started_above_ceiling = p.started_above_ceiling

/-- The gas or gases of a stop on open circuit: the best gas there, and the break gas if
breaks are due. -/
def StopBreath (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas) (depth : ℤ)
    (g : deco_core.gas.Gas) (breath : deco_core.model.Breath) : Prop :=
  match breakGasFx p.config p.probe.environment gases depth g with
  | none => breath = .Open g
  | some b => ∃ on off, breath = .Broken g { on := on, off := off, gas := b } ∧
      on.val = 60000 * p.config.break_on_minutes.val ∧
      off.val = 60000 * p.config.break_off_minutes.val

theorem StopBreath.valid {p : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {depth : ℤ} {g : deco_core.gas.Gas} {breath : deco_core.model.Breath} (hc : ConfigValid p.config)
    (hg : ∀ g ∈ gases, GasValid g) (h : g ∈ gases) (hs : StopBreath p gases depth g breath) :
    BreathValid breath := by
  unfold StopBreath at hs
  cases hb : breakGasFx p.config p.probe.environment gases depth g with
  | none => rw [hb] at hs; subst hs; exact hg g h
  | some b =>
    rw [hb] at hs
    obtain ⟨on, off, hs, h1, h2⟩ := hs
    subst hs
    unfold breakGasFx at hb
    split_ifs at hb with hnone
    have hon : p.config.break_on_minutes.val ≠ 0 := fun h => hnone (.inl h)
    have hoff : p.config.break_off_minutes.val ≠ 0 := fun h => hon (hc.breaks.mpr h)
    rcases leaner_mem _ _ _ _ _ _ _ hb with h' | h'
    · cases h'
    · exact ⟨hg g h, hg b h'.1, by simp only; omega, by simp only; omega⟩

/-- What one step of travel does with the leg planned for it, when it gives no error. -/
def TravelledOn (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (leg : deco_core.plan.Leg)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  ∃ after time, LegPlanned p gases leg ∧
    LegTaken p (fun finish t => .move p.depth.val finish leg.gas.o2.val leg.gas.he.val t)
      leg.to leg.duration after ∧
    time.val = min (p.travel_time.val + leg.duration.val) (2 ^ 63 - 1) ∧
    (SurfacedAt p leg.to time after outcome p' ∨
      (0 < leg.to.val ∧ ∃ g breath nextUp floor,
        bestGas p.config p.probe.environment gases leg.to.val leg.to.val = some g ∧
        StopBreath p gases leg.to.val g breath ∧
        nextUp.val = nextUpFx p.config.stop_interval.val p.config.last_stop.val leg.to.val ∧
        floor = (if leg.gas = g then 0#u32 else p.config.gas_switch_minutes) ∧
        ((nextUp.val < ceilingOf after ∧ outcome = .Ok .Working ∧ ∃ search,
            searchOf search = DecoSpec.HoldSearch.init ∧
            p' = arrivedAt p leg.to time after (.Hold breath nextUp floor search)) ∨
          (ceilingOf after ≤ nextUp.val ∧ leg.to.val < p.depth.val ∧ floor.val = 0 ∧
            outcome = .Ok .Working ∧ p' = arrivedAt p leg.to time after .Travel) ∨
          (ceilingOf after ≤ nextUp.val ∧ leg.to.val < p.depth.val ∧ 0 < floor.val ∧
            Settled (arrivedAt p leg.to time after .Travel) breath floor.val outcome p'))))

/-- What one step of travel does on open circuit, when it gives no error. -/
def Travelled (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  ∃ leg, TravelledOn p gases leg outcome p'

theorem in_decompression_spec (m : deco_core.model.DecoModel) (hm : ModelValid m) :
    deco_core.model.DecoModel.in_decompression m ⦃ r =>
      r = decide (m.environment.surface_pressure.val < ceilingPressureOf m) ⦄ := by
  unfold deco_core.model.DecoModel.in_decompression
  step with ceiling_spec m hm as ⟨c, hc⟩
  simp only [deco_core.environment.Environment.impl.surface_pressure, bind_ok, bar_gt_eq, WP.spec_ok]
  rw [hc]; rfl

theorem totals_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (s t : deco_core.units.Minutes) (ht : 0 ≤ t.val) (above : Bool) :
    deco_core.plan.totals m s t above ⦃ r =>
      (∃ totals, r = .Ok totals ∧ ceilingPressureOf m ≤ m.environment.surface_pressure.val ∧
        totals.time_to_surface.val = min (s.val + t.val) (2 ^ 63 - 1) ∧ totals.stop_time = s ∧
        totals.started_above_ceiling = above) ∨ r = .Err .NoProgress ⦄ := by
  have hs : s.val < 2 ^ 63 := by scalar_tac
  unfold deco_core.plan.totals
  step with in_decompression_spec m hm as ⟨b, hb⟩
  by_cases h : m.environment.surface_pressure.val < ceilingPressureOf m
  · simp only [hb, h, decide_true, ite_true, WP.spec_ok]
    exact .inr (by trivial)
  simp only [hb, h, decide_false, Bool.false_eq_true, ite_false]
  unfold deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add
  step with i64_saturating_add_top_spec s t ht as ⟨total, htotal⟩
  step as ⟨b1, hb1⟩
  have : b1 = true := by rw [hb1]; simp; omega
  simp only [this, massert, ite_true, bind_ok, WP.spec_ok]
  exact .inl ⟨_, rfl, by omega, htotal, rfl, rfl⟩

/-- A segment that a call recorded is a leg taken. -/
theorem LegTaken.of_recorded {p : deco_core.plan.AscentPlanner}
    {segment : ℤ → ℕ → DecoSpec.Segment} (hseg : ∀ f t, (segment f t).duration = t)
    {finish : deco_core.units.Meters} {t : deco_core.units.Minutes}
    {after : deco_core.model.DecoModel} {Refused : Prop}
    {outcome : core.result.Result Unit deco_core.error.Error}
    (hc : ConfigValid p.config) (hd : p.depth.val ≤ 2 ^ 34) (h0 : 0 ≤ finish.val)
    (h1 : finish.val ≤ p.depth.val) (h2 : targetFx (ceilingOf p.probe) p.config.stop_interval.val
      p.config.last_stop.val p.depth.val ≤ finish.val)
    (ht : t.val = timeForFx (p.depth.val - finish.val) (rateAt p.config p.depth.val).val)
    (h : Recorded p.probe (segment finish.val t.val.toNat) Refused outcome after)
    (harr : outcome = .Ok () → finish.val < p.depth.val → ceilingOf after ≤ finish.val)
    (hstop : finish.val < p.depth.val → OnStop p.config finish.val) :
    (outcome = .Ok () ∧ LegTaken p segment finish t after) ∨ ∃ e, outcome = .Err e := by
  obtain ⟨hr0, -, hr1⟩ := timeForFx_range (p.depth.val - finish.val)
    (rateAt p.config p.depth.val).val (rateAt_pos p.config hc _) (by omega)
  rcases h with ⟨ho, -, hv, hmodel⟩ | ⟨he, -, -⟩
  · refine .inl ⟨ho, h1, h2, h0, ht, ?_, hv, harr ho, hstop⟩
    rw [hseg] at hmodel
    rcases hmodel with ⟨hz, ha⟩ | ⟨hpos, ha⟩
    · exact .inl ⟨by omega, ha⟩
    · exact .inr ⟨by omega, ha⟩
  · exact .inr he

theorem check_progress_eq (a b : deco_core.units.Meters) :
    deco_core.plan.check_progress a b =
      ok (if b.val < a.val then .Ok () else .Err .NoProgress) := by
  unfold deco_core.plan.check_progress
  simp only [meters_lt_eq, bind_ok]
  by_cases h : b.val < a.val <;> simp [h]

theorem switch_hold_eq (c : deco_core.plan.AscentConfig) (a b : deco_core.gas.Gas) :
    deco_core.plan.AscentConfig.switch_hold c a b =
      ok (if a = b then 0#u32 else c.gas_switch_minutes) := by
  unfold deco_core.plan.AscentConfig.switch_hold
  simp only [gas_eq, bind_ok]
  by_cases h : a = b <;> simp [h]

theorem afterSegment_environment {p : deco_core.plan.AscentPlanner}
    {segment : ℤ → ℕ → DecoSpec.Segment} {finish : deco_core.units.Meters}
    {t : deco_core.units.Minutes} {after : deco_core.model.DecoModel}
    (h : LegTaken p segment finish t after) : after.environment = p.probe.environment := by
  rcases h.model with ⟨-, h⟩ | ⟨-, h⟩
  · rw [h]
  · exact h.environment

/-- `AscentPlanner::travel`: `plan_leg`'s leg up and what the planner does at its end, or
an error. -/
theorem travel_leg_spec (p : deco_core.plan.AscentPlanner) (hp : PlannerValid p)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g) :
    deco_core.plan.AscentPlanner.travel p gases ⦃ outcome p' =>
      (∃ leg, deco_core.plan.plan_leg p.probe gases p.depth p.config p.probe.environment =
          ok (.Ok leg) ∧ TravelledOn p gases.val leg outcome p') ∨
        ((∃ e, outcome = .Err e) ∧ p' = p) ⦄ := by
  have hm := hp.probe
  have hc := hp.config
  have he := hm.environment
  have htt := hp.travel_time
  have hcap := hc.cap
  have hswitch := hc.switch
  unfold deco_core.plan.AscentPlanner.travel
  simp only [deco_core.model.DecoModel.impl.environment, bind_ok]
  obtain ⟨r, hplanned, hr⟩ := WP.spec_imp_exists
    (plan_leg_spec p hm hc hp.below_surface hp.depth gases hg)
  simp only [hplanned, bind_ok]
  rcases hr with ⟨leg, hr, hleg, harr, hstop'⟩ | ⟨x, hr⟩
  swap
  · subst hr
    simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, by trivial⟩
  subst hr
  simp only [result_branch_ok, bind_ok]
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hleg
  have hleg : LegPlanned p gases.val leg := ⟨hl1, hl2, hl3, hl4⟩
  have hto0 : 0 ≤ leg.to.val := by
    refine le_trans ?_ hl1
    exact (targetFx_range _ _ _ _ hc.interval hc.last hp.below_surface).1
  have hlg : GasValid leg.gas := by
    rcases hl4 with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact hg _ (bestGas_spec h).1
  obtain ⟨hr0, hr1, -⟩ := timeForFx_range (p.depth.val - leg.to.val)
    (rateAt p.config p.depth.val).val (rateAt_pos p.config hc _) (by have := hp.depth; omega)
  obtain ⟨⟨r1, after⟩, heq, hrec⟩ := WP.spec_imp_exists
    (record_transit_spec p.probe hm p.depth leg.to leg.duration leg.gas hlg (by omega))
  simp only [heq, bind_ok, uncurry_apply_pair]
  rcases LegTaken.of_recorded (segment := fun f t => .move p.depth.val f leg.gas.o2.val
    leg.gas.he.val t) (fun _ _ => rfl) hc hp.depth hto0 hl2 hl1 hl3 hrec
    (fun ho hup => harr hup after (by rw [heq, ho])) hstop' with ⟨hr1', htaken⟩ | ⟨x, hr1'⟩
  swap
  · subst hr1'
    simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, by trivial⟩
  subst hr1'
  have hv := htaken.valid
  have henv := afterSegment_environment htaken
  simp only [result_branch_ok, bind_ok]
  step with minutes_add_top_spec p.travel_time leg.duration (by omega) as ⟨time, htime⟩
  simp only [meters_le_eq, meters_zero, bind_ok, deco_core.plan.AscentPlanner.arrive]
  by_cases hsurf : leg.to.val ≤ 0
  · simp only [hsurf, decide_true, ite_true]
    step with totals_spec after hv p.stop_time time (by omega) p.started_above_ceiling as ⟨r2, hr2⟩
    rcases hr2 with ⟨totals, hr2, h1, h2, h3, h4⟩ | hr2
    · subst hr2
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      exact .inl ⟨leg, rfl, after, time, hleg, htaken, htime, .inl ⟨by omega, h1, totals, rfl, rfl, h2,
        h3, h4⟩⟩
    · subst hr2
      simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, by trivial⟩
  simp only [hsurf, decide_false, Bool.false_eq_true, ite_false]
  step with usable_gas_spec p.config hc p.probe.environment he gases hg leg.to leg.to hto0
    as ⟨r2, hr2⟩
  cases r2 with
  | Err x =>
    simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, by trivial⟩
  | Ok g =>
  have hbest := chooseFx_ok hr2.symm
  have hgv : GasValid g := hg g (bestGas_spec hbest).1
  simp only [result_branch_ok, bind_ok]
  step with next_up_spec leg.to p.config hc.interval (by omega) as ⟨r3, u, hr3, hu⟩
  subst hr3
  simp only [result_branch_ok, bind_ok, switch_hold_eq, hl2, decide_true, massert, ite_true]
  step with breaks_at_spec p.config hc p.probe.environment he gases hg leg.to hto0 g hgv
    as ⟨o, ho⟩
  have hbreath : (match (generalizing := false) o with
      | none => ok (deco_core.model.Breath.Open g)
      | some breaks => ok (deco_core.model.Breath.Broken g breaks) :
        RustM deco_core.model.Breath) ⦃ breath => StopBreath p gases.val leg.to.val g breath ⦄ := by
    unfold StopBreath
    cases hb : breakGasFx p.config p.probe.environment gases.val leg.to.val g with
    | none =>
      rw [hb] at ho
      simp only at ho
      subst ho
      exact (WP.spec_ok _).mpr rfl
    | some b =>
      rw [hb] at ho
      obtain ⟨on, off, ho, h1, h2, h3, h4⟩ := ho
      subst ho
      exact (WP.spec_ok _).mpr ⟨on, off, rfl, h1, h2⟩
  step with hbreath as ⟨breath, hstop⟩
  have hbv := hstop.valid hc hg (bestGas_spec hbest).1
  step with ceiling_depth_spec after hv as ⟨ceil, hceil⟩
  generalize hfloor : (if leg.gas = g then 0#u32 else p.config.gas_switch_minutes) = floor
  have hfloor1 : floor.val ≤ 20160 := by rw [← hfloor]; split_ifs; exacts [by simp, by omega]
  simp only [meters_gt_eq, bind_ok]
  by_cases hstay : u.val < ceil.val
  · simp only [hstay, decide_true, ite_true]
    step with searchOf_new as ⟨search, hs, _hs1⟩
    exact .inl ⟨leg, rfl, after, time, hleg, htaken, htime, .inr ⟨by omega, g, breath, u, floor, hbest,
      hstop, hu, hfloor.symm, .inl ⟨by rw [← hceil]; exact hstay, rfl, search, hs, rfl⟩⟩⟩
  simp only [hstay, decide_false, Bool.false_eq_true, ite_false]
  have hfree : ceilingOf after ≤ u.val := by rw [← hceil]; exact not_lt.mp hstay
  simp only [check_progress_eq, bind_ok]
  by_cases hgone : leg.to.val < p.depth.val
  swap
  · simp only [hgone, ite_false, result_branch_err, bind_ok, error_blanket, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, by trivial⟩
  simp only [hgone, ite_true, result_branch_ok, bind_ok]
  by_cases hz : floor = 0#u32
  · simp only [hz, ite_true, WP.spec_ok]
    exact .inl ⟨leg, rfl, after, time, hleg, htaken, htime, .inr ⟨by omega, g, breath, u, floor, hbest,
      hstop, hu, hfloor.symm, .inr (.inl ⟨hfree, hgone, by rw [hz]; simp, rfl, rfl⟩)⟩⟩
  · simp only [hz, ite_false]
    have hpos : 0 < floor.val := by scalar_tac
    refine WP.spec_mono (settle_spec (arrivedAt p leg.to time after .Travel) hv hto0 breath hbv
      floor hpos hfloor1) ?_
    rintro ⟨outcome, r⟩ h
    simp only [WP.uncurry'] at h ⊢
    exact .inl ⟨leg, rfl, after, time, hleg, htaken, htime, .inr ⟨by omega, g, breath, u, floor, hbest,
      hstop, hu, hfloor.symm, .inr (.inr ⟨hfree, hgone, hpos, h⟩)⟩⟩

theorem travel_spec (p : deco_core.plan.AscentPlanner) (hp : PlannerValid p)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g) :
    deco_core.plan.AscentPlanner.travel p gases ⦃ outcome p' =>
      Travelled p gases.val outcome p' ∨ ((∃ e, outcome = .Err e) ∧ p' = p) ⦄ := by
  refine WP.spec_mono (travel_leg_spec p hp gases hg) ?_
  rintro ⟨outcome, p'⟩ (⟨leg, -, h⟩ | h)
  · exact .inl ⟨leg, h⟩
  · exact .inr h

/-! ### Travelling on a loop -/

/-- How far up a leg on the loop goes before the ascent rate or the setpoint changes. -/
noncomputable def loopEndFx (c : deco_core.plan.AscentConfig) (deep : deco_core.ccr.Rebreather)
    (depth target : ℤ) : ℤ :=
  lastBefore (fun b => setpointAt c b deep.setpoint ≠ setpointAt c depth deep.setpoint) depth
    ((setpointsOf c).map (changeDepth c)) (rateEnd c depth target)

theorem loopEndFx_onStop (c : deco_core.plan.AscentConfig) (deep : deco_core.ccr.Rebreather)
    (depth target : ℤ) (hd : depth ≤ 2 ^ 34) (ht : target < depth → OnStop c target)
    (h : loopEndFx c deep depth target < depth) : OnStop c (loopEndFx c deep depth target) := by
  refine lastBefore_keeps _ depth _ _ ?_ (rateEnd_onStop c depth target hd ht) h
  intro b hb _
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hb
  exact .inl (Dvd.intro_left _ rfl)

/-- What one step of travel does on a loop, when it gives no error. -/
def LoopTravelled (p : deco_core.plan.AscentPlanner) (deep : deco_core.ccr.Rebreather)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  let l := loopAt p.config deep p.depth.val
  ∃ finish t after time,
    LegTaken p (fun f t => .loopMove p.depth.val f l.setpoint.val l.diluent.o2.val
      l.diluent.he.val t) finish t after ∧
    loopEndFx p.config deep p.depth.val (targetFx (ceilingOf p.probe) p.config.stop_interval.val
      p.config.last_stop.val p.depth.val) ≤ finish.val ∧
    time.val = min (p.travel_time.val + t.val) (2 ^ 63 - 1) ∧
    (SurfacedAt p finish time after outcome p' ∨
      (0 < finish.val ∧ outcome = .Ok .Working ∧ ∃ nextUp : deco_core.units.Meters,
        nextUp.val = nextUpFx p.config.stop_interval.val p.config.last_stop.val finish.val ∧
        ((nextUp.val < ceilingOf after ∧ ∃ search, searchOf search = DecoSpec.HoldSearch.init ∧
            p' = arrivedAt p finish time after
              (.Hold (.Loop (loopAt p.config deep finish.val)) nextUp 0#u32 search)) ∨
          (ceilingOf after ≤ nextUp.val ∧ finish.val < p.depth.val ∧
            p' = arrivedAt p finish time after .Travel))))

theorem setpoint_end_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (deep l : deco_core.ccr.Rebreather) (d f : deco_core.units.Meters)
    (it : core.slice.iter.Iter deco_core.plan.SetpointChange) (hit : ahead it = setpointsOf c) :
    deco_core.plan.AscentPlanner.travel_loop_loop it deep d c l f ⦃ r => r.val =
      lastBefore (fun b => setpointAt c b deep.setpoint ≠ l.setpoint) d.val
        ((setpointsOf c).map (changeDepth c)) f.val ⦄ := by
  unfold deco_core.plan.AscentPlanner.travel_loop_loop
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => (∀ x ∈ ahead z.1, x ∈ setpointsOf c) ∧
      lastBefore (fun b => setpointAt c b deep.setpoint ≠ l.setpoint) d.val
        ((setpointsOf c).map (changeDepth c)) f.val =
      lastBefore (fun b => setpointAt c b deep.setpoint ≠ l.setpoint) d.val
        ((ahead z.1).map (changeDepth c)) z.2.val)
  · rintro ⟨it, f'⟩ ⟨hmem, hinv⟩
    simp only at hmem hinv ⊢
    unfold deco_core.plan.AscentPlanner.travel_loop_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil] at hinv
      exact (WP.spec_ok _).mpr hinv.symm
    subst ho
    simp only
    rw [hcons] at hmem
    have hshort : (ahead it1).length < (ahead it).length := by rw [hcons]; simp
    have hrest : ∀ y ∈ ahead it1, y ∈ setpointsOf c := fun y hy => hmem y (by simp [hy])
    unfold deco_core.plan.AscentConfig.setpoint_change_depth
    step with stop_depth_above_spec x.depth c.stop_interval (hc.setpoints x (hmem x (by simp))).1
      hc.interval as ⟨b, hb⟩
    have hb' : changeDepth c x = b.val := hb.symm
    simp only [deco_core.ccr.Rebreather.impl.setpoint, bind_ok]
    step with setpoint_at_spec c hc b deep.setpoint as ⟨sp, hsp⟩
    rw [hcons, List.map_cons, lastBefore_cons, hb'] at hinv
    simp only [bar_ne_eq, meters_gt_eq, meters_lt_eq, bind_ok, hsp]
    by_cases h1 : f'.val < b.val
    · by_cases h2 : b.val < d.val
      · by_cases h3 : setpointAt c b.val deep.setpoint ≠ l.setpoint
        · rw [lastBefore_takes ⟨h1, h2, h3⟩] at hinv
          simp only [h1, h2, h3, decide_true, ite_true, WP.spec_ok, not_false_eq_true, ne_eq]
          exact ⟨hrest, hinv, hshort⟩
        · rw [lastBefore_skips fun h => h3 h.2.2] at hinv
          simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
            WP.spec_ok]
          exact ⟨hrest, hinv, hshort⟩
      · rw [lastBefore_skips fun h => h2 h.2.1] at hinv
        simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
          WP.spec_ok]
        exact ⟨hrest, hinv, hshort⟩
    · rw [lastBefore_skips fun h => h1 h.1] at hinv
      simp only [h1, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨hrest, hinv, hshort⟩
  · exact ⟨fun x hx => hit ▸ hx, by rw [hit]⟩

/-- `AscentPlanner::travel_loop`: a leg up on the loop and what the planner does at its
end, or an error. -/
theorem travel_loop_spec (p : deco_core.plan.AscentPlanner) (hp : PlannerValid p)
    (deep : deco_core.ccr.Rebreather) (hdeep : LoopValid deep) :
    deco_core.plan.AscentPlanner.travel_loop p deep ⦃ outcome p' =>
      LoopTravelled p deep outcome p' ∨ ((∃ e, outcome = .Err e) ∧ p' = p) ⦄ := by
  have hm := hp.probe
  have hc := hp.config
  have hd := hp.below_surface
  have hd1 := hp.depth
  have htt := hp.travel_time
  have hl := loopAt_valid p.config hc deep hdeep p.depth.val
  unfold deco_core.plan.AscentPlanner.travel_loop
  simp only [deco_core.ccr.Rebreather.impl.setpoint, bind_ok]
  step with setpoint_at_spec p.config hc p.depth deep.setpoint as ⟨sp, hsp⟩
  simp only [deco_core.ccr.Rebreather.at_setpoint, bind_ok]
  rw [show ({ deep with setpoint := sp } : deco_core.ccr.Rebreather) =
    loopAt p.config deep p.depth.val by rw [hsp]; rfl]
  step with ceiling_depth_spec p.probe hm as ⟨ceil, hceil⟩
  step with next_target_spec ceil p.depth p.config hc.interval hc.last hd as ⟨target, ht, ht0, ht1⟩
  rw [hceil] at ht
  step with rate_change_between_spec p.config hc p.depth target ht1 as ⟨to1, hto1⟩
  have hs1 := lastBefore_spec (fun b => rateAt p.config b ≠ rateAt p.config p.depth.val) p.depth.val
    ((zonesOf p.config).map (fun z => nextStopFx z.depth.val p.config.stop_interval.val) ++
      [p.config.last_stop.val]) target.val ht1
  have hto1' : to1.val = lastBefore (fun b => rateAt p.config b ≠ rateAt p.config p.depth.val)
    p.depth.val ((zonesOf p.config).map (fun z => nextStopFx z.depth.val p.config.stop_interval.val) ++
      [p.config.last_stop.val]) target.val := hto1
  rw [← hto1'] at hs1
  step with setpoints_spec as ⟨s, hs⟩
  step with slice_iter_spec as ⟨it, hit⟩
  step with setpoint_end_spec p.config hc deep _ p.depth to1 it (by rw [hit, hs]) as ⟨to2, hto2⟩
  have hs2 := lastBefore_spec (fun b => setpointAt p.config b deep.setpoint ≠
    (loopAt p.config deep p.depth.val).setpoint) p.depth.val
    ((setpointsOf p.config).map (changeDepth p.config)) to1.val hs1.2.1
  rw [← hto2] at hs2
  have hend : to2.val = loopEndFx p.config deep p.depth.val target.val := by
    rw [hto2, hto1]; rfl
  have hton : target.val < p.depth.val → OnStop p.config target.val := fun h => by
    rw [ht] at h ⊢; exact targetFx_onStop p.config _ _ hd1 h
  step with settle_loop_leg_spec p.probe hm p.depth to2 _ hl p.config hc (by omega) hs2.2.1 hd1
    (fun h => by rw [hend] at h ⊢; exact loopEndFx_onStop p.config _ _ _ hd1 hton h) as ⟨r, hr⟩
  rcases hr with ⟨finish, t, hr, h1, h2, h3', h4, h5⟩ | ⟨x, hr⟩
  swap
  · subst hr
    simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, by trivial⟩
  subst hr
  simp only [result_branch_ok, uncurry_apply_pair, bind_ok, meters_le_eq, h2, decide_true, massert,
    ite_true]
  have hstart : loopEndFx p.config deep p.depth.val (targetFx (ceilingOf p.probe)
      p.config.stop_interval.val p.config.last_stop.val p.depth.val) ≤ finish.val := by
    rw [← ht, ← hend]; exact h1
  obtain ⟨hr0, hr1, -⟩ := timeForFx_range (p.depth.val - finish.val)
    (rateAt p.config p.depth.val).val (rateAt_pos p.config hc _) (by omega)
  obtain ⟨⟨r1, after⟩, heq, hrec⟩ := WP.spec_imp_exists
    (record_loop_transit_spec p.probe hm p.depth finish t _ hl (by omega))
  simp only [heq, bind_ok, uncurry_apply_pair]
  rcases LegTaken.of_recorded (segment := fun f t => .loopMove p.depth.val f
    (loopAt p.config deep p.depth.val).setpoint.val (loopAt p.config deep p.depth.val).diluent.o2.val
    (loopAt p.config deep p.depth.val).diluent.he.val t) (fun _ _ => rfl) hc hp.depth (by omega) h2
    (by rw [← ht]; omega) h3' hrec
    (fun ho hup => h4 hup after (by rw [heq, ho])) h5
    with ⟨hr1', htaken⟩ | ⟨x, hr1'⟩
  swap
  · subst hr1'
    simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, by trivial⟩
  subst hr1'
  have hv := htaken.valid
  simp only [result_branch_ok, bind_ok]
  step with minutes_add_top_spec p.travel_time t (by omega) as ⟨time, htime⟩
  simp only [meters_zero, bind_ok, deco_core.plan.AscentPlanner.arrive]
  by_cases hsurf : finish.val ≤ 0
  · simp only [hsurf, decide_true, ite_true]
    step with totals_spec after hv p.stop_time time (by omega) p.started_above_ceiling as ⟨r2, hr2⟩
    rcases hr2 with ⟨totals, hr2, h5, h6, h7, h8⟩ | hr2
    · subst hr2
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      exact .inl ⟨finish, t, after, time, htaken, hstart, htime, .inl ⟨by omega, h5, totals,
        rfl, rfl, h6, h7, h8⟩⟩
    · subst hr2
      simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, by trivial⟩
  simp only [hsurf, decide_false, Bool.false_eq_true, ite_false]
  step with next_up_spec finish p.config hc.interval (by omega) as ⟨r3, u, hr3, hu⟩
  subst hr3
  simp only [result_branch_ok, bind_ok]
  step with setpoint_at_spec p.config hc finish deep.setpoint as ⟨sp, hsp⟩
  subst hsp
  step with ceiling_depth_spec after hv as ⟨ceil, hceil⟩
  simp only [meters_gt_eq, bind_ok]
  by_cases hstay : u.val < ceil.val
  · simp only [hstay, decide_true, ite_true]
    step with searchOf_new as ⟨search, hs, _hs1⟩
    exact .inl ⟨finish, t, after, time, htaken, hstart, htime, .inr ⟨by omega, rfl, u, hu,
      .inl ⟨by rw [← hceil]; exact hstay, search, hs, rfl⟩⟩⟩
  · simp only [hstay, decide_false, Bool.false_eq_true, ite_false, check_progress_eq, bind_ok]
    by_cases hgone : finish.val < p.depth.val
    · simp only [hgone, ite_true, result_branch_ok, bind_ok, WP.spec_ok]
      exact .inl ⟨finish, t, after, time, htaken, hstart, htime, .inr ⟨by omega, rfl, u, hu,
        .inr ⟨by rw [← hceil]; exact not_lt.mp hstay, hgone, rfl⟩⟩⟩
    · simp only [hgone, ite_false, result_branch_err, bind_ok, error_blanket, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, by trivial⟩

end DecoLink
