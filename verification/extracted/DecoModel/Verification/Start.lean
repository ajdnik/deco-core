import DecoModel.Verification.Planner
import DecoModel.Verification.Settings

/-!
# Starting a planner

`ascent_planner` and `loop_ascent_planner` check the request, take a diver who is above
the ceiling back down to a stop, and return a planner. It is `PlannerValid`, so
`step_spec` holds for every call that follows.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-- A depth whose pressure the model accepts is no deeper than 16 bar of water, with a
little for rounding. -/
theorem accepted_depth (s d mpb : ℤ) (hs : 0 ≤ s) (hd : 0 ≤ d) (h0 : 0 < mpb)
    (h1 : mpb ≤ 100000000) (h : DecoSpec.ambientFx s mpb.toNat d ≤ 2 ^ 44) : d ≤ 2 ^ 31 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  have hw : DecoSpec.waterPressureFx (n : ℤ) m ≤ 2 ^ 44 := by
    unfold DecoSpec.ambientFx at h
    simp only [Int.toNat_natCast] at h
    omega
  by_contra hcon
  have hm : 0 < m := by omega
  have hbig : 2 ^ 31 < n := by omega
  by_cases hfit : n ≤ 2 ^ 20 * m
  · rw [waterPressureFx_nat n m hm hfit] at hw
    have hw' : (n * 2 ^ 41 / m + 1) / 2 ≤ 2 ^ 44 := by exact_mod_cast hw
    have h2 : n * 2 ^ 41 / m ≤ 2 ^ 45 := by omega
    have h3 : n * 2 ^ 41 < (2 ^ 45 + 1) * m := by
      have := Nat.lt_mul_div_succ (n * 2 ^ 41) hm
      calc n * 2 ^ 41 < m * (n * 2 ^ 41 / m + 1) := this
        _ ≤ m * (2 ^ 45 + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.mul_comm _ _
    omega
  · unfold DecoSpec.waterPressureFx DecoSpec.divideWide at hw
    have hq : 2 ^ 46 ≤ n * 2 ^ 41 / m := by rw [Nat.le_div_iff_mul_le hm]; omega
    rw [Int.sign_natCast_of_ne_zero (by omega), Int.natAbs_natCast, one_mul] at hw
    split_ifs at hw <;> omega

theorem ceilingOf_shallow (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (hw : m.environment.meters_per_bar.val ≤ 100000000) : ceilingOf m ≤ 2 ^ 31 := by
  have hs0 := hm.environment.surface_pos
  have hr := ceilingPressureFx_range m.gradient_factors.low.val m.gradient_factors.high.val
    (referenceFx m) m.environment.surface_pressure.val (totalFx m.tissues)
    (blendedAFx m.tissues m.variant) (blendedBFx m.tissues m.variant)
    (fun i => (hm.holds.tensions i).2.2)
  have hc : ceilingPressureOf m ≤ 2 ^ 44 := hr.2
  unfold ceilingOf ceilingAtFx depthOver
  set w := max (ceilingPressureOf m - m.environment.surface_pressure.val) 0 with hwd
  have hw1 : w.toNat ≤ 2 ^ 44 := by omega
  have hw2 : m.environment.meters_per_bar.val.toNat ≤ 100000000 := by omega
  have : w.toNat * m.environment.meters_per_bar.val.toNat ≤ 2 ^ 44 * 100000000 :=
    Nat.mul_le_mul hw1 hw2
  simp only
  split_ifs <;> omega

theorem stopFx_deep (c i l : ℤ) (hc0 : 0 ≤ c) (hc : c ≤ 2 ^ 31) (hi : 0 < i) (hi1 : i ≤ 2 ^ 33)
    (hl1 : l ≤ 2 ^ 33) : stopFx c i l ≤ 2 ^ 34 := by
  unfold stopFx nextStopFx
  obtain ⟨h1, h2, h3⟩ := grid_above (max c 0) i (by omega) hi
  simp only
  split_ifs <;> omega

/-- `return_to_ceiling`: a diver no shallower than the ceiling stays. Any other goes down
to the stop the ceiling asks for, on a gas that may be breathed on the way. -/
def Returned (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (gases : List deco_core.gas.Gas) (c : deco_core.plan.AscentConfig)
    (depth : deco_core.units.Meters) (time : deco_core.units.Minutes)
    (after : deco_core.model.DecoModel) : Prop :=
  (ceilingOf m ≤ start.val ∧ depth = start ∧ time.val = 0 ∧ after = m) ∨
  (start.val < ceilingOf m ∧ depth.val = stopFx (ceilingOf m) c.stop_interval.val c.last_stop.val ∧
    time.val = timeForFx (depth.val - start.val) c.ascent_rate.val ∧
    ∃ g, bestGas c m.environment gases depth.val start.val = some g ∧
      AfterSegment m after (.move start.val depth.val g.o2.val g.he.val time.val.toNat))

theorem return_to_ceiling_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (hw : m.environment.meters_per_bar.val ≤ 100000000) (start : deco_core.units.Meters)
    (hs0 : 0 ≤ start.val) (hs1 : start.val ≤ 2 ^ 34) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (hi : c.stop_interval.val ≤ 2 ^ 33) (hl : c.last_stop.val ≤ 2 ^ 33) :
    deco_core.plan.return_to_ceiling m start gases c m.environment ⦃ r after =>
      (∃ depth time, r = .Ok (depth, time) ∧ Returned m start gases.val c depth time after ∧
        ModelValid after ∧ after.environment = m.environment ∧ 0 ≤ depth.val ∧
        depth.val ≤ 2 ^ 34 ∧ 0 ≤ time.val) ∨
      ((∃ e, r = .Err e) ∧ after = m) ⦄ := by
  have hz := minutes_zero
  have hcs := (ceilingOf_safe m hm).1
  have hcd := ceilingOf_shallow m hm hw
  unfold deco_core.plan.return_to_ceiling
  step with ceiling_depth_spec m hm as ⟨ceil, hceil⟩
  simp only [meters_ge_eq, bind_ok]
  by_cases h : ceil.val ≤ start.val
  · simp only [h, decide_true, ite_true]
    refine (WP.spec_ok _).mpr (.inl ⟨start, _, rfl, .inl ⟨by omega, rfl, hz, rfl⟩, hm, rfl, hs0, hs1,
      hz.ge⟩)
  simp only [h, decide_false, Bool.false_eq_true, ite_false]
  step with stop_at_or_below_spec ceil c hc.interval hc.last as ⟨finish, hf, hf0, hf1⟩
  have hf2 : finish.val ≤ 2 ^ 34 := by
    rw [hf]; exact stopFx_deep _ _ _ (by omega) (by omega) hc.interval hi hl
  step with usable_gas_spec c hc m.environment hm.environment gases hg finish start hs0 as ⟨r, hr⟩
  cases hr' : chooseFx c m.environment gases.val finish.val start.val with
  | Err e =>
    rw [hr'] at hr; subst hr
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl⟩
  | Ok g =>
    rw [hr'] at hr; subst hr
    have hbest := chooseFx_ok hr'
    have hgv : GasValid g := hg g (bestGas_spec hbest).1
    simp only [result_branch_ok, bind_ok]
    step with meters_sub_spec finish start as ⟨far, hfar⟩
    step with time_for_spec far c.ascent_rate hc.rate (by omega) as ⟨t, ht⟩
    have htr := timeForFx_range far.val c.ascent_rate.val hc.rate (by omega)
    rw [← ht] at htr
    have htpos : 0 < t.val := by omega
    step with minutes_gt_spec as ⟨b, hb⟩
    rw [hz, decide_eq_true htpos] at hb
    simp only [hb, massert, ite_true, bind_ok]
    step with record_transit_spec m hm start finish t g hgv (by omega) as ⟨o, after, hrec⟩
    rcases hrec with ⟨ho, -, hv, hmove⟩ | ⟨⟨e, ho⟩, hsame, -⟩
    · subst ho
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      have hafter : AfterSegment m after (.move start.val finish.val g.o2.val g.he.val
          t.val.toNat) := by
        rcases hmove with ⟨h0, -⟩ | ⟨-, h1⟩
        · exfalso
          have : t.val.toNat = 0 := h0
          omega
        · exact h1
      refine .inl ⟨finish, t, rfl, .inr ⟨by omega, by rw [hf, hceil], by rw [ht, hfar], g, hbest,
        hafter⟩, hv, hafter.environment, hf0, hf2, by omega⟩
    · subst ho
      simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, hsame⟩

/-- `check_start` passes exactly when the start is in the water, at a pressure the model
accepts. -/
theorem check_start_spec (m : deco_core.model.DecoModel) (he : EnvironmentValid m.environment)
    (d : deco_core.units.Meters) :
    deco_core.plan.check_start d m.environment ⦃ r =>
      (r = .Ok () ∧ 0 ≤ d.val ∧ Accepted m d) ∨
      ((∃ e, r = .Err e) ∧ ¬ (0 ≤ d.val ∧ Accepted m d)) ⦄ := by
  unfold deco_core.plan.check_start
  simp only [nonnegative_eq, bind_ok]
  by_cases hd : 0 ≤ d.val
  swap
  · simp only [hd, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => h.1.elim⟩
  simp only [hd, ite_true, result_branch_ok, bind_ok]
  step with ambient_at_spec m.environment d he hd as ⟨p, hp, hp0⟩
  rw [pressure_eq]
  refine (WP.spec_ok _).mpr ?_
  unfold Accepted
  by_cases h : 0 < p.val ∧ p.val ≤ 2 ^ 44
  · rw [ite_eq_left h]; exact .inl ⟨rfl, ⟨by omega, by omega⟩⟩
  · rw [ite_eq_right h]; exact .inr ⟨⟨_, rfl⟩, fun a => h (by omega)⟩

/-- What a planner may be started from: a model whose site has at most 100 metres to the
bar, as `Environment::new` allows, and gradient factors of at most one. Every model the
public API makes is one (`ModelBuilt.start`). The settings are not here, because the
constructors check them. -/
structure StartValid (m : deco_core.model.DecoModel) : Prop where
  environment : EnvironmentValid m.environment
  water : m.environment.meters_per_bar.val ≤ 100000000
  low : m.gradient_factors.low.val ≤ 2 ^ 31
  high : m.gradient_factors.high.val ≤ 2 ^ 31
  reference : ∀ r ∈ referenceValue m.gradient_reference, 0 ≤ r ∧ r ≤ 2 ^ 44

/-- `DecoModel::ascent_planner` starts a planner that is valid, so `step_spec` holds from
its first call to its last. -/
def Started (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (gases : List deco_core.gas.Gas) (c : deco_core.plan.AscentConfig)
    (p : deco_core.plan.AscentPlanner) : Prop :=
  ConfigAccepted c ∧ ModelValid m ∧ Accepted m start ∧ gases ≠ [] ∧
    p.config = c ∧ p.stop_time.val = 0 ∧ p.ccr = none ∧ p.phase = .Travel ∧
    (p.started_above_ceiling = true ↔ start.val < ceilingOf m) ∧
    (start.val < ceilingOf m → c.require_below_ceiling = false) ∧
    Returned m start gases c p.depth p.travel_time p.probe

theorem ascent_planner_spec (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g)
    (c : deco_core.plan.AscentConfig) (hv : StartValid m) :
    deco_core.plan.DecoModel.ascent_planner m start gases c ⦃ r =>
      (∃ p, r = .Ok p ∧ Started m start gases.val c p ∧ PlannerValid p) ∨ ∃ e, r = .Err e ⦄ := by
  have hz := minutes_zero
  unfold deco_core.plan.DecoModel.ascent_planner deco_core.model.DecoModel.impl.environment
  step with validate_config_spec c as ⟨r, hr⟩
  rcases hr with ⟨hr, hacc⟩ | ⟨⟨f, hr⟩, -⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  have hc := hacc.valid
  have hi : c.stop_interval.val ≤ 2 ^ 33 := hacc.interval_max.trans (by norm_num)
  have hl : c.last_stop.val ≤ 2 ^ 33 := hacc.last_max.trans (by norm_num)
  step with check_start_spec m hv.environment start as ⟨r, hr⟩
  rcases hr with ⟨hr, hs0, hsa⟩ | ⟨⟨f, hr⟩, -⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  step with validate_spec m as ⟨r, hr⟩
  rcases hr with ⟨hr, hholds⟩ | ⟨⟨f, hr⟩, -⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  have hm : ModelValid m := ⟨hholds, hv.environment, hv.low, hv.high, hv.reference⟩
  have hs1 := accepted_depth _ _ _ hv.environment.surface_pos hs0 hv.environment.water_pos hv.water
    hsa.2
  step with ceiling_depth_spec m hm as ⟨ceil, hceil⟩
  simp only [meters_lt_eq, meters_ge_eq, meters_zero, bind_ok, hs0, decide_true, massert, ite_true]
  have finish : ∀ above : Bool, (above = true ↔ start.val < ceilingOf m) →
      (start.val < ceilingOf m → c.require_below_ceiling = false) →
      gases.val ≠ [] →
      (do
        let (r3, self1) ← deco_core.plan.return_to_ceiling m start gases c m.environment
        let cf3 ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (depth, travel_time) := val
          ok (core.result.Result.Ok
            ({ probe := self1, config := c, depth, stop_time := deco_core.units.Minutes.ZERO,
               travel_time, started_above_ceiling := above, ccr := core.option.Option.None,
               phase := deco_core.plan.Phase.Travel } : deco_core.plan.AscentPlanner))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
            deco_core.plan.AscentPlanner (core.convert.From.Blanket deco_core.error.PlanError)
            residual : RustM (core.result.Result deco_core.plan.AscentPlanner
              deco_core.error.PlanError)) ⦃ r =>
        (∃ p, r = .Ok p ∧ Started m start gases.val c p ∧ PlannerValid p) ∨ ∃ e, r = .Err e ⦄ := by
    intro above ha hreq hne
    step with return_to_ceiling_spec m hm hv.water start hs0 (by omega) gases hg c hc hi hl as ⟨r, after, hr⟩
    rcases hr with ⟨depth, time, hr, hret, hva, -, hd0, hd1, ht0⟩ | ⟨⟨e, hr⟩, -⟩
    · simp only [hr, result_branch_ok, bind_ok]
      refine (WP.spec_ok _).mpr (.inl ⟨_, rfl, ⟨hacc, hm, hsa, hne, rfl, hz, rfl, rfl, ha, hreq, hret⟩, ?_⟩)
      exact ⟨hva, hc, hd0, hd1, hz.ge, ht0, fun l h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
    · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
  by_cases h : start.val < ceil.val
  · simp only [h, decide_true, ite_true]
    by_cases hreq : c.require_below_ceiling = true
    · rw [ite_eq_left hreq]; exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
    rw [ite_eq_right hreq]
    step with slice_is_empty_spec gases as ⟨b, hb⟩
    by_cases he : gases.val = []
    · rw [hb, decide_eq_true he, ite_eq_left rfl]; exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
    rw [hb, decide_eq_false he, ite_eq_right (by simp)]
    exact finish true (by simp; omega) (fun _ => by simpa using hreq) he
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    step with slice_is_empty_spec gases as ⟨b, hb⟩
    by_cases he : gases.val = []
    · rw [hb, decide_eq_true he, ite_eq_left rfl]; exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
    rw [hb, decide_eq_false he, ite_eq_right (by simp)]
    exact finish false (by simp; omega) (fun h' => by omega) he

/-- The loop may be breathed at a depth, at the setpoint it runs there. -/
def LoopBreathable (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep : deco_core.ccr.Rebreather) (d : ℤ) : Prop :=
  c.min_ppo2.val ≤ (setpointAt c d deep.setpoint).val ∧
    DecoSpec.loopPpo2Fx (setpointAt c d deep.setpoint).val deep.diluent.o2.val
      (min (DecoSpec.ambientFx e.surface_pressure.val e.meters_per_bar.val.toNat d)
        (2 ^ 63 - 1)) ≤ c.max_ppo2.val + 2 ^ 12

theorem check_loop_at_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e)
    (deep : deco_core.ccr.Rebreather) (hdeep : LoopValid deep) (d : deco_core.units.Meters)
    (hd : 0 ≤ d.val) :
    deco_core.plan.check_loop_oxygen.closure.Insts.CoreOpsFunctionFnTupleMetersResultTuplePlanError.call
      (deep, c, e) d ⦃ r =>
        (r = .Ok () ∧ LoopBreathable c e deep d.val) ∨
        ((∃ x, r = .Err x) ∧ ¬ LoopBreathable c e deep d.val) ⦄ := by
  unfold deco_core.plan.check_loop_oxygen.closure.Insts.CoreOpsFunctionFnTupleMetersResultTuplePlanError.call
  simp only [deco_core.ccr.Rebreather.impl.setpoint, bind_ok]
  step with setpoint_at_spec c hc d deep.setpoint as ⟨sp, hsp⟩
  simp only [deco_core.ccr.Rebreather.at_setpoint, bar_lt_eq, bind_ok]
  unfold LoopBreathable
  rw [← hsp]
  by_cases h1 : sp.val < c.min_ppo2.val
  · simp only [h1, decide_true, ite_true, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => by omega⟩
  simp only [h1, decide_false, Bool.false_eq_true, ite_false]
  step with ambient_at_spec e d he hd as ⟨a, ha, _ha0⟩
  have hv := loopAt_valid c hc deep hdeep d.val
  unfold loopAt at hv
  rw [← hsp] at hv
  step with loop_ppo2_spec { deep with setpoint := sp } hv a as ⟨o, ho⟩
  step with slack_spec as ⟨s, hs⟩
  have hmax := hc.oxygen_max
  have hmin := hc.oxygen_min
  have hord := hc.oxygen_order
  step with bar_add_spec c.max_ppo2 s (by omega) (by omega) as ⟨q, hq⟩
  step with bar_gt_spec as ⟨b, hb⟩
  rw [ha] at ho
  by_cases h2 : q.val < o.val
  · rw [hb, decide_eq_true h2, ite_eq_left rfl]
    refine (WP.spec_ok _).mpr (.inr ⟨⟨_, rfl⟩, fun h => ?_⟩)
    have := h.2
    rw [← ho] at this
    omega
  · rw [hb, decide_eq_false h2, ite_eq_right (by simp)]
    refine (WP.spec_ok _).mpr (.inl ⟨rfl, by omega, ?_⟩)
    rw [← ho]
    omega

/-- `check_loop_oxygen` passes exactly when the loop may be breathed at the start and at
every depth above it where the setpoint changes. -/
theorem check_loop_oxygen_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e)
    (deep : deco_core.ccr.Rebreather) (hdeep : LoopValid deep) (start : deco_core.units.Meters)
    (hstart : 0 ≤ start.val) :
    deco_core.plan.check_loop_oxygen deep start c e ⦃ r =>
      (r = .Ok () ∧ LoopBreathable c e deep start.val ∧ ∀ s ∈ setpointsOf c,
        changeDepth c s < start.val → LoopBreathable c e deep (changeDepth c s)) ∨
      ∃ x, r = .Err x ⦄ := by
  unfold deco_core.plan.check_loop_oxygen
  step with check_loop_at_spec c hc e he deep hdeep start hstart as ⟨r, hr⟩
  rcases hr with ⟨hr, hfirst⟩ | ⟨⟨x, hr⟩, -⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  step with setpoints_spec as ⟨s, hs⟩
  step with slice_iter_spec as ⟨it, hit⟩
  rw [hs] at hit
  unfold deco_core.plan.check_loop_oxygen_loop
  apply loop.spec_decr_nat (fun z => (ahead z).length)
    (fun z => (∀ x ∈ ahead z, x ∈ setpointsOf c) ∧
      ∀ s ∈ setpointsOf c, s ∈ ahead z ∨
        (changeDepth c s < start.val → LoopBreathable c e deep (changeDepth c s)))
  · rintro it ⟨hmem, hinv⟩
    unfold deco_core.plan.check_loop_oxygen_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil] at hinv
      simp only [meters_ge_eq, meters_zero, bind_ok, hstart, decide_true, massert, ite_true,
        WP.spec_ok]
      exact .inl ⟨trivial, hfirst, fun s hs => (hinv s hs).resolve_left (by simp)⟩
    subst ho
    simp only
    rw [hcons] at hmem hinv
    have hx := hc.setpoints x (hmem x (by simp))
    unfold deco_core.plan.AscentConfig.setpoint_change_depth
    step with stop_depth_above_spec x.depth c.stop_interval hx.1 hc.interval as ⟨f, hf⟩
    have hf' : changeDepth c x = f.val := hf.symm
    have hf0 := (grid_above x.depth.val c.stop_interval.val hx.1 hc.interval).1
    have next : (changeDepth c x < start.val → LoopBreathable c e deep (changeDepth c x)) →
        (∀ y ∈ ahead it1, y ∈ setpointsOf c) ∧ ∀ s ∈ setpointsOf c, s ∈ ahead it1 ∨
          (changeDepth c s < start.val → LoopBreathable c e deep (changeDepth c s)) := by
      intro hgood
      refine ⟨fun y hy => hmem y (by simp [hy]), fun s hs => ?_⟩
      rcases hinv s hs with h | h
      · rcases List.mem_cons.mp h with h | h
        · subst h; exact .inr hgood
        · exact .inl h
      · exact .inr h
    simp only [meters_lt_eq, bind_ok]
    by_cases hlt : f.val < start.val
    · simp only [hlt, decide_true, ite_true]
      step with check_loop_at_spec c hc e he deep hdeep f (by rw [hf]; exact hf0) as ⟨r, hr⟩
      rcases hr with ⟨hr, hgood⟩ | ⟨⟨y, hr⟩, -⟩
      · simp only [hr, result_branch_ok, bind_ok, WP.spec_ok]
        have h := next (fun _ => by rw [hf']; exact hgood)
        exact ⟨h.1, h.2, by rw [hcons]; simp⟩
      · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
        exact .inr ⟨_, rfl⟩
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      have h := next (fun h => absurd h (by rw [hf']; exact hlt))
      exact ⟨h.1, h.2, by rw [hcons]; simp⟩
  · exact ⟨fun x hx => by rwa [hit] at hx, fun s hs => .inl (by rwa [hit])⟩

/-- Where `loop_ascent_planner` starts from: the diver's depth, or, above the ceiling,
the stop the ceiling asks for, reached on the loop. -/
def LoopReturned (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (deep : deco_core.ccr.Rebreather) (c : deco_core.plan.AscentConfig)
    (depth : deco_core.units.Meters) (time : deco_core.units.Minutes)
    (after : deco_core.model.DecoModel) : Prop :=
  (ceilingOf m ≤ start.val ∧ depth = start ∧ time.val = 0 ∧ after = m) ∨
  (start.val < ceilingOf m ∧ depth.val = stopFx (ceilingOf m) c.stop_interval.val c.last_stop.val ∧
    time.val = timeForFx (depth.val - start.val) c.ascent_rate.val ∧
    AfterSegment m after (.loopMove start.val depth.val deep.setpoint.val deep.diluent.o2.val
      deep.diluent.he.val time.val.toNat))

/-- `DecoModel::loop_ascent_planner` starts a planner that is valid, on a loop that may be
breathed at the start and wherever its setpoint changes. -/
def LoopStarted (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (deep : deco_core.ccr.Rebreather) (c : deco_core.plan.AscentConfig)
    (p : deco_core.plan.AscentPlanner) : Prop :=
  ConfigAccepted c ∧ ModelValid m ∧ Accepted m start ∧
    p.config = c ∧ p.stop_time.val = 0 ∧ p.ccr = some deep ∧ p.phase = .Travel ∧
    (p.started_above_ceiling = true ↔ start.val < ceilingOf m) ∧
    (start.val < ceilingOf m → c.require_below_ceiling = false) ∧
    LoopReturned m start deep c p.depth p.travel_time p.probe ∧
    LoopBreathable c m.environment deep p.depth.val ∧ ∀ s ∈ setpointsOf c,
      changeDepth c s < p.depth.val → LoopBreathable c m.environment deep (changeDepth c s)

theorem loop_ascent_planner_spec (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (deep : deco_core.ccr.Rebreather) (hdeep : LoopValid deep)
    (c : deco_core.plan.AscentConfig) (hv : StartValid m) :
    deco_core.plan.DecoModel.loop_ascent_planner m start deep c ⦃ r =>
      (∃ p, r = .Ok p ∧ LoopStarted m start deep c p ∧ PlannerValid p) ∨ ∃ e, r = .Err e ⦄ := by
  have hz := minutes_zero
  unfold deco_core.plan.DecoModel.loop_ascent_planner deco_core.model.DecoModel.impl.environment
  step with validate_config_spec c as ⟨r, hr⟩
  rcases hr with ⟨hr, hacc⟩ | ⟨⟨f, hr⟩, -⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  have hc := hacc.valid
  have hi : c.stop_interval.val ≤ 2 ^ 33 := hacc.interval_max.trans (by norm_num)
  have hl : c.last_stop.val ≤ 2 ^ 33 := hacc.last_max.trans (by norm_num)
  step with check_start_spec m hv.environment start as ⟨r, hr⟩
  rcases hr with ⟨hr, hs0, hsa⟩ | ⟨⟨f, hr⟩, -⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  step with validate_spec m as ⟨r, hr⟩
  rcases hr with ⟨hr, hholds⟩ | ⟨⟨f, hr⟩, -⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  have hm : ModelValid m := ⟨hholds, hv.environment, hv.low, hv.high, hv.reference⟩
  have hs1 := accepted_depth _ _ _ hv.environment.surface_pos hs0 hv.environment.water_pos hv.water
    hsa.2
  have hcs := (ceilingOf_safe m hm).1
  have hcd := ceilingOf_shallow m hm hv.water
  step with ceiling_depth_spec m hm as ⟨ceil, hceil⟩
  simp only [meters_lt_eq, bind_ok]
  by_cases h : start.val < ceil.val
  · simp only [h, decide_true, ite_true]
    by_cases hreq : c.require_below_ceiling = true
    · rw [ite_eq_left hreq]; exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
    rw [ite_eq_right hreq]
    step with stop_at_or_below_spec ceil c hc.interval hc.last as ⟨finish, hf, hf0, hf1⟩
    have hf2 : finish.val ≤ 2 ^ 34 := by
      rw [hf]; exact stopFx_deep _ _ _ (by omega) (by omega) hc.interval hi hl
    step with meters_sub_spec finish start as ⟨far, hfar⟩
    step with time_for_spec far c.ascent_rate hc.rate (by omega) as ⟨t, ht⟩
    have htr := timeForFx_range far.val c.ascent_rate.val hc.rate (by omega)
    rw [← ht] at htr
    have htpos : 0 < t.val := by omega
    step with record_loop_transit_spec m hm start finish t deep hdeep (by omega) as
      ⟨o, after, hrec⟩
    rcases hrec with ⟨ho, -, hva, hmove⟩ | ⟨⟨e, ho⟩, -, -⟩
    swap
    · simp only [ho, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
    simp only [ho, result_branch_ok, bind_ok]
    have hafter := hmove.resolve_left (fun h0 => by
      have : t.val.toNat = 0 := h0.1
      omega)
    step with check_loop_oxygen_spec c hc m.environment hv.environment deep hdeep finish hf0 as
      ⟨r, hr⟩
    rcases hr with ⟨hr, hb1, hb2⟩ | ⟨e, hr⟩
    swap
    · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
    simp only [hr, result_branch_ok, meters_ge_eq, bind_ok, show start.val ≤ finish.val by omega,
      decide_true, massert, ite_true]
    refine (WP.spec_ok _).mpr (.inl ⟨_, rfl, ⟨hacc, hm, hsa, rfl, hz, rfl, rfl, ?_, ?_,
      .inr ⟨by omega, by rw [hf, hceil], by rw [ht, hfar], hafter.2⟩, hb1, hb2⟩, ?_⟩)
    · simp; omega
    · intro _; simpa using hreq
    · exact ⟨hva, hc, hf0, hf2, hz.ge, htpos.le, fun l h => (by cases h; exact hdeep),
        fun _ _ _ _ h => (by cases h)⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    step with check_loop_oxygen_spec c hc m.environment hv.environment deep hdeep start hs0 as
      ⟨r, hr⟩
    rcases hr with ⟨hr, hb1, hb2⟩ | ⟨e, hr⟩
    swap
    · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
    simp only [hr, result_branch_ok, meters_ge_eq, bind_ok, le_refl, decide_true, massert, ite_true]
    refine (WP.spec_ok _).mpr (.inl ⟨_, rfl, ⟨hacc, hm, hsa, rfl, hz, rfl, rfl, ?_, ?_,
      .inl ⟨by omega, rfl, hz, rfl⟩, hb1, hb2⟩, ?_⟩)
    · simp; omega
    · intro h'; omega
    · exact ⟨hm, hc, hs0, hs1.trans (by norm_num), hz.ge, hz.ge, fun l h => (by cases h; exact hdeep),
        fun _ _ _ _ h => (by cases h)⟩

end DecoLink
