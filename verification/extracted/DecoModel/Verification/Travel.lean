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

/-! ### A leg -/

/-- A leg up, whatever is breathed on it: where it ends, how long it takes, and
the model after it. `segment` is the leg as a segment of a dive, from its end and its
time. -/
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

theorem ceiling_after_transit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d₁ d₂ : deco_core.units.Meters) (t : deco_core.units.Minutes) (g : deco_core.gas.Gas)
    (hg : GasValid g) (htop : t.val ≤ 2 ^ 50) :
    deco_core.model.DecoModel.ceiling_after_transit m d₁ d₂ t g ⦃ r =>
      (∃ c, r = .Ok c) ∨ ∃ e, r = .Err e ⦄ := by
  unfold deco_core.model.DecoModel.ceiling_after_transit
  step with record_transit_spec m hm d₁ d₂ t g hg htop as ⟨outcome, next, h⟩
  rcases h with ⟨ho, -, hv, -⟩ | ⟨⟨e, ho⟩, -, -⟩
  · subst ho
    simp only [result_branch_ok, bind_ok]
    step with ceiling_depth_spec next hv as ⟨c, _hc⟩
    exact .inl ⟨c, rfl⟩
  · subst ho
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨e, rfl⟩

theorem ceiling_after_loop_transit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d₁ d₂ : deco_core.units.Meters) (t : deco_core.units.Minutes) (l : deco_core.ccr.Rebreather)
    (hl : LoopValid l) (htop : t.val ≤ 2 ^ 50) :
    deco_core.model.DecoModel.ceiling_after_loop_transit m d₁ d₂ t l ⦃ r =>
      (∃ c, r = .Ok c) ∨ ∃ e, r = .Err e ⦄ := by
  unfold deco_core.model.DecoModel.ceiling_after_loop_transit
  step with record_loop_transit_spec m hm d₁ d₂ t l hl htop as ⟨outcome, next, h⟩
  rcases h with ⟨ho, -, hv, -⟩ | ⟨⟨e, ho⟩, -, -⟩
  · subst ho
    simp only [result_branch_ok, bind_ok]
    step with ceiling_depth_spec next hv as ⟨c, _hc⟩
    exact .inl ⟨c, rfl⟩
  · subst ho
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨e, rfl⟩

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

theorem error_blanket {T : Type} (e : deco_core.error.PlanError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual T
      (core.convert.From.Blanket deco_core.error.PlanError) (.Err e) = ok (.Err e) :=
  result_from_residual e

theorem refinements : deco_core.plan.LEG_REFINEMENTS.val = 8 := by
  simp [deco_core.plan.LEG_REFINEMENTS]

/-- `plan_leg`. -/
theorem plan_leg_spec (p : deco_core.plan.AscentPlanner) (hm : ModelValid p.probe)
    (hc : ConfigValid p.config) (hd : 0 ≤ p.depth.val) (hd1 : p.depth.val ≤ 2 ^ 34)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g) :
    deco_core.plan.plan_leg p.probe gases p.depth p.config p.probe.environment ⦃ r =>
      (∃ leg, r = .Ok leg ∧ LegPlanned p gases.val leg) ∨ ∃ e, r = .Err e ⦄ := by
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
      refine .inl ⟨_, rfl, ht1, le_rfl, ?_, .inl ⟨by omega, chooseFx_ok hr.symm⟩⟩
      simp only [sub_self, timeForFx, le_refl, ite_true]
      exact minutes_zero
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
  step with ascent_rate_at_spec p.config hc p.depth as ⟨rate, hrate⟩
  have hpos : 0 < rate.val := by rw [hrate]; exact rateAt_pos p.config hc _
  have h8 := refinements
  unfold deco_core.plan.plan_leg_loop
  apply loop.spec_decr_nat (fun z => 8 - z.1.start.val)
    (fun z => z.1.«end» = deco_core.plan.LEG_REFINEMENTS ∧ z.1.start.val ≤ 8 ∧
      to0.val ≤ z.2.val ∧ z.2.val ≤ p.depth.val)
  · rintro ⟨⟨s, e'⟩, to1⟩ ⟨he', hs, h1, h2⟩
    simp only at he' hs h1 h2 ⊢
    subst he'
    unfold deco_core.plan.plan_leg_loop.body
    have hlo : target.val ≤ to1.val := by omega
    have hfinal : ∀ t : deco_core.units.Minutes,
        t.val = timeForFx (p.depth.val - to1.val) rate.val →
        target.val ≤ to1.val ∧ to1.val ≤ p.depth.val ∧
          t.val = timeForFx (p.depth.val - to1.val) (rateAt p.config p.depth.val).val ∧
          ((target.val = p.depth.val ∧ bestGas p.config p.probe.environment gases.val p.depth.val
              p.depth.val = some g) ∨ (target.val < p.depth.val ∧ legEndFx p.config
              p.probe.environment gases.val g p.depth.val target.val ≤ to1.val ∧
            bestGas p.config p.probe.environment gases.val p.depth.val (nextUpFx
              p.config.stop_interval.val p.config.last_stop.val p.depth.val) = some g)) :=
      fun t ht => ⟨hlo, h2, by rw [ht, hrate], .inr ⟨by omega, by rw [← hto]; exact h1, hbest⟩⟩
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hend, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      simp only [meters_ge_eq, meters_le_eq, bind_ok, hlo, h2, decide_true, massert, ite_true]
      step with meters_sub_spec p.depth to1 (by omega) (by omega) as ⟨m, hm'⟩
      step with time_for_spec m rate hpos (by omega) as ⟨t, ht'⟩
      exact .inl ⟨_, rfl, hfinal t (by rw [ht', hm'])⟩
    subst ho hit
    simp only
    step with meters_sub_spec p.depth to1 (by omega) (by omega) as ⟨m, hm'⟩
    step with time_for_spec m rate hpos (by omega) as ⟨t, ht'⟩
    have htop := (timeForFx_range m.val rate.val hpos (by omega)).2.1
    step with ceiling_after_transit_spec p.probe hm p.depth to1 t g hgv (by omega) as ⟨r2, hr2⟩
    rcases hr2 with ⟨c2, hr2⟩ | ⟨x, hr2⟩
    swap
    · subst hr2
      simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
    subst hr2
    simp only [result_branch_ok, bind_ok]
    step with next_target_spec c2 p.depth p.config hc.interval hc.last hd as ⟨deeper, _hdv, _hd0, hd2⟩
    simp only [meters_le_eq, bind_ok]
    by_cases hdeep : deeper.val ≤ to1.val
    · simp only [meters_ge_eq, bind_ok, hdeep, hlo, h2, decide_true, massert, ite_true]
      step with time_for_spec m rate hpos (by omega) as ⟨t2, ht2⟩
      exact .inl ⟨_, rfl, hfinal t2 (by rw [ht2, hm'])⟩
    · simp only [hdeep, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨by trivial, by omega, by omega, hd2, by omega⟩
  · exact ⟨rfl, by simp, le_rfl, hto2⟩

/-! ### Travelling -/

theorem targetFx_range (c i l d : ℤ) (hi : 0 < i) (hl : 0 < l) (hd : 0 ≤ d) :
    0 ≤ targetFx c i l d ∧ targetFx c i l d ≤ d := by
  obtain ⟨h1, h2, h3⟩ := grid_above (max c 0) i (by omega) hi
  unfold targetFx stopFx nextStopFx
  simp only
  generalize max c 0 / i * i = a at h1 h2 h3 ⊢
  split_ifs <;> omega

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

/-- What one step of travel does on open circuit, when it gives no error. -/
def Travelled (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  ∃ leg after time, LegPlanned p gases leg ∧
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
          (ceilingOf after ≤ nextUp.val ∧ floor.val = 0 ∧ outcome = .Ok .Working ∧
            p' = arrivedAt p leg.to time after .Travel) ∨
          (ceilingOf after ≤ nextUp.val ∧ 0 < floor.val ∧
            Settled (arrivedAt p leg.to time after .Travel) breath floor.val outcome p'))))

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
    (h : Recorded p.probe (segment finish.val t.val.toNat) Refused outcome after) :
    (outcome = .Ok () ∧ LegTaken p segment finish t after) ∨ ∃ e, outcome = .Err e := by
  obtain ⟨hr0, -, hr1⟩ := timeForFx_range (p.depth.val - finish.val)
    (rateAt p.config p.depth.val).val (rateAt_pos p.config hc _) (by omega)
  rcases h with ⟨ho, -, hv, hmodel⟩ | ⟨he, -, -⟩
  · refine .inl ⟨ho, h1, h2, h0, ht, ?_, hv⟩
    rw [hseg] at hmodel
    rcases hmodel with ⟨hz, ha⟩ | ⟨hpos, ha⟩
    · exact .inl ⟨by omega, ha⟩
    · exact .inr ⟨by omega, ha⟩
  · exact .inr he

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

/-- `AscentPlanner::travel`: a leg up and what the planner does at its end, or an error. -/
theorem travel_spec (p : deco_core.plan.AscentPlanner) (hp : PlannerValid p)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g) :
    deco_core.plan.AscentPlanner.travel p gases ⦃ outcome p' =>
      Travelled p gases.val outcome p' ∨ ((∃ e, outcome = .Err e) ∧ p' = p) ⦄ := by
  have hm := hp.probe
  have hc := hp.config
  have he := hm.environment
  have htt := hp.travel_time
  have hcap := hc.cap
  have hswitch := hc.switch
  unfold deco_core.plan.AscentPlanner.travel
  simp only [deco_core.model.DecoModel.impl.environment, bind_ok]
  step with plan_leg_spec p hm hc hp.below_surface hp.depth gases hg as ⟨r, hr⟩
  rcases hr with ⟨leg, hr, hleg⟩ | ⟨x, hr⟩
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
  step with record_transit_spec p.probe hm p.depth leg.to leg.duration leg.gas hlg (by omega)
    as ⟨r1, after, hrec⟩
  rcases LegTaken.of_recorded (segment := fun f t => .move p.depth.val f leg.gas.o2.val
    leg.gas.he.val t) (fun _ _ => rfl) hc hp.depth hto0 hl2 hl1 hl3 hrec with ⟨hr1', htaken⟩ | ⟨x, hr1'⟩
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
      exact .inl ⟨leg, after, time, hleg, htaken, htime, .inl ⟨by omega, h1, totals, rfl, rfl, h2,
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
    exact .inl ⟨leg, after, time, hleg, htaken, htime, .inr ⟨by omega, g, breath, u, floor, hbest,
      hstop, hu, hfloor.symm, .inl ⟨by rw [← hceil]; exact hstay, rfl, search, hs, rfl⟩⟩⟩
  simp only [hstay, decide_false, Bool.false_eq_true, ite_false]
  have hfree : ceilingOf after ≤ u.val := by rw [← hceil]; exact not_lt.mp hstay
  by_cases hz : floor = 0#u32
  · simp only [hz, ite_true, WP.spec_ok]
    exact .inl ⟨leg, after, time, hleg, htaken, htime, .inr ⟨by omega, g, breath, u, floor, hbest,
      hstop, hu, hfloor.symm, .inr (.inl ⟨hfree, by rw [hz]; simp, rfl, rfl⟩)⟩⟩
  · simp only [hz, ite_false]
    have hpos : 0 < floor.val := by scalar_tac
    refine WP.spec_mono (settle_spec (arrivedAt p leg.to time after .Travel) hv hto0 breath hbv
      floor hpos hfloor1) ?_
    rintro ⟨outcome, r⟩ h
    simp only [WP.uncurry'] at h ⊢
    exact .inl ⟨leg, after, time, hleg, htaken, htime, .inr ⟨by omega, g, breath, u, floor, hbest,
      hstop, hu, hfloor.symm, .inr (.inr ⟨hfree, hpos, h⟩)⟩⟩

/-! ### Travelling on a loop -/

/-- How far up a leg on the loop goes before the ascent rate or the setpoint changes. -/
noncomputable def loopEndFx (c : deco_core.plan.AscentConfig) (deep : deco_core.ccr.Rebreather)
    (depth target : ℤ) : ℤ :=
  lastBefore (fun b => setpointAt c b deep.setpoint ≠ setpointAt c depth deep.setpoint) depth
    ((setpointsOf c).map (changeDepth c)) (rateEnd c depth target)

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
          (ceilingOf after ≤ nextUp.val ∧ p' = arrivedAt p finish time after .Travel))))

theorem setpoint_end_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (deep l : deco_core.ccr.Rebreather) (d f : deco_core.units.Meters)
    (it : core.slice.iter.Iter deco_core.plan.SetpointChange) (hit : ahead it = setpointsOf c) :
    deco_core.plan.AscentPlanner.travel_loop_loop0 it deep d c l f ⦃ r => r.val =
      lastBefore (fun b => setpointAt c b deep.setpoint ≠ l.setpoint) d.val
        ((setpointsOf c).map (changeDepth c)) f.val ⦄ := by
  unfold deco_core.plan.AscentPlanner.travel_loop_loop0
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => (∀ x ∈ ahead z.1, x ∈ setpointsOf c) ∧
      lastBefore (fun b => setpointAt c b deep.setpoint ≠ l.setpoint) d.val
        ((setpointsOf c).map (changeDepth c)) f.val =
      lastBefore (fun b => setpointAt c b deep.setpoint ≠ l.setpoint) d.val
        ((ahead z.1).map (changeDepth c)) z.2.val)
  · rintro ⟨it, f'⟩ ⟨hmem, hinv⟩
    simp only at hmem hinv ⊢
    unfold deco_core.plan.AscentPlanner.travel_loop_loop0.body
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

/-- Taking the planned leg, as the loop over its refinements does once it is settled. -/
def takeLoopLeg (p : deco_core.plan.AscentPlanner) (deep ccr1 : deco_core.ccr.Rebreather)
    («to» : deco_core.units.Meters) (duration : deco_core.units.Minutes) :
    RustM (ControlFlow (core.ops.range.Range Std.U32 × deco_core.units.Meters)
      (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
        deco_core.plan.AscentPlanner)) := do
  let (r, probe1) ←
    deco_core.model.DecoModel.record_loop_transit p.probe p.depth «to» duration ccr1
  let cf ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let travel_time ←
      deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add p.travel_time duration
    let b1 ←
      core.cmp.PartialOrd.le.default
        deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters «to» deco_core.units.Meters.ZERO
    if b1
    then
      let r1 ← deco_core.plan.totals probe1 p.stop_time travel_time p.started_above_ceiling
      let cf1 ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let self ←
          deco_core.plan.AscentPlanner.arrive
            p probe1 «to» travel_time (deco_core.plan.Phase.Surfaced val)
        ok (ControlFlow.done (core.result.Result.Ok (deco_core.plan.AscentStep.Surfaced val),
          self))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
            deco_core.plan.AscentStep (core.convert.From.Blanket deco_core.error.PlanError)
            residual
        ok (ControlFlow.done (r2,
          p))
    else
      let r1 ← deco_core.plan.next_up «to» p.config
      let cf1 ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b2 ← deco_core.ccr.Rebreather.impl.setpoint deep
        let b3 ← deco_core.plan.AscentConfig.setpoint_at p.config «to» b2
        let held ← deco_core.ccr.Rebreather.at_setpoint deep b3
        let m4 ← deco_core.model.DecoModel.ceiling probe1
        let b4 ←
          core.cmp.PartialOrd.gt.default
            deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters m4 val
        let phase ←
          if b4
          then
            do
            let hs ← deco_core.plan.HoldSearch.new
            ok (deco_core.plan.Phase.Hold (deco_core.model.Breath.Loop held) val 0#u32 hs)
          else ok deco_core.plan.Phase.Travel
        let self ←
          deco_core.plan.AscentPlanner.arrive
            p probe1 «to» travel_time phase
        ok (ControlFlow.done (core.result.Result.Ok deco_core.plan.AscentStep.Working, self))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
            deco_core.plan.AscentStep (core.convert.From.Blanket deco_core.error.PlanError)
            residual
        ok (ControlFlow.done (r2,
          p))
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
        deco_core.plan.AscentStep deco_core.error.PlanError.Insts.CoreConvertFromError residual
    ok (ControlFlow.done (r1,
      p))

theorem take_loop_leg_spec (p : deco_core.plan.AscentPlanner) (hp : PlannerValid p)
    (deep : deco_core.ccr.Rebreather) (hdeep : LoopValid deep) (finish : deco_core.units.Meters)
    (t : deco_core.units.Minutes)
    (h0 : 0 ≤ finish.val) (h1 : finish.val ≤ p.depth.val)
    (h2 : targetFx (ceilingOf p.probe) p.config.stop_interval.val
      p.config.last_stop.val p.depth.val ≤ finish.val)
    (h3 : loopEndFx p.config deep p.depth.val (targetFx (ceilingOf p.probe)
      p.config.stop_interval.val p.config.last_stop.val p.depth.val) ≤ finish.val)
    (ht : t.val = timeForFx (p.depth.val - finish.val) (rateAt p.config p.depth.val).val) :
    takeLoopLeg p deep (loopAt p.config deep p.depth.val) finish t ⦃ r =>
      ∃ outcome p', r = ControlFlow.done (outcome, p') ∧
        (LoopTravelled p deep outcome p' ∨ ((∃ e, outcome = .Err e) ∧ p' = p)) ⦄ := by
  have hm := hp.probe
  have hc := hp.config
  have htt := hp.travel_time
  have hl := loopAt_valid p.config hc deep hdeep p.depth.val
  obtain ⟨hr0, hr1, -⟩ := timeForFx_range (p.depth.val - finish.val)
    (rateAt p.config p.depth.val).val (rateAt_pos p.config hc _) (by have := hp.depth; omega)
  unfold takeLoopLeg
  step with record_loop_transit_spec p.probe hm p.depth finish t _ hl (by omega)
    as ⟨r1, after, hrec⟩
  rcases LegTaken.of_recorded (segment := fun f t => .loopMove p.depth.val f
    (loopAt p.config deep p.depth.val).setpoint.val (loopAt p.config deep p.depth.val).diluent.o2.val
    (loopAt p.config deep p.depth.val).diluent.he.val t) (fun _ _ => rfl) hc hp.depth h0 h1 h2 ht hrec
    with ⟨hr1', htaken⟩ | ⟨x, hr1'⟩
  swap
  · subst hr1'
    simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact ⟨_, _, rfl, .inr ⟨⟨_, rfl⟩, rfl⟩⟩
  subst hr1'
  have hv := htaken.valid
  simp only [result_branch_ok, bind_ok]
  step with minutes_add_top_spec p.travel_time t (by omega) as ⟨time, htime⟩
  simp only [meters_le_eq, meters_zero, bind_ok, deco_core.plan.AscentPlanner.arrive]
  by_cases hsurf : finish.val ≤ 0
  · simp only [hsurf, decide_true, ite_true]
    step with totals_spec after hv p.stop_time time (by omega) p.started_above_ceiling as ⟨r2, hr2⟩
    rcases hr2 with ⟨totals, hr2, h5, h6, h7, h8⟩ | hr2
    · subst hr2
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      exact ⟨_, _, rfl, .inl ⟨finish, t, after, time, htaken, h3, htime, .inl ⟨by omega, h5, totals,
        rfl, rfl, h6, h7, h8⟩⟩⟩
    · subst hr2
      simp only [result_branch_err, bind_ok, error_blanket, WP.spec_ok]
      exact ⟨_, _, rfl, .inr ⟨⟨_, rfl⟩, rfl⟩⟩
  simp only [hsurf, decide_false, Bool.false_eq_true, ite_false]
  step with next_up_spec finish p.config hc.interval (by omega) as ⟨r3, u, hr3, hu⟩
  subst hr3
  simp only [result_branch_ok, bind_ok, deco_core.ccr.Rebreather.impl.setpoint]
  step with setpoint_at_spec p.config hc finish deep.setpoint as ⟨sp, hsp⟩
  subst hsp
  simp only [deco_core.ccr.Rebreather.at_setpoint, bind_ok]
  step with ceiling_depth_spec after hv as ⟨ceil, hceil⟩
  simp only [meters_gt_eq, bind_ok]
  by_cases hstay : u.val < ceil.val
  · simp only [hstay, decide_true, ite_true]
    step with searchOf_new as ⟨search, hs, _hs1⟩
    exact ⟨_, _, rfl, .inl ⟨finish, t, after, time, htaken, h3, htime, .inr ⟨by omega, rfl, u, hu,
      .inl ⟨by rw [← hceil]; exact hstay, search, hs, rfl⟩⟩⟩⟩
  · simp only [hstay, decide_false, Bool.false_eq_true, ite_false, bind_ok, WP.spec_ok]
    exact ⟨_, _, rfl, .inl ⟨finish, t, after, time, htaken, h3, htime, .inr ⟨by omega, rfl, u, hu,
      .inr ⟨by rw [← hceil]; exact not_lt.mp hstay, rfl⟩⟩⟩⟩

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
  step with ascent_rate_at_spec p.config hc p.depth as ⟨rate, hrate⟩
  have hpos : 0 < rate.val := by rw [hrate]; exact rateAt_pos p.config hc _
  have h8 := refinements
  unfold deco_core.plan.AscentPlanner.travel_loop_loop1
  apply loop.spec_decr_nat (fun z => 8 - z.1.start.val)
    (fun z => z.1.«end» = deco_core.plan.LEG_REFINEMENTS ∧ z.1.start.val ≤ 8 ∧
      to2.val ≤ z.2.val ∧ z.2.val ≤ p.depth.val)
  · rintro ⟨⟨s, e'⟩, to3⟩ ⟨he', hs, h1, h2⟩
    simp only at he' hs h1 h2 ⊢
    subst he'
    unfold deco_core.plan.AscentPlanner.travel_loop_loop1.body
    have hfinal : ∀ t : deco_core.units.Minutes,
        t.val = timeForFx (p.depth.val - to3.val) rate.val →
        takeLoopLeg p deep (loopAt p.config deep p.depth.val) to3 t ⦃ r =>
          ∃ outcome p', r = ControlFlow.done (outcome, p') ∧
            (LoopTravelled p deep outcome p' ∨ ((∃ e, outcome = .Err e) ∧ p' = p)) ⦄ := by
      intro t ht'
      exact take_loop_leg_spec p hp deep hdeep to3 t (by omega) h2 (by rw [← ht]; omega)
        (by rw [← ht, ← hend]; exact h1) (by rw [ht', hrate])
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hstop, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      simp only
      step with meters_le_spec to3 p.depth as ⟨b, hb⟩
      have hb' : b = true := by rw [hb]; simp; exact h2
      subst hb'
      rw [massert, ite_eq_left rfl]
      refine spec_ok_bind ?_
      step with meters_sub_spec p.depth to3 (by omega) (by omega) as ⟨m, hm'⟩
      step with time_for_spec m rate hpos (by omega) as ⟨t, ht'⟩
      refine WP.spec_mono (hfinal t (by rw [ht', hm'])) ?_
      rintro _ ⟨outcome, p', rfl, h⟩
      exact h
    subst ho hit
    simp only
    step with meters_sub_spec p.depth to3 (by omega) (by omega) as ⟨m, hm'⟩
    step with time_for_spec m rate hpos (by omega) as ⟨t, ht'⟩
    have htop := (timeForFx_range m.val rate.val hpos (by omega)).2.1
    step with ceiling_after_loop_transit_spec p.probe hm p.depth to3 t _ hl (by omega) as ⟨r2, hr2⟩
    rcases hr2 with ⟨c2, hr2⟩ | ⟨x, hr2⟩
    swap
    · subst hr2
      simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, by trivial⟩
    subst hr2
    rw [result_branch_ok]
    refine spec_ok_bind ?_
    simp only
    step with next_target_spec c2 p.depth p.config hc.interval hc.last hd as ⟨deeper, _hdv, _hd0, hd2⟩
    step with meters_le_spec deeper to3 as ⟨b, hb⟩
    by_cases hdeep : deeper.val ≤ to3.val
    · have hb' : b = true := by rw [hb]; simp; exact hdeep
      subst hb'
      rw [ite_eq_left rfl]
      step with meters_le_spec to3 p.depth as ⟨b, hb⟩
      have hb' : b = true := by rw [hb]; simp; exact h2
      subst hb'
      rw [massert, ite_eq_left rfl]
      refine spec_ok_bind ?_
      step with time_for_spec m rate hpos (by omega) as ⟨t2, ht2⟩
      refine WP.spec_mono (hfinal t2 (by rw [ht2, hm'])) ?_
      rintro _ ⟨outcome, p', rfl, h⟩
      exact h
    · have hb' : b = false := by rw [hb]; simp; omega
      subst hb'
      rw [ite_eq_right (by simp)]
      exact (WP.spec_ok _).mpr ⟨rfl, by simp only; omega, by simp only; omega, hd2,
        by simp only; omega⟩
  · exact ⟨rfl, by simp, le_rfl, hs2.2.1⟩

end DecoLink
