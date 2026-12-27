import DecoModel.Verification.Start

/-!
# The planners that plan at one call

`plan_ascent` keeps the planner's state in variables of its own, and does not call
`AscentPlanner::step`. `pass_eq_step` shows that each pass of its loop does what one call
of `step` does. So `plan_ascent_spec` can say that it returns the plan the step planner
gives, for which `step_spec` holds at every step. `plan_loop_ascent` does call `step`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### Reading a result back -/

theorem bind_eq_ok {α β : Type} {x : RustM α} {f : α → RustM β} {b : β}
    (h : (do let a ← x; f a) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem massert_eq_ok {β : Type} {p : Prop} [Decidable p] {f : Unit → RustM β} {b : β}
    (h : (do let a ← massert p; f a) = ok b) : p ∧ f () = ok b := by
  obtain ⟨a, ha, h⟩ := bind_eq_ok h
  unfold massert at ha
  split at ha
  · next hp => exact ⟨hp, h⟩
  · simp at ha

/-! ### What a plan is -/

/-- A plan worked out a step at a time: what calling `step` on a planner, up to `budget`
times, comes to. It lists the stops in order, at most `room` of them, and ends where the
planner surfaces, a call fails, the budget is spent or there is no room for a stop. -/
inductive Plans (step : deco_core.plan.AscentPlanner →
    RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
      deco_core.plan.AscentPlanner)) :
    deco_core.plan.AscentPlanner → ℕ → ℕ → List deco_core.plan.Stop →
      core.result.Result deco_core.plan.AscentTotals deco_core.error.PlanError → Prop
  | spent (p room) : Plans step p 0 room [] (.Err .BudgetExceeded)
  | failed {p p' budget room e} : step p = ok (.Err e, p') →
      Plans step p (budget + 1) room [] (.Err e)
  | surfaced {p p' budget room t} : step p = ok (.Ok (.Surfaced t), p') →
      Plans step p (budget + 1) room [] (.Ok t)
  | working {p p' budget room stops r} : step p = ok (.Ok .Working, p') →
      Plans step p' budget room stops r → Plans step p (budget + 1) room stops r
  | stop {p p' budget room s stops r} : step p = ok (.Ok (.Stop s), p') →
      Plans step p' budget room stops r → Plans step p (budget + 1) (room + 1) (s :: stops) r
  | full {p p' budget s} : step p = ok (.Ok (.Stop s), p') →
      Plans step p (budget + 1) 0 [] (.Err .BufferTooSmall)

/-- What a planning call returns for such a plan: the stops are written from the start of
the buffer, the rest of it is untouched, and the summary has those stops and the
planner's totals. -/
def Reported (buffer : List deco_core.plan.Stop) (stops : List deco_core.plan.Stop)
    (r : core.result.Result deco_core.plan.AscentTotals deco_core.error.PlanError)
    (outcome : core.result.Result deco_core.plan.AscentSummary deco_core.error.PlanError)
    (out : Slice deco_core.plan.Stop) : Prop :=
  stops.length ≤ buffer.length ∧ out.val = stops ++ buffer.drop stops.length ∧
  match r with
  | .Err e => outcome = .Err e
  | .Ok t => ∃ s, outcome = .Ok s ∧ s.stops.val = stops ∧ s.time_to_surface = t.time_to_surface ∧
      s.stop_time = t.stop_time ∧ s.started_above_ceiling = t.started_above_ceiling

theorem u32_checked_pred_spec (x : Std.U32) :
    core.num.U32.checked_sub x 1#u32 ⦃ o =>
      (x.val = 0 ∧ o = none) ∨ ∃ y : Std.U32, o = some y ∧ x.val = y.val + 1 ⦄ := by
  unfold core.num.U32.checked_sub core.num.U32.overflowing_sub
    rust_primitives.arithmetic.overflowing_sub_u32
  by_cases h : x.val = 0
  · have hx : x = 0#u32 := by apply UScalar.eq_of_val_eq; simpa using h
    subst hx
    have h1 : (0#u32 : Std.U32).val < (1#u32 : Std.U32).val := by decide
    simp only [uoverflowing_sub, h1, decide_true, bind_ok, uncurry_apply_pair, ite_true]
    apply (WP.spec_ok _).mpr
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [uoverflowing_sub, bind_ok]
    have h1 : ¬ x.val < (1#u32 : Std.U32).val := by
      have : (1#u32 : Std.U32).val = 1 := rfl
      omega
    simp only [h1, decide_false, uncurry_apply_pair, Bool.false_eq_true, ite_false]
    apply (WP.spec_ok _).mpr
    refine Or.inr ⟨_, rfl, ?_⟩
    change x.val = (x.bv - 1#32).toNat + 1
    have hv : x.bv.toNat = x.val := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega

theorem spend_iteration_eq (b : Std.U32) :
    (b.val = 0 ∧ deco_core.plan.spend_iteration b = ok (.Err .BudgetExceeded, b)) ∨
    ∃ b' : Std.U32, b.val = b'.val + 1 ∧ deco_core.plan.spend_iteration b = ok (.Ok (), b') := by
  have h1 : (1#u32 : Std.U32).val = 1 := rfl
  have h : deco_core.plan.spend_iteration b ⦃ r b' =>
      (b.val = 0 ∧ r = .Err .BudgetExceeded ∧ b' = b) ∨ (b.val = b'.val + 1 ∧ r = .Ok ()) ⦄ := by
    unfold deco_core.plan.spend_iteration
    step with u32_checked_pred_spec as ⟨o, ho⟩
    rcases ho with ⟨hlt, ho⟩ | ⟨x, ho, hx⟩
    · subst ho
      simp only [core.option.Option.ok_or, bind_ok, result_branch_err, result_from_residual,
        WP.spec_ok]
      exact .inl ⟨by omega, rfl, rfl⟩
    · subst ho
      have hlt : x < b := by scalar_tac
      simp only [core.option.Option.ok_or, bind_ok, result_branch_ok, hlt, massert, ite_true,
        WP.spec_ok]
      exact .inr ⟨by omega, rfl⟩
  obtain ⟨⟨r, b'⟩, hr, hp⟩ := WP.spec_imp_exists h
  simp only [WP.uncurry'] at hp
  rcases hp with ⟨h0, h2, h3⟩ | ⟨h0, h2⟩
  · exact .inl ⟨h0, by rw [hr, h2, h3]⟩
  · exact .inr ⟨b', h0, by rw [hr, h2]⟩

theorem write_stop_spec (out : Slice deco_core.plan.Stop) (written : Std.Usize)
    (s : deco_core.plan.Stop) :
    deco_core.plan.write_stop out written s ⦃ r out' =>
      (written.val < out.val.length ∧ out'.val = out.val.set written.val s ∧
        ∃ n : Std.Usize, r = .Ok n ∧ n.val = written.val + 1) ∨
      (out.val.length ≤ written.val ∧ out' = out ∧ r = .Err .BufferTooSmall) ⦄ := by
  have hlen : out.val.length ≤ Usize.max := out.property
  have hn : (Slice.len out).val = out.val.length := by simp
  unfold deco_core.plan.write_stop
  simp only [core.slice.Slice.get_mut, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index_mut, bind_ok]
  by_cases h : written.val < out.val.length
  · have hlt : written < Slice.len out := by rw [UScalar.lt_equiv, hn]; exact h
    have hback : Slice.index_mut_usize out written =
        ok (out.val[written.val], Slice.set out written) := by
      unfold Slice.index_mut_usize Slice.index_usize
      simp [h]
      rfl
    simp only [hlt, ite_true, hback, uncurry_apply_pair, bind_ok]
    have hadd : core.num.Usize.saturating_add written 1#usize ⦃ n => n.val = written.val + 1 ⦄ := by
      have h1 : (1#usize : Std.Usize).val = 1 := rfl
      have hsum : written.val + 1 ≤ UScalar.max .Usize := by
        have : UScalar.max .Usize = Usize.max := by
          scalar_tac
        omega
      unfold core.num.Usize.saturating_add rust_primitives.arithmetic.saturating_add_usize
        UScalar.saturating_add
      refine (WP.spec_ok _).mpr ?_
      rw [h1, min_eq_right hsum]
      change (BitVec.ofNat _ _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [UScalar.max]
      omega
    step with hadd as ⟨n, hn1⟩
    have hle : n ≤ Slice.len (Slice.set out written s) := by
      rw [UScalar.le_equiv]; simp; omega
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok, massert, hle,
      ite_true]
    exact (WP.spec_ok _).mpr (Or.inl ⟨h, Slice.set_val_eq _ _ _, n, rfl, hn1⟩)
  · have hlt : ¬ written < Slice.len out := by rw [UScalar.lt_equiv, hn]; exact h
    simp only [hlt, ite_false, uncurry_apply_pair, bind_ok]
    exact (WP.spec_ok _).mpr (Or.inr ⟨by omega, rfl, rfl⟩)

theorem written_prefix_spec (out : Slice deco_core.plan.Stop) (written : Std.Usize)
    (h : written.val ≤ out.val.length) :
    deco_core.plan.written_prefix out written ⦃ r => r.val = out.val.take written.val ⦄ := by
  have hc : written ≤ Slice.len out := by rw [UScalar.le_equiv]; simpa using h
  unfold deco_core.plan.written_prefix
  simp only [core.slice.Slice.len, core.slice.Slice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice, bind_ok, massert, hc,
    ite_true]
  have hsub : Slice.subslice out { start := 0#usize, «end» := written } ⦃ r =>
      r.val = out.val.take written.val ⦄ := by
    unfold Slice.subslice
    simp [h, List.slice]
  step with hsub as ⟨r, hr⟩
  unfold core.option.Option.unwrap_or_default
  exact (WP.spec_ok _).mpr hr

/-! ### One pass is one step -/

/-- What `plan_ascent` breathes at a stop, as the step planner has it. -/
def breathAt (gas : deco_core.gas.Gas) (breaks : Option deco_core.model.Breaks) :
    deco_core.model.Breath :=
  match breaks with
  | none => .Open gas
  | some b => .Broken gas b

/-- The step planner that `plan_ascent`'s variables stand for between two passes. -/
def plannerOf (c : deco_core.plan.AscentConfig) (above : Bool) (probe : deco_core.model.DecoModel)
    (stop_time : deco_core.units.Minutes) (depth : deco_core.units.Meters)
    (travel_time : deco_core.units.Minutes) (searching : Option deco_core.plan.Halt) :
    deco_core.plan.AscentPlanner where
  probe := probe
  config := c
  depth := depth
  stop_time := stop_time
  travel_time := travel_time
  started_above_ceiling := above
  ccr := none
  phase := match searching with
    | none => .Travel
    | some h => .Hold (breathAt h.gas h.breaks) h.next_up h.least h.search

theorem record_stop_eq (m : deco_core.model.DecoModel) (d : deco_core.units.Meters)
    (t : deco_core.units.Minutes) (g : deco_core.gas.Gas) (b : Option deco_core.model.Breaks) :
    deco_core.model.DecoModel.record_stop m d t g b =
      deco_core.model.DecoModel.record_on m d t (breathAt g b) := by
  cases b <;> rfl

theorem ceiling_after_stop_eq (m : deco_core.model.DecoModel) (d : deco_core.units.Meters)
    (t : deco_core.units.Minutes) (g : deco_core.gas.Gas) (b : Option deco_core.model.Breaks) :
    deco_core.model.DecoModel.ceiling_after_stop m d t g b =
      deco_core.model.DecoModel.ceiling_after_on m d t (breathAt g b) := by
  cases b with
  | some b =>
    unfold deco_core.model.DecoModel.ceiling_after_stop deco_core.model.DecoModel.ceiling_after_on
    rw [record_stop_eq]
    simp [core.option.Option.is_none, core.option.Option.is_some]
  | none =>
    unfold deco_core.model.DecoModel.ceiling_after_stop deco_core.model.DecoModel.ceiling_after_on
      deco_core.model.DecoModel.ceiling_after deco_core.model.DecoModel.record_on
      deco_core.model.DecoModel.record_stop
    simp only [core.option.Option.is_none, core.option.Option.is_some, breathAt, bind_ok]
    simp only [decide_true, ite_true]
    cases deco_core.model.DecoModel.record m d t g with
    | ret x =>
      obtain ⟨r, m'⟩ := x
      cases r <;> simp [result_branch_ok, result_branch_err, result_from_residual]
    | vis e k =>
      simp only [bind_vis]
      refine congrArg _ (funext fun x => ?_)
      cases e with
      | fail e => exact x.elim
    | div => simp

theorem halt_stop_eq (h : deco_core.plan.Halt) (d : deco_core.units.Meters)
    (t broken : deco_core.units.Minutes) :
    deco_core.plan.Halt.stop h d t broken =
      deco_core.plan.Stop.held d t h.gas broken (breathAt h.gas h.breaks) := by
  unfold deco_core.plan.Halt.stop core.option.Option.map_or breathAt
  cases h.breaks <;>
    simp [deco_core.plan.Halt.stop.closure.Insts.CoreOpsFunctionFnOnceTupleBreaksBreath.call_once]

/-- What a planning call does with the answer of one step: `next` is where the loop goes
on from. -/
def passed {A : Type} (out : Slice deco_core.plan.Stop) (written : Std.Usize)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (next : Slice deco_core.plan.Stop → Std.Usize → A) :
    RustM (ControlFlow A (core.result.Result deco_core.plan.AscentSummary
      deco_core.error.PlanError × Slice deco_core.plan.Stop)) :=
  match outcome with
  | .Err e => ok (.done (.Err e, out))
  | .Ok .Working => ok (.cont (next out written))
  | .Ok (.Stop s) => do
    let (r, out1) ← deco_core.plan.write_stop out written s
    match r with
    | .Ok n => ok (.cont (next out1 n))
    | .Err e => ok (.done (.Err e, out1))
  | .Ok (.Surfaced t) => do
    let s ← deco_core.plan.written_prefix out written
    ok (.done (.Ok { stops := s, time_to_surface := t.time_to_surface, stop_time := t.stop_time,
                     started_above_ceiling := t.started_above_ceiling }, out))

/-- The planner goes on after this answer. -/
def GoesOn (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError) :
    Prop := outcome = .Ok .Working ∨ ∃ s, outcome = .Ok (.Stop s)

theorem not_goesOn_err (e : deco_core.error.PlanError) : ¬ GoesOn (.Err e) := by
  rintro (h | ⟨_, h⟩)
  · cases h
  · cases h

theorem not_goesOn_surfaced (t : deco_core.plan.AscentTotals) : ¬ GoesOn (.Ok (.Surfaced t)) := by
  rintro (h | ⟨_, h⟩)
  · cases h
  · cases h

/-- Settling a stop, in `plan_ascent` and in the step planner. -/
theorem settle_pass (c : deco_core.plan.AscentConfig) (above : Bool)
    (m : deco_core.model.DecoModel) (stop_time travel_time : deco_core.units.Minutes)
    (depth : deco_core.units.Meters) (phase : deco_core.plan.Phase) (h : deco_core.plan.Halt)
    (minutes : Std.U32) (out : Slice deco_core.plan.Stop) (written : Std.Usize)
    (budget : Std.U32)
    {o : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    {p' : deco_core.plan.AscentPlanner}
    (hstep : deco_core.plan.AscentPlanner.settle
      { probe := m, config := c, depth := depth, stop_time := stop_time, travel_time := travel_time,
        started_above_ceiling := above, ccr := none, phase := phase }
      (breathAt h.gas h.breaks) minutes = ok (o, p')) :
    minutes ≠ 0#u32 ∧
    (GoesOn o → p' = plannerOf c above p'.probe p'.stop_time p'.depth p'.travel_time none) ∧
    (do
      let i5 ← core.I64.Insts.CoreConvertFromU32.from minutes
      let duration ← deco_core.units.Minutes.new i5
      let (r5, probe2) ← deco_core.model.DecoModel.record_stop m depth duration h.gas h.breaks
      let cf5 ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r5
      match cf5 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let s ← deco_core.plan.Halt.stop h depth duration val3
        let (r6, out1) ← deco_core.plan.write_stop out written s
        let cf6 ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r6
        match cf6 with
        | core.ops.control_flow.ControlFlow.Continue val4 =>
          let stop_time1 ← deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign
            stop_time duration
          ok (.cont (out1, probe2, budget, val4, stop_time1, depth, travel_time,
            (none : Option deco_core.plan.Halt)))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r7 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
              deco_core.plan.AscentSummary (core.convert.From.Blanket deco_core.error.PlanError)
              residual
          ok (.done (r7, out1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
            deco_core.plan.AscentSummary deco_core.error.PlanError.Insts.CoreConvertFromError
            residual
        ok (.done (r6, out))) =
      passed out written o (fun out w => (out, p'.probe, budget, w, p'.stop_time, p'.depth,
        p'.travel_time, (none : Option deco_core.plan.Halt))) := by
  unfold deco_core.plan.AscentPlanner.settle at hstep
  obtain ⟨hpos, hstep⟩ := massert_eq_ok hstep
  refine ⟨by scalar_tac, ?_⟩
  obtain ⟨i, hi, hstep⟩ := bind_eq_ok hstep
  obtain ⟨t, ht, hstep⟩ := bind_eq_ok hstep
  obtain ⟨⟨r, m'⟩, hr, hstep⟩ := bind_eq_ok hstep
  simp only [hi, ht, bind_ok, record_stop_eq, halt_stop_eq]
  simp only at hr
  simp only [hr, bind_ok]
  simp only [uncurry_apply_pair] at hstep
  simp only [uncurry_apply_pair]
  cases r with
  | Err e =>
    simp only [result_branch_err, bind_ok, planner_error_from] at hstep ⊢
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
    exact ⟨fun h => absurd h (not_goesOn_err _), rfl⟩
  | Ok broken =>
    simp only [result_branch_ok, bind_ok] at hstep ⊢
    have key : ∃ m2 s, deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign
          stop_time t = ok m2 ∧
        deco_core.plan.Stop.held depth t h.gas broken (breathAt h.gas h.breaks) = ok s ∧
        o = .Ok (.Stop s) ∧ p' = plannerOf c above m' m2 depth travel_time none := by
      cases hb : h.breaks <;> simp only [hb, breathAt] at hstep <;>
        (obtain ⟨m2, h2, hstep⟩ := bind_eq_ok hstep
         obtain ⟨s, hs, hstep⟩ := bind_eq_ok hstep
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
         exact ⟨m2, s, h2, hs, rfl, rfl⟩)
    obtain ⟨m2, s, h2, hs, rfl, rfl⟩ := key
    refine ⟨fun _ => rfl, ?_⟩
    simp only [hs, h2, bind_ok, passed, plannerOf]
    refine congrArg _ (funext fun x => ?_)
    obtain ⟨r, out1⟩ := x
    cases r <;> simp only [uncurry_apply_pair, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual]

/-- One pass of `plan_ascent`'s loop that has budget left is one call of
`AscentPlanner::step`. -/
theorem pass_eq_step (gases : Slice deco_core.gas.Gas) (c : deco_core.plan.AscentConfig)
    (above : Bool) (m : deco_core.model.DecoModel) (stop_time travel_time : deco_core.units.Minutes)
    (depth : deco_core.units.Meters) (searching : Option deco_core.plan.Halt)
    (out : Slice deco_core.plan.Stop) (written : Std.Usize) (b b' : Std.U32)
    (hb : deco_core.plan.spend_iteration b = ok (.Ok (), b'))
    {o : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    {p' : deco_core.plan.AscentPlanner}
    (hstep : deco_core.plan.AscentPlanner.step
      (plannerOf c above m stop_time depth travel_time searching) gases = ok (o, p')) :
    ∃ searching', (GoesOn o →
        p' = plannerOf c above p'.probe p'.stop_time p'.depth p'.travel_time searching') ∧
      deco_core.plan.DecoModel.plan_ascent_loop0.body gases
        c.max_iterations c.max_stop_minutes c.stop_interval c.ascent_rate c.max_ppo2 c.last_stop
        c.gas_switch_tolerance c.surfacing_rate c.rate_zones
        c.rate_zone_count c.min_ppo2 c.gas_switch_minutes c.require_below_ceiling c.setpoint_changes
        c.setpoint_change_count c.break_on_minutes c.break_off_minutes c.break_above_ppo2 above
        m.environment out m b written stop_time depth travel_time searching =
      passed out written o (fun out w => (out, p'.probe, b', w, p'.stop_time, p'.depth,
        p'.travel_time, searching')) := by
  unfold deco_core.plan.DecoModel.plan_ascent_loop0.body
  simp only [hb, bind_ok, core.option.Option.take]
  simp only [uncurry_apply_pair]
  simp only [result_branch_ok, bind_ok]
  unfold deco_core.plan.AscentPlanner.step at hstep
  cases searching with
  | some h =>
    simp only [plannerOf] at hstep
    simp only [Std.core.option.Option.take, uncurry_apply_pair]
    unfold deco_core.plan.AscentPlanner.try_hold at hstep
    obtain ⟨-, hstep⟩ := massert_eq_ok hstep
    obtain ⟨i, hi, hstep⟩ := bind_eq_ok hstep
    obtain ⟨t, ht, hstep⟩ := bind_eq_ok hstep
    obtain ⟨r, hr, hstep⟩ := bind_eq_ok hstep
    simp only [hi, ht, bind_ok, ceiling_after_stop_eq]
    simp only at hr
    simp only [hr, bind_ok]
    simp only at hstep
    cases r with
    | Err e =>
      simp only [result_branch_err, bind_ok, planner_error_from] at hstep ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
      exact ⟨some h, fun h => absurd h (not_goesOn_err _), rfl⟩
    | Ok val =>
      simp only [result_branch_ok, bind_ok] at hstep ⊢
      obtain ⟨cleared, hcl, hstep⟩ := bind_eq_ok hstep
      obtain ⟨⟨r, s1⟩, hadv, hstep⟩ := bind_eq_ok hstep
      simp only [hcl, bind_ok]
      simp only [hadv, bind_ok]
      simp only [uncurry_apply_pair] at hstep
      simp only [uncurry_apply_pair]
      cases r with
      | Err e =>
        simp only [result_branch_err, bind_ok, result_from_residual] at hstep ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
        exact ⟨some h, fun h => absurd h (not_goesOn_err _), rfl⟩
      | Ok found =>
        simp only [result_branch_ok, bind_ok] at hstep ⊢
        cases found with
        | none =>
          simp only at hstep ⊢
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
          exact ⟨some { h with search := s1 }, fun _ => rfl, rfl⟩
        | some minutes =>
          simp only at hstep ⊢
          obtain ⟨n, hn, hstep⟩ := bind_eq_ok hstep
          simp only [hn, bind_ok]
          obtain ⟨h0, hgo, heq⟩ := settle_pass c above m stop_time travel_time depth _
            { h with search := s1 } n out written b' hstep
          refine ⟨none, hgo, ?_⟩
          rw [ite_eq_right h0]
          exact heq
  | none =>
    simp only [plannerOf] at hstep
    simp only [Std.core.option.Option.take, uncurry_apply_pair]
    unfold deco_core.plan.AscentPlanner.travel at hstep
    simp only [deco_core.model.DecoModel.impl.environment, bind_ok] at hstep
    obtain ⟨r, hr, hstep⟩ := bind_eq_ok hstep
    simp only [hr, bind_ok]
    cases r with
    | Err e =>
      simp only [result_branch_err, bind_ok, result_from_residual] at hstep ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
      exact ⟨none, fun h => absurd h (not_goesOn_err _), rfl⟩
    | Ok leg =>
    simp only [result_branch_ok, bind_ok] at hstep ⊢
    obtain ⟨⟨r, m1⟩, hr, hstep⟩ := bind_eq_ok hstep
    simp only [hr, bind_ok]
    simp only [uncurry_apply_pair] at hstep
    simp only [uncurry_apply_pair]
    cases r with
    | Err e =>
      simp only [result_branch_err, bind_ok, planner_error_from] at hstep ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
      exact ⟨none, fun h => absurd h (not_goesOn_err _), rfl⟩
    | Ok u =>
    simp only [result_branch_ok, bind_ok] at hstep ⊢
    obtain ⟨tt, htt, hstep⟩ := bind_eq_ok hstep
    have htt' : deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign
        travel_time leg.duration = ok tt := by
      unfold deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign
      simpa using htt
    simp only [htt', meters_le_eq, bind_ok] at hstep ⊢
    by_cases hsurf : leg.to.val ≤ deco_core.units.Meters.ZERO.val
    · simp only [hsurf, decide_true, ite_true] at hstep ⊢
      obtain ⟨r, hr, hstep⟩ := bind_eq_ok hstep
      simp only [hr, bind_ok]
      cases r with
      | Err e =>
        simp only [result_branch_err, bind_ok, result_from_residual] at hstep ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
        exact ⟨none, fun h => absurd h (not_goesOn_err _), rfl⟩
      | Ok totals =>
        simp only [result_branch_ok, bind_ok] at hstep ⊢
        obtain ⟨p1, -, hstep⟩ := bind_eq_ok hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
        refine ⟨none, fun h => absurd h (not_goesOn_surfaced _), ?_⟩
        simp only [passed, deco_core.plan.AscentSummary.of, bind_ok]
    simp only [hsurf, decide_false, Bool.false_eq_true, ite_false] at hstep ⊢
    obtain ⟨r, hr, hstep⟩ := bind_eq_ok hstep
    simp only [hr, bind_ok]
    cases r with
    | Err e =>
      simp only [result_branch_err, bind_ok, result_from_residual] at hstep ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
      exact ⟨none, fun h => absurd h (not_goesOn_err _), rfl⟩
    | Ok gas =>
    simp only [result_branch_ok, bind_ok] at hstep ⊢
    obtain ⟨r, hr, hstep⟩ := bind_eq_ok hstep
    simp only [hr, bind_ok]
    cases r with
    | Err e =>
      simp only [result_branch_err, bind_ok, result_from_residual] at hstep ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
      exact ⟨none, fun h => absurd h (not_goesOn_err _), rfl⟩
    | Ok up =>
    simp only [result_branch_ok, bind_ok] at hstep ⊢
    obtain ⟨least, hleast, hstep⟩ := bind_eq_ok hstep
    obtain ⟨-, hstep⟩ := massert_eq_ok hstep
    obtain ⟨breaks, hbreaks, hstep⟩ := bind_eq_ok hstep
    simp only [hleast, hbreaks, bind_ok]
    obtain ⟨breath, hbreath, hstep⟩ := bind_eq_ok hstep
    have hbreath' : breath = breathAt gas breaks := by
      cases breaks <;> exact (RustM.ok_injective hbreath).symm
    subst hbreath'
    obtain ⟨ceil, hceil, hstep⟩ := bind_eq_ok hstep
    simp only [hceil, meters_gt_eq, bind_ok] at hstep ⊢
    have hnew : ∃ s, deco_core.plan.HoldSearch.new = ok s := by
      obtain ⟨s, hs, -⟩ := WP.spec_imp_exists searchOf_new
      exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hnew
    simp only [hs, deco_core.plan.AscentPlanner.arrive, bind_ok] at hstep ⊢
    by_cases hstay : up.val < ceil.val
    · simp only [hstay, decide_true, ite_true] at hstep ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
      exact ⟨some ⟨gas, up, least, breaks, s⟩, fun _ => rfl, rfl⟩
    simp only [hstay, decide_false, Bool.false_eq_true, ite_false, check_progress_eq,
      bind_ok] at hstep ⊢
    by_cases hgone : leg.to.val < depth.val
    swap
    · simp only [hgone, ite_false, result_branch_err, bind_ok, result_from_residual] at hstep ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
      exact ⟨none, fun h => absurd h (not_goesOn_err _), rfl⟩
    simp only [hgone, ite_true, result_branch_ok, bind_ok] at hstep ⊢
    by_cases h0 : least = 0#u32
    · rw [ite_eq_left h0] at hstep ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hstep)
      exact ⟨none, fun _ => rfl, rfl⟩
    rw [ite_eq_right h0] at hstep ⊢
    obtain ⟨-, hgo, heq⟩ := settle_pass c above m1 stop_time tt leg.to _
      ⟨gas, up, least, breaks, s⟩ least out written b' hstep
    exact ⟨none, hgo, heq⟩

/-! ### The loop -/

/-- A loop that spends one unit of its budget, calls `step` and does with the answer what
`passed` says works out a plan. `view` reads the buffer, planner, budget and number of
stops written off the loop's variables. -/
theorem planning_loop_spec {A : Type}
    (body : A → RustM (ControlFlow A (core.result.Result deco_core.plan.AscentSummary
      deco_core.error.PlanError × Slice deco_core.plan.Stop)))
    (step : deco_core.plan.AscentPlanner →
      RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
        deco_core.plan.AscentPlanner))
    (good : deco_core.plan.AscentPlanner → Prop)
    (view : A → Slice deco_core.plan.Stop × deco_core.plan.AscentPlanner × Std.U32 × Std.Usize)
    (hbody : ∀ x out p b written, view x = (out, p, b, written) → good p →
      (deco_core.plan.spend_iteration b = ok (.Err .BudgetExceeded, b) →
        body x = ok (.done (.Err .BudgetExceeded, out))) ∧
      ∀ b', deco_core.plan.spend_iteration b = ok (.Ok (), b') →
        ∃ o p' next, step p = ok (o, p') ∧ good p' ∧ body x = passed out written o next ∧
          (GoesOn o → ∀ out1 w, view (next out1 w) = (out1, p', b', w)))
    (x₀ : A) (out₀ : Slice deco_core.plan.Stop) (p₀ : deco_core.plan.AscentPlanner) (b₀ : Std.U32)
    (h₀ : view x₀ = (out₀, p₀, b₀, 0#usize)) (hgood : good p₀) :
    loop body x₀ ⦃ outcome out =>
      ∃ stops r, Plans step p₀ b₀.val out₀.val.length stops r ∧
        Reported out₀.val stops r outcome out ⦄ := by
  apply loop.spec_decr_nat (fun x => (view x).2.2.1.val)
    (fun x => good (view x).2.1 ∧ ∃ done : List deco_core.plan.Stop,
      (view x).2.2.2.val = done.length ∧ done.length ≤ out₀.val.length ∧
      (view x).1.val = done ++ out₀.val.drop done.length ∧
      ∀ rest r, Plans step (view x).2.1 (view x).2.2.1.val (out₀.val.length - done.length) rest r →
        Plans step p₀ b₀.val out₀.val.length (done ++ rest) r)
  · intro x hx
    obtain ⟨hg, done, hw, hroom, hout, hplans⟩ := hx
    rcases hv : view x with ⟨out, p, b, written⟩
    rw [hv] at hg hw hout hplans
    simp only at hg hw hout hplans ⊢
    have hlen : out.val.length = out₀.val.length := by rw [hout]; simp; omega
    obtain ⟨hspent, hgo⟩ := hbody x out p b written hv hg
    rcases spend_iteration_eq b with ⟨hb0, hs⟩ | ⟨b', hb', hs⟩
    · rw [hspent hs]
      refine (WP.spec_ok _).mpr ⟨done, .Err .BudgetExceeded, ?_, hroom, hout, rfl⟩
      have := hplans [] _ (by rw [hb0]; exact .spent p _)
      simpa using this
    obtain ⟨o, p', next, hstep, hg', heq, hnext⟩ := hgo b' hs
    rw [heq]
    rw [hb'] at hplans
    unfold passed
    cases o with
    | Err e =>
      refine (WP.spec_ok _).mpr ⟨done, .Err e, ?_, hroom, hout, rfl⟩
      simpa using hplans [] _ (.failed hstep)
    | Ok s =>
    cases s with
    | Working =>
      refine (WP.spec_ok _).mpr ?_
      have hn := hnext (.inl rfl) out written
      simp only [hn]
      exact ⟨⟨hg', done, hw, hroom, hout, fun rest r h => hplans _ _ (.working hstep h)⟩, by omega⟩
    | Surfaced t =>
      step with written_prefix_spec out written (by omega) as ⟨s, hs'⟩
      refine ⟨done, .Ok t, by simpa using hplans [] _ (.surfaced hstep), hroom, hout, ?_⟩
      refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
      simp only [hs', hw, hout, List.take_left']
    | Stop s =>
      step with write_stop_spec out written s as ⟨r, out1, h⟩
      rcases h with ⟨hlt, hset, n, hr, hn⟩ | ⟨hge, hsame, hr⟩
      · subst hr
        refine (WP.spec_ok _).mpr ?_
        have hv' := hnext (.inr ⟨s, rfl⟩) out1 n
        simp only [hv']
        have hroom' : done.length < out₀.val.length := by omega
        refine ⟨hg', ⟨done ++ [s], by simp; omega, by simp; omega, ?_, ?_⟩, by omega⟩
        · rw [hset, hout, hw, List.set_append_right _ _ le_rfl, Nat.sub_self,
            List.drop_eq_getElem_cons hroom', List.set_cons_zero]
          simp
        · intro rest r h
          have h' := hplans (s :: rest) r (by
            have : out₀.val.length - done.length = out₀.val.length - (done ++ [s]).length + 1 := by
              simp; omega
            rw [this]; exact .stop hstep h)
          simpa using h'
      · subst hr
        subst hsame
        refine (WP.spec_ok _).mpr ⟨done, .Err .BufferTooSmall, ?_, hroom, hout, rfl⟩
        have : out₀.val.length - done.length = 0 := by omega
        rw [this] at hplans
        simpa using hplans [] _ (.full hstep)
  · refine ⟨by rw [h₀]; exact hgood, [], ?_⟩
    rw [h₀]
    exact ⟨rfl, Nat.zero_le _, by simp, fun rest r h => by simpa using h⟩

theorem Settled.kept {p p' : deco_core.plan.AscentPlanner} {breath : deco_core.model.Breath}
    {minutes : ℕ} {outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (h : Settled p breath minutes outcome p') : p'.probe.environment = p.probe.environment := by
  rcases h with ⟨stop, after, time, -, hp', hd, -⟩ | ⟨-, hp', -⟩
  · subst hp'; exact hd.environment
  · subst hp'; rfl

/-- A step keeps the dive site. -/
theorem StepTaken.kept {p p' : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (h : StepTaken p gases outcome p') : p'.probe.environment = p.probe.environment := by
  unfold StepTaken at h
  split at h
  · rcases h with h | ⟨-, h⟩
    swap
    · subst h; rfl
    split at h
    · obtain ⟨leg, after, time, -, ht, -, h⟩ := h
      have he := (afterSegment_environment ht)
      rcases h with ⟨-, -, totals, -, hp', -⟩ | ⟨-, g, breath, u, floor, -, -, -, -, h⟩
      · subst hp'; exact he
      rcases h with ⟨-, -, search, -, hp'⟩ | ⟨-, -, -, -, hp'⟩ | ⟨-, -, -, hset⟩
      · subst hp'; exact he
      · subst hp'; exact he
      · exact hset.kept.trans he
    · obtain ⟨finish, t, after, time, ht, -, -, h⟩ := h
      have he := (afterSegment_environment ht)
      rcases h with ⟨-, -, totals, -, hp', -⟩ | ⟨-, -, u, -, h⟩
      · subst hp'; exact he
      rcases h with ⟨-, search, -, hp'⟩ | ⟨-, -, hp'⟩
      · subst hp'; exact he
      · subst hp'; exact he
  · rcases h with ⟨after, -, -, h⟩ | ⟨-, hp', -⟩
    · split at h
      · obtain ⟨-, hp'⟩ := h; subst hp'; rfl
      · obtain ⟨search', -, -, -, hp'⟩ := h; subst hp'; rfl
      · exact h.kept
    · subst hp'; rfl
  · obtain ⟨-, h⟩ := h; subst h; rfl

theorem Started.environment {m : deco_core.model.DecoModel} {start : deco_core.units.Meters}
    {gases : List deco_core.gas.Gas} {c : deco_core.plan.AscentConfig}
    {p : deco_core.plan.AscentPlanner} (h : Started m start gases c p) :
    p.probe.environment = m.environment := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := h
  rcases h with ⟨-, -, -, h⟩ | ⟨-, -, -, g, -, h⟩
  · rw [h]
  · exact h.environment

/-! ### The two planning calls -/

/-- `plan_ascent` starts as `ascent_planner` does, and then loops. -/
theorem plan_ascent_eq (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (gases : Slice deco_core.gas.Gas) (c : deco_core.plan.AscentConfig)
    (out : Slice deco_core.plan.Stop)
    {r : core.result.Result deco_core.plan.AscentPlanner deco_core.error.PlanError}
    (h : deco_core.plan.DecoModel.ascent_planner m start gases c = ok r) :
    (∃ e, r = .Err e ∧
      deco_core.plan.DecoModel.plan_ascent m start gases c out = ok (.Err e, out)) ∨
    ∃ above probe depth time, r = .Ok (plannerOf c above probe deco_core.units.Minutes.ZERO depth
        time none) ∧
      deco_core.plan.DecoModel.plan_ascent m start gases c out =
        deco_core.plan.DecoModel.plan_ascent_loop0 gases
        c.max_iterations c.max_stop_minutes c.stop_interval c.ascent_rate c.max_ppo2 c.last_stop
        c.gas_switch_tolerance c.surfacing_rate c.rate_zones
        c.rate_zone_count c.min_ppo2 c.gas_switch_minutes c.require_below_ceiling c.setpoint_changes
        c.setpoint_change_count c.break_on_minutes c.break_off_minutes c.break_above_ppo2 out above
        m.environment probe c.max_iterations 0#usize deco_core.units.Minutes.ZERO depth time
        none := by
  unfold deco_core.plan.DecoModel.ascent_planner at h
  unfold deco_core.plan.DecoModel.plan_ascent
  simp only [deco_core.model.DecoModel.impl.environment, bind_ok] at h ⊢
  obtain ⟨r1, h1, h⟩ := bind_eq_ok h
  simp only [h1, bind_ok]
  cases r1 with
  | Err e =>
    simp only [result_branch_err, bind_ok, planner_error_from] at h ⊢
    exact .inl ⟨_, (RustM.ok_injective h).symm, rfl⟩
  | Ok u =>
  simp only [result_branch_ok, bind_ok] at h ⊢
  obtain ⟨r1, h1, h⟩ := bind_eq_ok h
  simp only [h1, bind_ok]
  cases r1 with
  | Err e =>
    simp only [result_branch_err, bind_ok, planner_error_from] at h ⊢
    exact .inl ⟨_, (RustM.ok_injective h).symm, rfl⟩
  | Ok u =>
  simp only [result_branch_ok, bind_ok] at h ⊢
  obtain ⟨r1, h1, h⟩ := bind_eq_ok h
  simp only [h1, bind_ok]
  cases r1 with
  | Err e =>
    simp only [result_branch_err, bind_ok, planner_error_from] at h ⊢
    exact .inl ⟨_, (RustM.ok_injective h).symm, rfl⟩
  | Ok u =>
  simp only [result_branch_ok, bind_ok] at h ⊢
  obtain ⟨ceil, h1, h⟩ := bind_eq_ok h
  simp only [h1, bind_ok]
  obtain ⟨above, h1, h⟩ := bind_eq_ok h
  simp only [h1, bind_ok]
  cases above with
  | true =>
    simp only [ite_true] at h ⊢
    cases hreq : c.require_below_ceiling with
    | true =>
      simp only [hreq, ite_true] at h ⊢
      exact .inl ⟨_, (RustM.ok_injective h).symm, rfl⟩
    | false =>
    simp only [hreq, Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨empty, h1, h⟩ := bind_eq_ok h
    simp only [h1, bind_ok]
    cases empty with
    | true =>
      simp only [ite_true] at h ⊢
      exact .inl ⟨_, (RustM.ok_injective h).symm, rfl⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨b1, h1, h⟩ := bind_eq_ok h
    obtain ⟨hb1, h⟩ := massert_eq_ok h
    simp only [h1, bind_ok, massert, hb1, ite_true]
    obtain ⟨⟨r1, probe⟩, h1, h⟩ := bind_eq_ok h
    simp only [h1, bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    cases r1 with
    | Err e =>
      simp only [result_branch_err, bind_ok, result_from_residual] at h ⊢
      exact .inl ⟨_, (RustM.ok_injective h).symm, rfl⟩
    | Ok val =>
    obtain ⟨depth, time⟩ := val
    simp only [result_branch_ok, bind_ok, uncurry_apply_pair] at h ⊢
    exact .inr ⟨_, probe, depth, time, (RustM.ok_injective h).symm, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨empty, h1, h⟩ := bind_eq_ok h
    simp only [h1, bind_ok]
    cases empty with
    | true =>
      simp only [ite_true] at h ⊢
      exact .inl ⟨_, (RustM.ok_injective h).symm, rfl⟩
    | false =>
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨b1, h1, h⟩ := bind_eq_ok h
    obtain ⟨hb1, h⟩ := massert_eq_ok h
    simp only [h1, bind_ok, massert, hb1, ite_true]
    obtain ⟨⟨r1, probe⟩, h1, h⟩ := bind_eq_ok h
    simp only [h1, bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    cases r1 with
    | Err e =>
      simp only [result_branch_err, bind_ok, result_from_residual] at h ⊢
      exact .inl ⟨_, (RustM.ok_injective h).symm, rfl⟩
    | Ok val =>
    obtain ⟨depth, time⟩ := val
    simp only [result_branch_ok, bind_ok, uncurry_apply_pair] at h ⊢
    exact .inr ⟨_, probe, depth, time, (RustM.ok_injective h).symm, rfl⟩

/-- `DecoModel::plan_ascent`. It never panics. It returns the error `ascent_planner`
returns, or works out the plan that planner gives a step at a time, spending one unit of
`max_iterations` on each step. -/
theorem plan_ascent_spec (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g)
    (c : deco_core.plan.AscentConfig) (hv : StartValid m) (out : Slice deco_core.plan.Stop) :
    deco_core.plan.DecoModel.plan_ascent m start gases c out ⦃ outcome out' =>
      (∃ p stops r, deco_core.plan.DecoModel.ascent_planner m start gases c = ok (.Ok p) ∧
        Started m start gases.val c p ∧ PlannerValid p ∧
        Plans (fun p => deco_core.plan.AscentPlanner.step p gases) p c.max_iterations.val
          out.val.length stops r ∧ Reported out.val stops r outcome out') ∨
      (∃ e, deco_core.plan.DecoModel.ascent_planner m start gases c = ok (.Err e) ∧
        outcome = .Err e ∧ out' = out) ⦄ := by
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists (ascent_planner_spec m start gases hg c hv)
  rcases plan_ascent_eq m start gases c out hr with
    ⟨e, he, heq⟩ | ⟨above, probe, depth, time, he, heq⟩
  · rw [heq]
    subst he
    exact (WP.spec_ok _).mpr (Or.inr ⟨e, hr, rfl, rfl⟩)
  subst he
  rcases hp with ⟨p, h, hstarted, hvalid⟩ | ⟨e, h⟩
  swap
  · cases h
  cases h
  rw [heq]
  unfold deco_core.plan.DecoModel.plan_ascent_loop0
  refine WP.spec_mono (planning_loop_spec _ (fun p => deco_core.plan.AscentPlanner.step p gases)
    (fun p => PlannerValid p ∧ p.probe.environment = m.environment)
    (fun x => (x.1, plannerOf c above x.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
      x.2.2.2.2.2.2.2, x.2.2.1, x.2.2.2.1)) ?_ _ out _ c.max_iterations rfl
    ⟨hvalid, hstarted.environment⟩) ?_
  swap
  · rintro ⟨outcome, out'⟩ ⟨stops, r, h1, h2⟩
    exact Or.inl ⟨_, stops, r, hr, hstarted, hvalid, h1, h2⟩
  rintro ⟨out1, probe1, b1, w1, stop1, depth1, time1, searching1⟩ _ p b w hview ⟨hgood, henv⟩
  simp only [Prod.mk.injEq] at hview
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hview
  simp only
  constructor
  · intro hs
    unfold deco_core.plan.DecoModel.plan_ascent_loop0.body
    simp only [hs, bind_ok, uncurry_apply_pair, result_branch_err, result_from_residual]
  · intro b' hs
    obtain ⟨⟨o, p'⟩, hstep, h⟩ := WP.spec_imp_exists (step_spec _ hgood gases hg)
    simp only [WP.uncurry'] at h
    obtain ⟨htaken, hgood', -⟩ := h
    obtain ⟨searching', hp', heq⟩ := pass_eq_step gases c above probe1 stop1 time1 depth1 searching1
      out1 w1 b1 b' hs hstep
    have henv' : probe1.environment = m.environment := henv
    rw [henv'] at heq
    exact ⟨o, p', _, hstep, ⟨hgood', htaken.kept.trans henv⟩, heq,
      fun hgo out2 w2 => by rw [hp' hgo]; rfl⟩

/-- `DecoModel::plan_loop_ascent`: the same, on a rebreather. -/
theorem plan_loop_ascent_spec (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (deep : deco_core.ccr.Rebreather) (hdeep : LoopValid deep) (c : deco_core.plan.AscentConfig)
    (hv : StartValid m) (out : Slice deco_core.plan.Stop) :
    deco_core.plan.DecoModel.plan_loop_ascent m start deep c out ⦃ outcome out' =>
      (∃ p stops r, deco_core.plan.DecoModel.loop_ascent_planner m start deep c = ok (.Ok p) ∧
        LoopStarted m start deep c p ∧ PlannerValid p ∧
        Plans deco_core.plan.LoopAscentPlanner.step p c.max_iterations.val out.val.length stops r ∧
        Reported out.val stops r outcome out') ∨
      (∃ e, deco_core.plan.DecoModel.loop_ascent_planner m start deep c = ok (.Err e) ∧
        outcome = .Err e ∧ out' = out) ⦄ := by
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists (loop_ascent_planner_spec m start deep hdeep c hv)
  unfold deco_core.plan.DecoModel.plan_loop_ascent
  simp only [hr, bind_ok]
  rcases hp with ⟨p, rfl, hstarted, hvalid⟩ | ⟨e, rfl⟩
  swap
  · simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨e, rfl, rfl, rfl⟩)
  simp only [result_branch_ok, bind_ok]
  unfold deco_core.plan.DecoModel.plan_loop_ascent_loop
  refine WP.spec_mono (planning_loop_spec _ deco_core.plan.LoopAscentPlanner.step PlannerValid
    (fun x => x) ?_ _ out p c.max_iterations rfl hvalid) ?_
  swap
  · rintro ⟨outcome, out'⟩ ⟨stops, r, h1, h2⟩
    exact Or.inl ⟨p, stops, r, rfl, hstarted, hvalid, h1, h2⟩
  rintro ⟨out1, p1, b1, w1⟩ _ p b w hview hgood
  simp only [Prod.mk.injEq] at hview
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hview
  simp only
  unfold deco_core.plan.DecoModel.plan_loop_ascent_loop.body
  constructor
  · intro hs
    simp only [hs, bind_ok, uncurry_apply_pair, result_branch_err, result_from_residual]
  · intro b' hs
    obtain ⟨⟨o, p'⟩, hstep, h⟩ := WP.spec_imp_exists (loop_step_spec _ hgood)
    simp only [WP.uncurry'] at h
    refine ⟨o, p', fun out w => (out, p', b', w), hstep, h.2.1, ?_, fun _ _ _ => rfl⟩
    simp only [hs, hstep, bind_ok, uncurry_apply_pair, result_branch_ok]
    unfold passed
    cases o with
    | Err e => simp only [result_branch_err, bind_ok, result_from_residual]
    | Ok s =>
    cases s with
    | Working => simp only [result_branch_ok, bind_ok]
    | Stop s =>
      simp only [result_branch_ok, bind_ok]
      refine congrArg _ (funext fun x => ?_)
      obtain ⟨r, out2⟩ := x
      cases r <;> simp only [uncurry_apply_pair, result_branch_ok, result_branch_err, bind_ok,
        result_from_residual]
    | Surfaced t =>
      simp only [result_branch_ok, bind_ok, core.slice.Slice.len,
        rust_primitives.slice.slice_length, deco_core.plan.AscentSummary.of]
      by_cases hle : w1 ≤ Slice.len out1
      · simp only [massert, hle, ite_true, bind_ok]
      · unfold deco_core.plan.written_prefix
        simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, massert, hle,
          ite_false, bind_ok]
        simp

end DecoLink
