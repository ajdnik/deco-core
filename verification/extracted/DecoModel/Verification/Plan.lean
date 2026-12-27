import DecoModel.Verification.Start

/-!
# The planners that plan at one call

`plan_ascent` and `plan_loop_ascent` start a step planner and hand it to
`AscentPlanner::run`, which calls `step` until the diver has surfaced. `run_spec` says
that this works out the plan the steps give, for which `step_spec` holds at every step.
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

/-- Calling `step` leads from the first planner to the second, and it has not surfaced or
failed on the way. -/
inductive Leads (step : deco_core.plan.AscentPlanner →
    RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
      deco_core.plan.AscentPlanner)) :
    deco_core.plan.AscentPlanner → deco_core.plan.AscentPlanner → Prop
  | here (p) : Leads step p p
  | step {p p' q o} : step p = ok (o, p') → GoesOn o → Leads step p' q → Leads step p q

/-- Calling `step` on `p` again and again surfaces in the end, with the totals `t`, and
leaves the planner `p'`. -/
def Surfaces (step : deco_core.plan.AscentPlanner →
    RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
      deco_core.plan.AscentPlanner)) (p : deco_core.plan.AscentPlanner)
    (t : deco_core.plan.AscentTotals) (p' : deco_core.plan.AscentPlanner) : Prop :=
  ∃ q, Leads step p q ∧ step q = ok (.Ok (.Surfaced t), p')

/-! ### The loop -/

/-- `AscentPlanner::run`: it works out the plan that `step` gives, spending one unit of
`max_iterations` on each step. `good` holds of the planner it starts from, and `step`
keeps it. -/
theorem run_spec (gases : Slice deco_core.gas.Gas) (good : deco_core.plan.AscentPlanner → Prop)
    (hstep : ∀ p, good p → ∃ o p',
      deco_core.plan.AscentPlanner.step p gases = ok (o, p') ∧ good p')
    (p₀ : deco_core.plan.AscentPlanner) (hgood : good p₀) (out₀ : Slice deco_core.plan.Stop) :
    deco_core.plan.AscentPlanner.run p₀ gases out₀ ⦃ outcome out p' =>
      ∃ stops r, Plans (fun p => deco_core.plan.AscentPlanner.step p gases) p₀
          p₀.config.max_iterations.val out₀.val.length stops r ∧
        Reported out₀.val stops r outcome out ∧ good p' ∧
        ∀ t, r = .Ok t →
          Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p₀ t p' ⦄ := by
  unfold deco_core.plan.AscentPlanner.run deco_core.plan.AscentPlanner.run_loop
  apply loop.spec_decr_nat (fun x => x.2.2.1.val)
    (fun x => good x.1 ∧ ∃ done : List deco_core.plan.Stop,
      x.2.2.2.val = done.length ∧ done.length ≤ out₀.val.length ∧
      x.2.1.val = done ++ out₀.val.drop done.length ∧
      (∀ rest r, Plans (fun p => deco_core.plan.AscentPlanner.step p gases) x.1 x.2.2.1.val
          (out₀.val.length - done.length) rest r →
        Plans (fun p => deco_core.plan.AscentPlanner.step p gases) p₀
          p₀.config.max_iterations.val out₀.val.length (done ++ rest) r) ∧
      ∀ q, Leads (fun p => deco_core.plan.AscentPlanner.step p gases) x.1 q →
        Leads (fun p => deco_core.plan.AscentPlanner.step p gases) p₀ q)
  · rintro ⟨p, out, b, written⟩ ⟨hg, done, hw, hroom, hout, hplans, hleads⟩
    simp only at hg hw hout hplans hleads ⊢
    have hlen : out.val.length = out₀.val.length := by rw [hout]; simp; omega
    unfold deco_core.plan.AscentPlanner.run_loop.body
    rcases spend_iteration_eq b with ⟨hb0, hs⟩ | ⟨b', hb', hs⟩
    · simp only [hs, bind_ok, uncurry_apply_pair, result_branch_err, result_from_residual]
      refine (WP.spec_ok _).mpr ⟨done, .Err .BudgetExceeded, ?_, ⟨hroom, hout, rfl⟩, hg,
        fun t h => by cases h⟩
      have := hplans [] _ (by rw [hb0]; exact .spent p _)
      simpa using this
    obtain ⟨o, p', hstep, hg'⟩ := hstep p hg
    rw [hb'] at hplans
    simp only [hs, hstep, bind_ok, uncurry_apply_pair, result_branch_ok]
    cases o with
    | Err e =>
      simp only [result_branch_err, bind_ok, result_from_residual]
      refine (WP.spec_ok _).mpr ⟨done, .Err e, ?_, ⟨hroom, hout, rfl⟩, hg',
        fun t h => by cases h⟩
      simpa using hplans [] _ (.failed hstep)
    | Ok s =>
    simp only [result_branch_ok, bind_ok]
    cases s with
    | Working =>
      refine (WP.spec_ok _).mpr ?_
      simp only
      exact ⟨⟨hg', done, hw, hroom, hout, fun rest r h => hplans _ _ (.working hstep h),
        fun q h => hleads q (.step hstep (.inl rfl) h)⟩, by omega⟩
    | Surfaced t =>
      have hle : written ≤ Slice.len out := by
        have hn : (Slice.len out).val = out.val.length := by simp
        rw [UScalar.le_equiv, hn]; omega
      simp only [core.slice.Slice.len, rust_primitives.slice.slice_length,
        deco_core.plan.AscentSummary.of, massert, hle, ite_true, bind_ok]
      step with written_prefix_spec out written (by omega) as ⟨s, hs'⟩
      refine ⟨done, .Ok t, by simpa using hplans [] _ (.surfaced hstep),
        ⟨hroom, hout, _, rfl, ?_, rfl, rfl, rfl⟩, hg', fun t' h => ?_⟩
      swap
      · cases h
        exact ⟨p, hleads p (.here p), hstep⟩
      simp only [hs', hw, hout, List.take_left']
    | Stop s =>
      step with write_stop_spec out written s as ⟨r, out1, h⟩
      rcases h with ⟨hlt, hset, n, hr, hn⟩ | ⟨hge, hsame, hr⟩
      · subst hr
        simp only [result_branch_ok, bind_ok]
        refine (WP.spec_ok _).mpr ?_
        simp only
        have hroom' : done.length < out₀.val.length := by omega
        refine ⟨hg', ⟨done ++ [s], by simp; omega, by simp; omega, ?_, ?_,
          fun q h => hleads q (.step hstep (.inr ⟨s, rfl⟩) h)⟩, by omega⟩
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
        simp only [result_branch_err, bind_ok, result_from_residual]
        refine (WP.spec_ok _).mpr ⟨done, .Err .BufferTooSmall, ?_, ⟨hroom, hout, rfl⟩,
          hg', fun t h => by cases h⟩
        have : out₀.val.length - done.length = 0 := by omega
        rw [this] at hplans
        simpa using hplans [] _ (.full hstep)
  · exact ⟨hgood, [], rfl, Nat.zero_le _, by simp, fun rest r h => by simpa using h,
      fun _ h => h⟩

/-! ### The two planning calls -/

/-- What follows a call may use all that is known of what it returned. -/
theorem returned_bind {α β : Type} {x : RustM α} {k : α → RustM β} {P : α → Prop} {Q : β → Prop}
    (hx : x ⦃ P ⦄) (hk : ∀ a, P a → k a ⦃ Q ⦄) : (do let a ← x; k a) ⦃ Q ⦄ := by
  obtain ⟨a, ha, hp⟩ := WP.spec_imp_exists hx
  rw [ha, bind_ok]
  exact hk a hp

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
  unfold deco_core.plan.DecoModel.plan_ascent
  simp only [hr, bind_ok]
  rcases hp with ⟨p, rfl, hstarted, hvalid⟩ | ⟨e, rfl⟩
  swap
  · simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨e, rfl, rfl, rfl⟩)
  simp only [result_branch_ok, bind_ok]
  have hc : p.config = c := hstarted.2.2.2.2.1
  refine returned_bind (run_spec gases PlannerValid (fun p hp => ?_) p hvalid out) ?_
  · obtain ⟨⟨o, p'⟩, hstep, h⟩ := WP.spec_imp_exists (step_spec p hp gases hg)
    exact ⟨o, p', hstep, h.2.1⟩
  · rintro ⟨outcome, out', p'⟩ ⟨stops, r, h1, h2, -⟩
    rw [hc] at h1
    exact (WP.spec_ok _).mpr (Or.inl ⟨p, stops, r, rfl, hstarted, hvalid, h1, h2⟩)

/-- A loop planner's step is the planner's step with no gases to choose from. -/
theorem loop_step_eq : (fun p => deco_core.plan.AscentPlanner.step p
    (Array.to_slice (Std.Array.empty deco_core.gas.Gas))) =
    deco_core.plan.LoopAscentPlanner.step := by
  funext p
  unfold deco_core.plan.LoopAscentPlanner.step
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice, bind_ok]
  cases deco_core.plan.AscentPlanner.step p _ with
  | ret x =>
    obtain ⟨r, ap⟩ := x
    simp
  | vis e k =>
    simp only [bind_vis]
    refine congrArg _ (funext fun x => ?_)
    cases e with
    | fail e => exact x.elim
  | div => simp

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
  simp only [result_branch_ok, core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
    bind_ok]
  have hc : p.config = c := hstarted.2.2.2.1
  refine returned_bind (run_spec _ PlannerValid (fun p hp => ?_) p hvalid out) ?_
  · obtain ⟨⟨o, p'⟩, hstep, h⟩ := WP.spec_imp_exists (loop_step_spec p hp)
    rw [← loop_step_eq] at hstep
    exact ⟨o, p', hstep, h.2.1⟩
  · rintro ⟨outcome, out', p'⟩ ⟨stops, r, h1, h2, -⟩
    rw [loop_step_eq, hc] at h1
    exact (WP.spec_ok _).mpr (Or.inl ⟨p, stops, r, rfl, hstarted, hvalid, h1, h2⟩)

end DecoLink
