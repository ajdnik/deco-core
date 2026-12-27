import DecoModel.Verification.Travel

/-!
# One step of the planner

`AscentPlanner::step` as a whole. `step_spec` starts from any planner that is valid
and leaves a valid one, so it holds for every call of a plan, however many there are.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### One step of the planner -/

theorem searchValid_of_init {s : deco_core.plan.HoldSearch} {cap : ℕ} (hcap : 0 < cap)
    (h : searchOf s = DecoSpec.HoldSearch.init) : SearchValid s cap := by
  obtain ⟨lo, hi, trial⟩ := s
  unfold searchOf DecoSpec.HoldSearch.init at h
  simp only [DecoSpec.HoldSearch.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases hi with
  | some x => simp at h2
  | none => exact ⟨by simp only; omega, by simp, by simp only; omega, by simp⟩

/-- What a planner is after `settle`. -/
theorem Settled.valid {p p' : deco_core.plan.AscentPlanner} {breath : deco_core.model.Breath}
    {minutes : ℕ} {outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (hp : PlannerValid p) (h : Settled p breath minutes outcome p') :
    PlannerValid p' ∧ p'.depth.val ≤ p.depth.val := by
  have hst := hp.stop_time
  rcases h with ⟨stop, after, time, -, hp', -, hv, ht, -⟩ | ⟨-, hp', -⟩
  · subst hp'
    exact ⟨⟨hv, hp.config, hp.below_surface, hp.depth, by simp only; omega, hp.travel_time, hp.loop,
      fun _ _ _ _ h => by cases h⟩, le_rfl⟩
  · subst hp'; exact ⟨hp, le_rfl⟩

theorem arrivedAt_valid {p : deco_core.plan.AscentPlanner} (hp : PlannerValid p)
    {segment : ℤ → ℕ → DecoSpec.Segment} {finish : deco_core.units.Meters}
    {t time : deco_core.units.Minutes} {after : deco_core.model.DecoModel}
    (h : LegTaken p segment finish t after) (ht : 0 ≤ time.val) (phase : deco_core.plan.Phase)
    (hphase : ∀ breath nextUp floor search, phase = .Hold breath nextUp floor search →
      BreathValid breath ∧ floor.val ≤ 20160 ∧ SearchValid search p.config.max_stop_minutes.val) :
    PlannerValid (arrivedAt p finish time after phase) :=
  ⟨h.valid, hp.config, h.below_surface, h.up.trans hp.depth, hp.stop_time, ht, hp.loop, hphase⟩

theorem Travelled.valid {p p' : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (hp : PlannerValid p) (hg : ∀ g ∈ gases, GasValid g) (h : Travelled p gases outcome p') :
    PlannerValid p' ∧ p'.depth.val ≤ p.depth.val := by
  have hcap := hp.config.cap
  have hswitch := hp.config.switch
  have htt := hp.travel_time
  obtain ⟨leg, after, time, -, htaken, htime, h⟩ := h
  have h0 : 0 ≤ leg.duration.val := by
    rw [htaken.time]
    exact (timeForFx_range _ _ (rateAt_pos p.config hp.config _)
      (by have := hp.depth; have := htaken.below_surface; omega)).1
  have ht : 0 ≤ time.val := by omega
  have hup := htaken.up
  rcases h with ⟨-, -, totals, -, hp', -⟩ | ⟨hpos, g, breath, u, floor, hbest, hs, -, hfloor, h⟩
  · subst hp'
    exact ⟨arrivedAt_valid hp htaken ht _ (fun _ _ _ _ h => by cases h), hup⟩
  rcases h with ⟨-, -, search, hsearch, hp'⟩ | ⟨-, -, -, -, hp'⟩ | ⟨-, -, -, hset⟩
  · subst hp'
    refine ⟨arrivedAt_valid hp htaken ht _ ?_, hup⟩
    intro b n f s h
    cases h
    refine ⟨hs.valid hp.config hg (bestGas_spec hbest).1, ?_,
      searchValid_of_init hp.config.cap_pos hsearch⟩
    rw [hfloor]; split_ifs; exacts [by simp, by omega]
  · subst hp'
    exact ⟨arrivedAt_valid hp htaken ht _ (fun _ _ _ _ h => by cases h), hup⟩
  · have := hset.valid (arrivedAt_valid hp htaken ht .Travel fun _ _ _ _ h => by cases h)
    exact ⟨this.1, this.2.trans hup⟩

theorem LoopTravelled.valid {p p' : deco_core.plan.AscentPlanner} {deep : deco_core.ccr.Rebreather}
    {outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (hp : PlannerValid p) (hdeep : LoopValid deep) (h : LoopTravelled p deep outcome p') :
    PlannerValid p' ∧ p'.depth.val ≤ p.depth.val := by
  have htt := hp.travel_time
  obtain ⟨finish, t, after, time, htaken, -, htime, h⟩ := h
  have h0 : 0 ≤ t.val := by
    rw [htaken.time]
    exact (timeForFx_range _ _ (rateAt_pos p.config hp.config _)
      (by have := hp.depth; have := htaken.below_surface; omega)).1
  have ht : 0 ≤ time.val := by omega
  have hup := htaken.up
  rcases h with ⟨-, -, totals, -, hp', -⟩ | ⟨hpos, -, u, -, h⟩
  · subst hp'
    exact ⟨arrivedAt_valid hp htaken ht _ (fun _ _ _ _ h => by cases h), hup⟩
  rcases h with ⟨-, search, hsearch, hp'⟩ | ⟨-, -, hp'⟩
  · subst hp'
    refine ⟨arrivedAt_valid hp htaken ht _ ?_, hup⟩
    intro b n f s h
    cases h
    exact ⟨loopAt_valid p.config hp.config deep hdeep _, by simp,
      searchValid_of_init hp.config.cap_pos hsearch⟩
  · subst hp'
    exact ⟨arrivedAt_valid hp htaken ht _ (fun _ _ _ _ h => by cases h), hup⟩

theorem Tried.valid {p p' : deco_core.plan.AscentPlanner} {breath : deco_core.model.Breath}
    {nextUp : deco_core.units.Meters} {floor : Std.U32} {search : deco_core.plan.HoldSearch}
    {outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (hp : PlannerValid p) (hb : BreathValid breath) (hf : floor.val ≤ 20160)
    (h : Tried p breath nextUp floor search outcome p') :
    PlannerValid p' ∧ p'.depth.val ≤ p.depth.val := by
  rcases h with ⟨after, -, -, h⟩ | ⟨-, hp', -⟩
  · split at h
    · obtain ⟨-, hp'⟩ := h; subst hp'; exact ⟨hp, le_rfl⟩
    · obtain ⟨search', -, hs, -, hp'⟩ := h
      subst hp'
      refine ⟨⟨hp.probe, hp.config, hp.below_surface, hp.depth, hp.stop_time, hp.travel_time,
        hp.loop, ?_⟩, le_rfl⟩
      intro b n f s h
      cases h
      exact ⟨hb, hf, hs⟩
    · exact h.valid hp
  · subst hp'; exact ⟨hp, le_rfl⟩

/-- What one call of `AscentPlanner::step` may do: in each phase what `DecoSpec` has the
planner do there, or an error. -/
def StepTaken (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  match p.phase with
  | .Travel => (match p.ccr with
      | none => Travelled p gases outcome p'
      | some deep => LoopTravelled p deep outcome p') ∨ ((∃ e, outcome = .Err e) ∧ p' = p)
  | .Hold breath nextUp floor search => Tried p breath nextUp floor search outcome p'
  | .Surfaced totals => outcome = .Ok (.Surfaced totals) ∧ p' = p

/-- `AscentPlanner::step`. It never panics, and leaves a planner it can be called on
again, no deeper than it was. -/
theorem step_spec (p : deco_core.plan.AscentPlanner) (hp : PlannerValid p)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g) :
    deco_core.plan.AscentPlanner.step p gases ⦃ outcome p' =>
      StepTaken p gases.val outcome p' ∧ PlannerValid p' ∧ p'.depth.val ≤ p.depth.val ⦄ := by
  unfold deco_core.plan.AscentPlanner.step StepTaken
  cases hphase : p.phase with
  | Travel =>
    cases hl : p.ccr with
    | none =>
      refine WP.spec_mono (travel_spec p hp gases hg) ?_
      rintro ⟨outcome, p'⟩ h
      simp only [WP.uncurry'] at h ⊢
      refine ⟨h, ?_⟩
      rcases h with h | ⟨-, h⟩
      · exact h.valid hp hg
      · subst h; exact ⟨hp, le_rfl⟩
    | some deep =>
      have hdeep := hp.loop deep hl
      refine WP.spec_mono (travel_loop_spec p hp deep hdeep) ?_
      rintro ⟨outcome, p'⟩ h
      simp only [WP.uncurry'] at h ⊢
      refine ⟨h, ?_⟩
      rcases h with h | ⟨-, h⟩
      · exact h.valid hp hdeep
      · subst h; exact ⟨hp, le_rfl⟩
  | Hold breath nextUp floor search =>
    obtain ⟨hb, hf, hs⟩ := hp.hold _ _ _ _ hphase
    refine WP.spec_mono (try_hold_spec p hp.probe hp.below_surface hp.config.cap breath hb nextUp
      floor hf search hs) ?_
    rintro ⟨outcome, p'⟩ h
    simp only [WP.uncurry'] at h ⊢
    exact ⟨h, h.valid hp hb hf⟩
  | Surfaced totals =>
    exact (WP.spec_ok _).mpr ⟨⟨rfl, rfl⟩, hp, le_rfl⟩

/-- `LoopAscentPlanner::step`: the same step, with no gases to choose from. -/
theorem loop_step_spec (p : deco_core.plan.LoopAscentPlanner) (hp : PlannerValid p) :
    deco_core.plan.LoopAscentPlanner.step p ⦃ outcome p' =>
      StepTaken p [] outcome p' ∧ PlannerValid p' ∧ p'.depth.val ≤ p.depth.val ⦄ := by
  have hnil : (Array.to_slice (Std.Array.empty deco_core.gas.Gas)).val = [] := by
    simp [Array.to_slice, Std.Array.empty]
  unfold deco_core.plan.LoopAscentPlanner.step
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice, bind_ok]
  have h := step_spec p hp (Array.to_slice (Std.Array.empty deco_core.gas.Gas))
    (by rw [hnil]; simp)
  rw [hnil] at h
  step with h as ⟨outcome, p', h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

end DecoLink
