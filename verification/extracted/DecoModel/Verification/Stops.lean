import DecoModel.Verification.Depth
import DecoSpec.HoldSearch

/-!
# The planner's stops

The half of `AscentPlanner::step` that holds a stop: one step of the search for the
shortest hold (`try_hold`), and the stop itself (`settle`), on a gas, a gas with
breaks, or a loop. `Travel.lean` has the other half.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### The stop search -/

/-- The planner's search as `DecoSpec` models it. -/
def searchOf (s : deco_core.plan.HoldSearch) : DecoSpec.HoldSearch :=
  ⟨s.lo.val, _root_.Option.map (fun x : Std.U32 => x.val) s.hi, s.trial.val⟩

/-- What every search the planner makes keeps: the trial is a minute or more, longer
than the longest hold that failed and shorter than the shortest that cleared. -/
structure SearchValid (s : deco_core.plan.HoldSearch) (cap : ℕ) : Prop where
  above : s.lo.val < s.trial.val
  below : ∀ h ∈ s.hi, s.trial.val < h.val
  capped : s.trial.val ≤ cap
  closed : ∀ h ∈ s.hi, h.val ≤ cap

theorem searchOf_new : deco_core.plan.HoldSearch.new ⦃ s =>
    searchOf s = DecoSpec.HoldSearch.init ∧ ∀ cap, 1 ≤ cap → SearchValid s cap ⦄ := by
  unfold deco_core.plan.HoldSearch.new
  apply WP.spec_ok _ |>.mpr
  refine ⟨by simp [searchOf, DecoSpec.HoldSearch.init], fun cap h => ⟨by simp, by simp, by simpa, by simp⟩⟩

theorem next_trial_spec (minutes cap : Std.U32) :
    deco_core.plan.next_trial minutes cap ⦃ r =>
      (DecoSpec.nextTrial minutes.val cap.val = none ∧ r = .Err .StopTooLong) ∨
        ∃ t, DecoSpec.nextTrial minutes.val cap.val = some t.val ∧ r = .Ok t ⦄ := by
  have h1 : (1#u32 : Std.U32).val = 1 := by simp
  have h2 : (2#u32 : Std.U32).val = 2 := by simp
  have hcap : cap.val < 2 ^ 32 := by scalar_tac
  unfold deco_core.plan.next_trial DecoSpec.nextTrial
  by_cases h : cap.val ≤ minutes.val
  · have h' : minutes ≥ cap := by scalar_tac
    simp only [h, h', ite_true, WP.spec_ok]
    exact .inl ⟨trivial, trivial⟩
  · have h' : ¬ minutes ≥ cap := by scalar_tac
    simp only [h, h', ite_false]
    have hmul : core.num.U32.saturating_mul minutes 2#u32 ⦃ r =>
        r.val = min (2 * minutes.val) (2 ^ 32 - 1) ⦄ := by
      have hmax : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      unfold core.num.U32.saturating_mul rust_primitives.arithmetic.saturating_mul_u32
      apply WP.spec_ok _ |>.mpr
      change (BitVec.ofNat 32 (min (UScalar.max .U32) (minutes.val * (2#u32 : Std.U32).val))).toNat = _
      rw [BitVec.toNat_ofNat, hmax, h2, min_comm, mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    step with hmul as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨n, hn⟩
    have hg : n > minutes := by scalar_tac
    have hl : n ≤ cap := by scalar_tac
    simp only [massert, hg, hl, ite_true]
    refine spec_ok_bind (spec_ok_bind (WP.spec_ok _ |>.mpr (.inr ⟨n, ?_, rfl⟩)))
    congr 1; omega

/-- `HoldSearch::advance` is `DecoSpec`'s. -/
theorem advance_spec (s : deco_core.plan.HoldSearch) (cleared : Bool) (cap : Std.U32)
    (hs : SearchValid s cap.val) :
    deco_core.plan.HoldSearch.advance s cleared cap ⦃ r s' =>
      (∃ m, (searchOf s).advance cleared cap.val = .settled m.val ∧ r = .Ok (some m) ∧
          0 < m.val ∧ m.val ≤ cap.val) ∨
        ((searchOf s).advance cleared cap.val = .next (searchOf s') ∧ r = .Ok none ∧
          SearchValid s' cap.val) ∨
        ((searchOf s).advance cleared cap.val = .tooLong ∧ r = .Err .StopTooLong) ⦄ := by
  obtain ⟨lo, hi, trial⟩ := s
  obtain ⟨h1, h2, h3, hcap⟩ := hs
  simp only at h1 h2 h3 hcap
  -- The bracket is closed below at `a` and above at `h`.
  have bracket : ∀ (a h trial : Std.U32) (hah : a.val < h.val), h.val ≤ cap.val →
      (do
        let gap ← core.num.U32.saturating_sub h a
        massert (gap >= 1#u32)
        if gap <= 1#u32 then
          ok (core.result.Result.Ok (some h), ⟨a, some h, trial⟩)
        else do
          let i1 ← gap / 2#u32
          let i2 ← core.num.U32.saturating_add a i1
          ok (core.result.Result.Ok none, ⟨a, some h, i2⟩) :
        RustM (core.result.Result (core.option.Option Std.U32) deco_core.error.PlanError ×
          deco_core.plan.HoldSearch)) ⦃ r s' =>
        (h.val - a.val ≤ 1 ∧ r = .Ok (some h)) ∨
          (¬ h.val - a.val ≤ 1 ∧ r = .Ok none ∧
            searchOf s' = ⟨a.val, some h.val, DecoSpec.bisectTrial a.val h.val⟩ ∧
            SearchValid s' cap.val) ⦄ := by
    intro a h trial hah hcap
    have hh : h.val < 2 ^ 32 := by scalar_tac
    step as ⟨gap, hgap⟩
    have hge : gap >= 1#u32 := by scalar_tac
    simp only [massert, hge, ite_true]
    refine spec_ok_bind ?_
    by_cases hw : h.val - a.val ≤ 1
    · have hw' : gap <= 1#u32 := by scalar_tac
      simp only [hw', ite_true, WP.spec_ok]
      exact .inl ⟨hw, rfl⟩
    · have hw' : ¬ gap <= 1#u32 := by scalar_tac
      simp only [hw', ite_false]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = DecoSpec.bisectTrial a.val h.val := by
        unfold DecoSpec.bisectTrial; omega
      have hb := DecoSpec.bisectTrial_between a.val h.val (by omega)
      rw [← hi2'] at hb
      refine .inr ⟨hw, by rw [← hi2']; rfl, hb.1, ?_, by simp only; omega, ?_⟩
      all_goals
        intro x hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        subst hx
      · exact hb.2
      · exact hcap
  unfold deco_core.plan.HoldSearch.advance DecoSpec.HoldSearch.advance
  cases cleared with
  | true =>
    simp only [ite_true, bind_ok, searchOf]
    refine WP.spec_mono (bracket lo trial trial h1 h3) ?_
    rintro ⟨r, s'⟩ h
    simp only [WP.uncurry'] at h ⊢
    rcases h with ⟨hw, hr⟩ | ⟨hw, hr, hs', hv⟩
    · exact .inl ⟨trial, by simp only [hw, ite_true], hr, by omega, h3⟩
    · refine .inr (.inl ⟨?_, hr, hv⟩)
      simp only [hw, ite_false]; rw [← hs']; rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, bind_ok, searchOf]
    cases hi with
    | none =>
      simp only [Option.map_none]
      step with next_trial_spec trial cap as ⟨r, hr⟩
      rcases hr with ⟨hn, hr⟩ | ⟨n, hn, hr⟩
      · subst hr
        simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok, hn]
        exact .inr (.inr ⟨trivial, rfl⟩)
      · subst hr
        have hp := DecoSpec.nextTrial_progress _ _ _ hn
        simp only [result_branch_ok, bind_ok, WP.spec_ok, hn]
        exact .inr (.inl ⟨by simp, rfl, hp.1, by simp, hp.2, by simp⟩)
    | some h =>
      have hh := h2 h rfl
      simp only [Option.map_some]
      refine WP.spec_mono (bracket trial h trial hh (hcap h rfl)) ?_
      rintro ⟨r, s'⟩ hr
      simp only [WP.uncurry'] at hr ⊢
      rcases hr with ⟨hw, hr⟩ | ⟨hw, hr, hs', hv⟩
      · exact .inl ⟨h, by simp only [hw, ite_true], hr, by omega, hcap h rfl⟩
      · refine .inr (.inl ⟨?_, hr, hv⟩)
        simp only [hw, ite_false]; rw [← hs']; rfl

/-! ### A stop, with or without breaks -/

/-- The periods of a stop that alternates a gas with a break from it: on the gas for
`on`, then on the break gas for `off`, until the time is up. Each entry says
whether it is a break, and how long it lasts. -/
def stopPeriods (on off : ℕ) (onBreak : Bool) (left : ℕ) : List (Bool × ℕ) :=
  if left = 0 then []
  else
    let spent := min (max 1 (if onBreak then off else on)) left
    (onBreak, spent) :: stopPeriods on off (!onBreak) (left - spent)
termination_by left
decreasing_by omega

/-- The segments of a stop. -/
def stopSegments (depth : ℤ) (breath : deco_core.model.Breath) (t : ℕ) : List DecoSpec.Segment :=
  match breath with
  | .Open g => [.stay depth g.o2.val g.he.val t]
  | .Loop c => [.loopStay depth c.setpoint.val c.diluent.o2.val c.diluent.he.val t]
  | .Broken g b => (stopPeriods b.on.val.toNat b.off.val.toNat false t).map fun p =>
      if p.1 then .stay depth b.gas.o2.val b.gas.he.val p.2 else .stay depth g.o2.val g.he.val p.2

/-- The time some periods spend on the break gas. -/
def breakSum (periods : List (Bool × ℕ)) : ℕ := (periods.map fun p => if p.1 then p.2 else 0).sum

/-- The time of a stop spent on the break gas. -/
def breakTime (breath : deco_core.model.Breath) (t : ℕ) : ℕ :=
  match breath with
  | .Broken _ b => breakSum (stopPeriods b.on.val.toNat b.off.val.toNat false t)
  | _ => 0

/-- What the planner breathes: a gas, a gas with breaks of a minute or more, or a loop. -/
def BreathValid : deco_core.model.Breath → Prop
  | .Open g => GasValid g
  | .Broken g b => GasValid g ∧ GasValid b.gas ∧ 60000 ≤ b.on.val ∧ 60000 ≤ b.off.val
  | .Loop c => LoopValid c

/-- The model refuses to go through these segments at one depth: the depth is out of
range, or the check after one of them fails. -/
inductive StopsShort (d : deco_core.units.Meters) : deco_core.model.DecoModel →
    List DecoSpec.Segment → Prop
  | refused {m s rest} : ¬ Accepted m d → StopsShort d m (s :: rest)
  | fails {m next s rest} : AfterSegment m next s → ¬ Holds next.tissues next.oxygen →
      StopsShort d m (s :: rest)
  | later {m next s rest} : AfterSegment m next s → StopsShort d next rest →
      StopsShort d m (s :: rest)

theorem AfterDive.append {m mid r : deco_core.model.DecoModel} {l l' : List DecoSpec.Segment}
    (h : AfterDive m l mid) (h' : AfterDive mid l' r) : AfterDive m (l ++ l') r := by
  induction h with
  | nil m => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem StopsShort.after {d : deco_core.units.Meters} {m mid : deco_core.model.DecoModel}
    {l l' : List DecoSpec.Segment} (h : AfterDive m l mid) (h' : StopsShort d mid l') :
    StopsShort d m (l ++ l') := by
  induction h with
  | nil m => exact h'
  | cons hs _ ih => exact .later hs (ih h')

theorem AfterDive.environment {m r : deco_core.model.DecoModel} {l : List DecoSpec.Segment}
    (h : AfterDive m l r) : r.environment = m.environment := by
  induction h with
  | nil m => rfl
  | cons hs _ ih => exact ih.trans hs.environment

theorem Accepted.of_environment {m r : deco_core.model.DecoModel} {d : deco_core.units.Meters}
    (h : Accepted r d) (he : r.environment = m.environment) : Accepted m d := by
  unfold Accepted at h ⊢; rwa [he] at h

/-- What recording a stop may do: `Ok` with the time on the break gas and the model
after all its segments, or an error with the model untouched. -/
def StopRecorded (m : deco_core.model.DecoModel) (d : deco_core.units.Meters)
    (breath : deco_core.model.Breath) (t : ℕ)
    (outcome : core.result.Result deco_core.units.Minutes deco_core.error.Error)
    (r : deco_core.model.DecoModel) : Prop :=
  (∃ broken, outcome = .Ok broken ∧ Accepted m d ∧ broken.val = breakTime breath t ∧ ModelValid r ∧
      AfterDive m (stopSegments d.val breath t) r) ∨
    ((∃ e, outcome = .Err e) ∧ r = m ∧ StopsShort d m (stopSegments d.val breath t))

theorem minutes_zero : deco_core.units.Minutes.ZERO.val = 0 := by
  simp [deco_core.units.Minutes.ZERO]

/-- One segment recorded is a stop of one segment. -/
theorem Recorded.one {m r : deco_core.model.DecoModel} {d : deco_core.units.Meters}
    {s : DecoSpec.Segment} {Refused : Prop}
    {outcome : core.result.Result Unit deco_core.error.Error} (h : Recorded m s Refused outcome r)
    (hs : 0 < s.duration) (hr : Refused ↔ ¬ Accepted m d) :
    (outcome = .Ok () ∧ Accepted m d ∧ ModelValid r ∧ AfterSegment m r s) ∨
      ((∃ e, outcome = .Err e) ∧ r = m ∧ ∀ rest, StopsShort d m (s :: rest)) := by
  rcases h with ⟨h1, hn, h3, ⟨h0, -⟩ | ⟨-, h4⟩⟩ | ⟨h1, h2, h3 | ⟨next, h3, h4⟩⟩
  · omega
  · exact .inl ⟨h1, not_not.mp fun h => hn (hr.mpr h), h3, h4⟩
  · exact .inr ⟨h1, h2, fun _ => .refused (hr.mp h3)⟩
  · exact .inr ⟨h1, h2, fun _ => .fails h3 h4⟩

/-- The loop over the periods of a stop with breaks. -/
theorem stop_loop_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (hd : 0 ≤ d.val) (t : deco_core.units.Minutes) (ht : 0 < t.val)
    (ht1 : t.val ≤ 60000 * 20160) (g : deco_core.gas.Gas) (b : deco_core.model.Breaks)
    (hb : BreathValid (.Broken g b)) (e : Std.U32) (he : e.val = 20161) :
    deco_core.model.DecoModel.record_stop_loop { start := 0#u32, «end» := e } m d g b m t false
      deco_core.units.Minutes.ZERO ⦃ outcome r =>
      StopRecorded m d (.Broken g b) t.val.toNat outcome r ⦄ := by
  obtain ⟨hg, hbg, hon, hoff⟩ := hb
  have hz := minutes_zero
  unfold deco_core.model.DecoModel.record_stop_loop
  apply loop.spec_decr_nat (fun z => e.val - z.1.start.val)
    (fun z => z.1.«end» = e ∧ z.1.start.val ≤ 20161 ∧ 0 ≤ z.2.2.1.val ∧
      (z.2.2.1.val = 0 ∨ z.2.2.1.val + 60000 * (z.1.start.val : ℤ) ≤ 60000 * 20160) ∧
      ModelValid z.2.1 ∧ ∃ taken,
        stopPeriods b.on.val.toNat b.off.val.toNat false t.val.toNat =
          taken ++ stopPeriods b.on.val.toNat b.off.val.toNat z.2.2.2.1 z.2.2.1.val.toNat ∧
        z.2.2.2.2.val = (breakSum taken : ℤ) ∧
        z.2.2.2.2.val + z.2.2.1.val ≤ t.val ∧ (z.2.2.1.val = t.val ∨ Accepted m d) ∧
        AfterDive m (taken.map fun p => if p.1 then .stay d.val b.gas.o2.val b.gas.he.val p.2
          else .stay d.val g.o2.val g.he.val p.2) z.2.1)
  · rintro ⟨⟨s, e'⟩, now, left, onBreak, broken⟩ ⟨he', hs, h0, hsmall, hnow, taken, hsplit,
      hbroken, hbound, hacc, hdive⟩
    simp only at he' hs h0 hsmall hnow hsplit hbroken hbound hacc hdive ⊢
    subst he'
    unfold deco_core.model.DecoModel.record_stop_loop.body
    have hdone : left.val = 0 → StopRecorded m d (.Broken g b) t.val.toNat (.Ok broken) now := by
      intro h
      have hnil : stopPeriods b.on.val.toNat b.off.val.toNat onBreak left.val.toNat = [] := by
        rw [h]; unfold stopPeriods; simp
      rw [hnil, List.append_nil] at hsplit
      refine .inl ⟨broken, rfl, hacc.resolve_left (by omega), ?_, hnow, ?_⟩
      · simp only [breakTime, hsplit]; exact hbroken
      · simp only [stopSegments, hsplit]; exact hdive
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hend, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      have hleft : left.val = 0 := by omega
      simp only
      step as ⟨c, hc⟩
      have hc' : c = true := by rw [hc, hz]; simp; omega
      subst hc'
      simp only [massert, ite_true]
      refine spec_ok_bind (WP.spec_ok _ |>.mpr ?_)
      exact hdone hleft
    subst ho hit
    simp only
    step as ⟨c, hc⟩
    rw [hz] at hc
    have hall : (decide (¬ c = true) || c) = true := by cases c <;> rfl
    simp only [massert, hall, ite_true]
    refine spec_ok_bind ?_
    by_cases hleft : left.val = 0
    · have hc' : c = true := by rw [hc]; simp; omega
      simp only [hc', ite_true]
      exact WP.spec_ok _ |>.mpr (hdone hleft)
    have hc' : c = false := by rw [hc]; simp; omega
    simp only [hc', Bool.false_eq_true, ite_false]
    have hfit : left.val + 60000 * (s.val : ℤ) ≤ 60000 * 20160 := by omega
    have hpick : (if onBreak = true then ok (b.off, b.gas) else ok (b.on, g) :
        RustM (deco_core.units.Minutes × deco_core.gas.Gas)) ⦃ period breathed =>
        60000 ≤ period.val ∧ GasValid breathed ∧
          period.val.toNat = (if onBreak then b.off.val.toNat else b.on.val.toNat) ∧
          breathed = if onBreak then b.gas else g ⦄ := by
      cases onBreak
      · simp only [Bool.false_eq_true, ite_false, WP.spec_ok, WP.uncurry']
        exact ⟨hon, hg, by trivial, by trivial⟩
      · simp only [ite_true, WP.spec_ok, WP.uncurry']
        exact ⟨hoff, hbg, by trivial, by trivial⟩
    step with hpick as ⟨period, breathed, hp60, hbv, hperiod, hbreathed⟩
    step as ⟨spent, hspent⟩
    have hs0 : 0 < spent.val := by omega
    have hsegs : stopPeriods b.on.val.toNat b.off.val.toNat onBreak left.val.toNat =
        (onBreak, spent.val.toNat) :: stopPeriods b.on.val.toNat b.off.val.toNat (!onBreak)
          (left.val - spent.val).toNat := by
      rw [stopPeriods, ite_eq_right (by omega)]
      have h1 : min (max 1 (if onBreak then b.off.val.toNat else b.on.val.toNat)) left.val.toNat =
          spent.val.toNat := by rw [← hperiod]; omega
      simp only [h1]
      rw [show left.val.toNat - spent.val.toNat = (left.val - spent.val).toNat by omega]
    have hseg : (if onBreak then DecoSpec.Segment.stay d.val b.gas.o2.val b.gas.he.val
        spent.val.toNat else .stay d.val g.o2.val g.he.val spent.val.toNat) =
        .stay d.val breathed.o2.val breathed.he.val spent.val.toNat := by
      rw [hbreathed]; cases onBreak <;> rfl
    step with record_spec now hnow d spent breathed hbv as ⟨outcome, next, hr⟩
    rcases hr.one (d := d) (by simp only [DecoSpec.Segment.duration]; omega)
      (by constructor
          · rintro (h | h | h)
            · omega
            · omega
            · exact h.2
          · exact fun h => .inr (.inr ⟨by omega, h⟩)) with ⟨h1, ha, h2, h3⟩ | ⟨⟨e, h1⟩, h2, h3⟩
    · subst h1
      simp only [result_branch_ok, bind_ok]
      have hadd : (if onBreak = true then
          deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign broken spent
          else ok broken) ⦃ r => r.val = broken.val +
            ((if onBreak then spent.val.toNat else 0 : ℕ) : ℤ) ⦄ := by
        cases onBreak
        · simp
        · simp only [ite_true, deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign]
          step with minutes_add_spec broken spent (by omega) (by omega) as ⟨r, hr⟩
          omega
      step with hadd as ⟨broken', hbroken'⟩
      unfold deco_core.units.Minutes.Insts.CoreOpsArithSubAssignMinutes.sub_assign
      step with minutes_sub_spec left spent (by omega) (by omega) as ⟨left', hleft'⟩
      refine ⟨by omega, by omega, by omega, h2, ⟨taken ++ [(onBreak, spent.val.toNat)], ?_, ?_, ?_,
        .inr (ha.of_environment hdive.environment), ?_⟩, by omega⟩
      · rw [hsplit, hsegs, hleft', List.append_assoc]; cases onBreak <;> rfl
      · rw [hbroken', hbroken]
        simp only [breakSum, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, Nat.cast_add]
      · rw [hbroken', hleft']; split_ifs <;> omega
      · rw [List.map_append]
        refine hdive.append (.cons ?_ (.nil next))
        simp only []
        rw [hseg]; exact h3
    · subst h1
      simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      refine .inr ⟨⟨_, rfl⟩, by trivial, ?_⟩
      simp only [stopSegments, hsplit, hsegs, List.map_append, List.map_cons]
      refine StopsShort.after hdive ?_
      rw [hseg]; exact h3 _
  · refine ⟨rfl, by simp, ht.le, .inr (by simpa using ht1), hm, [], by simp, ?_, by simp only [hz]; omega, .inl rfl, .nil m⟩
    simpa [breakSum] using hz

/-- `DecoModel::record_on`: a stop on whatever the diver breathes. -/
theorem record_on_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (hd : 0 ≤ d.val) (t : deco_core.units.Minutes) (ht : 0 < t.val)
    (ht1 : t.val ≤ 60000 * 20160) (breath : deco_core.model.Breath) (hb : BreathValid breath) :
    deco_core.model.DecoModel.record_on m d t breath ⦃ outcome r =>
      StopRecorded m d breath t.val.toNat outcome r ⦄ := by
  have hz := minutes_zero
  unfold deco_core.model.DecoModel.record_on
  cases breath with
  | Open g =>
    simp only [deco_core.model.DecoModel.record_stop]
    step with record_spec m hm d t g hb as ⟨outcome, r, hr⟩
    rcases hr.one (d := d) (by simp only [DecoSpec.Segment.duration]; omega)
      (by constructor
          · rintro (h | h | h)
            · omega
            · omega
            · exact h.2
          · exact fun h => .inr (.inr ⟨by omega, h⟩)) with ⟨h1, ha, h2, h3⟩ | ⟨⟨e, h1⟩, h2, h3⟩
    · subst h1
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      exact .inl ⟨_, rfl, ha, by simp [hz, breakTime], h2, .cons h3 (.nil r)⟩
    · subst h1
      simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, h2, h3 []⟩
  | Loop c =>
    simp only
    step with record_loop_spec m hm d t c hb as ⟨outcome, r, hr⟩
    rcases hr.one (d := d) (by simp only [DecoSpec.Segment.duration]; omega)
      (by constructor
          · rintro (h | h | h)
            · omega
            · omega
            · exact h.2
          · exact fun h => .inr (.inr ⟨by omega, h⟩)) with ⟨h1, ha, h2, h3⟩ | ⟨⟨e, h1⟩, h2, h3⟩
    · subst h1
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      exact .inl ⟨_, rfl, ha, by simp [hz, breakTime], h2, .cons h3 (.nil r)⟩
    · subst h1
      simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, h2, h3 []⟩
  | Broken g b =>
    simp only [deco_core.model.DecoModel.record_stop]
    step as ⟨e, he⟩
    exact stop_loop_spec m hm d hd t ht ht1 g b hb e
      (by rw [he]; simp [deco_core.model.MAX_BREAK_PERIODS, deco_core.plan.MAX_STOP_MINUTES])

/-- `DecoModel::ceiling_after_on`: the ceiling after a stop, with the model as it was. -/
theorem ceiling_after_on_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (hd : 0 ≤ d.val) (t : deco_core.units.Minutes) (ht : 0 < t.val)
    (ht1 : t.val ≤ 60000 * 20160) (breath : deco_core.model.Breath) (hb : BreathValid breath) :
    deco_core.model.DecoModel.ceiling_after_on m d t breath ⦃ outcome =>
      (∃ c after, outcome = .Ok c ∧ c.val = ceilingOf after ∧ ModelValid after ∧
          AfterDive m (stopSegments d.val breath t.val.toNat) after) ∨
        ((∃ e, outcome = .Err e) ∧ StopsShort d m (stopSegments d.val breath t.val.toNat)) ⦄ := by
  unfold deco_core.model.DecoModel.ceiling_after_on
  step with record_on_spec m hm d hd t ht ht1 breath hb as ⟨outcome, r, hr⟩
  rcases hr with ⟨broken, h1, -, -, h3, h4⟩ | ⟨⟨e, h1⟩, -, h3⟩
  · subst h1
    simp only [result_branch_ok, bind_ok]
    step with ceiling_depth_spec r h3 as ⟨c, hc⟩
    exact .inl ⟨c, r, rfl, hc, h3, h4⟩
  · subst h1
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, h3⟩

/-! ### Holding a stop -/

/-- `Minutes::new`: whole minutes as milliseconds. -/
theorem minutes_new_spec (n : Std.U32) (x : Std.I64) (h : x.val = n.val) :
    deco_core.units.Minutes.new x ⦃ r => r.val = 60000 * n.val ⦄ := by
  have hn : n.val < 2 ^ 32 := by scalar_tac
  have h6 : (60000#i64 : Std.I64).val = 60000 := by simp
  unfold deco_core.units.Minutes.new
  step as ⟨r, hr⟩
  omega

/-- The oxygen and helium a loop holds at a pressure above zero. -/
def loopGasFx (sp : ℤ) (o2 he : ℕ) (ambient : ℤ) : ℕ × ℕ :=
  if o2 = 2 ^ 31 then (2 ^ 31, 0)
  else
    let oxygen := max (DecoSpec.toShare (DecoSpec.shareFx sp.natAbs ambient.natAbs)) o2
    (oxygen, (DecoSpec.portionFx (2 ^ 31 - oxygen) (DecoSpec.heliumShare o2 he)).toNat)

theorem portionFx_range (v : ℤ) (s : ℕ) (hv : 0 ≤ v) (hs : s ≤ 2 ^ 31) :
    0 ≤ DecoSpec.portionFx v s ∧ DecoSpec.portionFx v s ≤ v := by
  unfold DecoSpec.portionFx
  split_ifs with h
  · omega
  · exact (DecoSpec.scaleFx_range v _ (by omega)).1 hv

/-- `Rebreather::loop_gas`, where the model accepts the pressure: never an error. -/
theorem loop_gas_spec (c : deco_core.ccr.Rebreather) (hc : LoopValid c) (a : deco_core.units.Bar)
    (h0 : 0 < a.val) (h1 : a.val ≤ 2 ^ 44) :
    deco_core.ccr.Rebreather.loop_gas c a ⦃ r => ∃ g, r = .Ok g ∧ GasValid g ∧
      (g.o2.val, g.he.val) =
        loopGasFx c.setpoint.val c.diluent.o2.val c.diluent.he.val a.val ⦄ := by
  have hd := hc.diluent
  unfold GasValid at hd
  have hinner : deco_core.ccr.Rebreather.loop_gas_internal c a ⦃ g => GasValid g ∧
      (g.o2.val, g.he.val) =
        loopGasFx c.setpoint.val c.diluent.o2.val c.diluent.he.val a.val ⦄ := by
    unfold deco_core.ccr.Rebreather.loop_gas_internal deco_core.gas.Gas.impl.o2 loopGasFx
    step as ⟨b, hb⟩
    have hb' : b = false := by rw [hb, bar_zero]; simpa using h0
    subst hb'
    simp only [Bool.false_eq_true, ite_false]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨held, hheld⟩
    step as ⟨f, hf⟩
    step with fraction_max_spec as ⟨o, ho⟩
    rw [hf, hheld, hx, hy] at ho
    unfold deco_core.gas.Gas.inert
    step with complement_spec c.diluent.o2 (by omega) as ⟨inert, hinert⟩
    simp only [fraction_eq_zero, bind_ok]
    by_cases hpure : c.diluent.o2.val = 2 ^ 31
    · simp only [show inert.val = 0 by omega, hpure, decide_true, ite_true]
      step with oxygen_gas_spec as ⟨g, hg1, hg2⟩
      exact ⟨by unfold GasValid; omega, by simp [hg1, hg2]⟩
    simp only [show ¬ inert.val = 0 by omega, hpure, decide_false, Bool.false_eq_true, ite_false]
    have hle := DecoSpec.toShare_le _ (DecoSpec.shareFx_lt c.setpoint.val.natAbs a.val.natAbs)
    have ho1 : o.val ≤ 2 ^ 31 := by omega
    step with complement_spec o ho1 as ⟨room, hroom⟩
    unfold deco_core.units.Fraction.to_bits
    simp only [bind_ok]
    step as ⟨i, hi⟩
    have hi' : i.val = 2 ^ 31 - (o.val : ℤ) := by omega
    step with helium_share_spec c hc.diluent as ⟨s, hs⟩
    have hsle := DecoSpec.heliumShare_le c.diluent.o2.val c.diluent.he.val
    step with portion_spec i s (by omega) as ⟨he, hhe⟩
    have hrange := portionFx_range i.val s.val (by omega) (by omega)
    rw [← hhe] at hrange
    step with fraction_ge_spec as ⟨ge, hge⟩
    have hge' : ge = true := by rw [hge]; simp; omega
    have hle' : he <= i := by scalar_tac
    subst hge'
    simp only [massert, hle', ite_true]
    refine spec_ok_bind (spec_ok_bind ?_)
    step as ⟨r, hr⟩
    have hbits : core.result.Result.unwrap_or r 0#u32 ⦃ v => (v.val : ℤ) = he.val ⦄ := by
      rcases hr with ⟨-, -, v, hv, hv'⟩ | ⟨hbad, -⟩
      · subst hv; simp only [core.result.Result.unwrap_or, WP.spec_ok]; exact hv'
      · omega
    step with hbits as ⟨v, hv⟩
    step with from_bits_spec v (by omega) as ⟨w, hw⟩
    unfold deco_core.gas.Gas.new_unchecked
    apply WP.spec_ok _ |>.mpr
    refine ⟨by unfold GasValid; simp only; omega, ?_⟩
    rw [hhe, hi', hs] at hv
    have hwv : (w.val : ℤ) = DecoSpec.portionFx (2 ^ 31 - (o.val : ℤ))
      (DecoSpec.heliumShare c.diluent.o2.val c.diluent.he.val) := by rw [hw]; exact hv
    simp only
    refine ⟨ho, ?_⟩
    rw [← ho, ← hwv]; rfl
  unfold deco_core.ccr.Rebreather.loop_gas
  simp only [pressure_eq, h0, h1, and_self, ite_true, result_branch_ok, bind_ok]
  step with hinner as ⟨g, hg, hfig⟩
  have hg' : g.o2.val + g.he.val ≤ 2 ^ 31 := hg
  unfold deco_core.gas.Gas.impl.o2 deco_core.gas.Gas.impl.he deco_core.gas.Gas.new
    deco_core.units.Fraction.to_bits
  simp only [bind_ok]
  step with complement_spec g.o2 (by omega) as ⟨room, hroom⟩
  step as ⟨i, hi⟩
  have hno : ¬ g.he > i := by
    have h1 : (1#u32 : Std.U32).val = 1 := by simp
    scalar_tac
  simp only [hno, ite_false]
  step with fraction_min_spec as ⟨f, hf⟩
  have hf' : f = g.he := UScalar.eq_of_val_eq (by omega)
  subst hf'
  simp only [deco_core.error.computed, core.result.Result.map_err, WP.spec_ok]
  exact ⟨g, rfl, hg, hfig⟩

/-- The gas a stop reports: the one breathed, or what the loop holds there. -/
def StopGas (breath : deco_core.model.Breath) (ambient : ℤ) (g : deco_core.gas.Gas) : Prop :=
  match breath with
  | .Open gas => g = gas
  | .Broken gas _ => g = gas
  | .Loop c => (g.o2.val, g.he.val) =
      loopGasFx c.setpoint.val c.diluent.o2.val c.diluent.he.val ambient

/-- The break gas a stop reports: none if no time was spent on it. -/
def breakGasOf (breath : deco_core.model.Breath) (t : ℕ) : core.option.Option deco_core.gas.Gas :=
  match breath with
  | .Broken _ b => if 0 < breakTime breath t then some b.gas else none
  | _ => none

/-- What `settle` may do with a stop of `minutes`: hold it, report it and travel on
from the same depth, or return an error and stay as it was. -/
def Settled (p : deco_core.plan.AscentPlanner) (breath : deco_core.model.Breath) (minutes : ℕ)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  (∃ stop after time, outcome = .Ok (.Stop stop) ∧
      p' = { p with probe := after, stop_time := time, phase := .Travel } ∧
      AfterDive p.probe (stopSegments p.depth.val breath (60000 * minutes)) after ∧
      ModelValid after ∧ time.val = min (p.stop_time.val + 60000 * minutes) (2 ^ 63 - 1) ∧
      stop.depth = p.depth ∧ stop.duration.val = 60000 * minutes ∧
      StopGas breath (DecoSpec.ambientFx p.probe.environment.surface_pressure.val
        p.probe.environment.meters_per_bar.val.toNat p.depth.val) stop.gas ∧
      stop.break_minutes.val = breakTime breath (60000 * minutes) ∧
      stop.break_gas = breakGasOf breath (60000 * minutes)) ∨
    ((∃ e, outcome = .Err (.Calculation e)) ∧ p' = p ∧
      StopsShort p.depth p.probe (stopSegments p.depth.val breath (60000 * minutes)))

theorem planner_error_from {T : Type} (e : deco_core.error.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual T
      deco_core.error.PlanError.Insts.CoreConvertFromError (.Err e) =
        ok (.Err (.Calculation e)) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    deco_core.error.PlanError.Insts.CoreConvertFromError.from]

theorem minutes_add_assign_spec (x y : deco_core.units.Minutes) (h : 0 ≤ y.val) :
    deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign x y ⦃ r =>
      r.val = min (x.val + y.val) (2 ^ 63 - 1) ⦄ := by
  unfold deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign
    deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add
  step with i64_saturating_add_top_spec x y h as ⟨r, hr⟩
  exact hr

/-- `Stop::held`. -/
theorem stop_held_spec (d : deco_core.units.Meters) (t : deco_core.units.Minutes)
    (g : deco_core.gas.Gas) (broken : deco_core.units.Minutes) (breath : deco_core.model.Breath)
    (n : ℕ) (hb : broken.val = breakTime breath n) :
    deco_core.plan.Stop.held d t g broken breath ⦃ s =>
      s.depth = d ∧ s.duration = t ∧ s.gas = g ∧ s.break_minutes = broken ∧
        s.break_gas = breakGasOf breath n ⦄ := by
  unfold deco_core.plan.Stop.held breakGasOf
  cases breath with
  | Open _ => exact WP.spec_ok _ |>.mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
  | Loop _ => exact WP.spec_ok _ |>.mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
  | Broken g' b =>
    simp only
    step as ⟨c, hc⟩
    rw [minutes_zero, hb] at hc
    by_cases h : 0 < breakTime (.Broken g' b) n
    · have hc' : c = true := by rw [hc]; simpa using h
      simp only [hc', h, ite_true]
      exact WP.spec_ok _ |>.mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hc' : c = false := by rw [hc]; simpa using h
      simp only [hc', h, Bool.false_eq_true, ite_false]
      exact WP.spec_ok _ |>.mpr ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `AscentPlanner::settle`. -/
theorem settle_spec (p : deco_core.plan.AscentPlanner) (hm : ModelValid p.probe)
    (hd : 0 ≤ p.depth.val) (breath : deco_core.model.Breath) (hb : BreathValid breath)
    (minutes : Std.U32) (h0 : 0 < minutes.val) (h1 : minutes.val ≤ 20160) :
    deco_core.plan.AscentPlanner.settle p breath minutes ⦃ outcome p' =>
      Settled p breath minutes.val outcome p' ⦄ := by
  have hpos : minutes > 0#u32 := by scalar_tac
  unfold deco_core.plan.AscentPlanner.settle
  simp only [massert, hpos, ite_true]
  refine spec_ok_bind ?_
  step as ⟨i, hi⟩
  step with minutes_new_spec minutes i hi as ⟨t, ht⟩
  have htn : t.val.toNat = 60000 * minutes.val := by omega
  step with record_on_spec p.probe hm p.depth hd t (by omega) (by omega) breath hb
    as ⟨outcome, r, hr⟩
  rw [htn] at hr
  rcases hr with ⟨broken, hr, hacc, hbroken, hvalid, hdive⟩ | ⟨⟨e, hr⟩, -, hshort⟩
  swap
  · subst hr
    simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨⟨e, rfl⟩, rfl, hshort⟩
  subst hr
  simp only [result_branch_ok, bind_ok]
  have finish : ∀ g, StopGas breath (DecoSpec.ambientFx p.probe.environment.surface_pressure.val
        p.probe.environment.meters_per_bar.val.toNat p.depth.val) g →
      (do
        let m ← deco_core.units.Minutes.Insts.CoreOpsArithAddAssignMinutes.add_assign p.stop_time t
        let stop ← deco_core.plan.Stop.held p.depth t g broken breath
        ok (core.result.Result.Ok (deco_core.plan.AscentStep.Stop stop),
          { p with probe := r, stop_time := m, phase := deco_core.plan.Phase.Travel }) :
        RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
          deco_core.plan.AscentPlanner)) ⦃ outcome p' =>
        Settled p breath minutes.val outcome p' ⦄ := by
    intro g hg
    step with minutes_add_assign_spec p.stop_time t (by omega) as ⟨time, htime⟩
    step with stop_held_spec p.depth t g broken breath _ hbroken as ⟨s, h1, h2, h3, h4, h5⟩
    refine .inl ⟨s, r, time, rfl, rfl, hdive, hvalid, by rw [htime, ht], h1, by rw [h2, ht], ?_,
      by rw [h4]; exact hbroken, h5⟩
    rw [h3]; exact hg
  cases breath with
  | Open g => exact finish g rfl
  | Broken g b => exact finish g rfl
  | Loop c =>
    simp only [deco_core.model.DecoModel.impl.environment, bind_ok]
    have henv := hdive.environment
    step with ambient_at_spec r.environment p.depth (henv ▸ hm.environment) hd as ⟨a, ha, ha0⟩
    rw [henv] at ha
    unfold Accepted at hacc
    have ha' : a.val = DecoSpec.ambientFx p.probe.environment.surface_pressure.val
        p.probe.environment.meters_per_bar.val.toNat p.depth.val := by omega
    step with loop_gas_spec c hb a (by omega) (by omega) as ⟨lg, g, hlg, _hgas, hg⟩
    subst hlg
    simp only [result_branch_ok, bind_ok]
    exact finish g (by rw [ha'] at hg; exact hg)

/-- What `try_hold` may do: one step of the search, on whether the ceiling clears the
next stop after a hold of the trial's length. -/
def Tried (p : deco_core.plan.AscentPlanner) (breath : deco_core.model.Breath)
    (nextUp : deco_core.units.Meters) (floor : Std.U32) (search : deco_core.plan.HoldSearch)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  (∃ after, AfterDive p.probe (stopSegments p.depth.val breath (60000 * search.trial.val)) after ∧
      ModelValid after ∧
      match (searchOf search).advance (decide (ceilingOf after ≤ nextUp.val))
        p.config.max_stop_minutes.val with
      | .tooLong => outcome = .Err .StopTooLong ∧ p' = p
      | .next s => ∃ search', searchOf search' = s ∧
          SearchValid search' p.config.max_stop_minutes.val ∧ outcome = .Ok .Working ∧
          p' = { p with phase := .Hold breath nextUp floor search' }
      | .settled m => Settled p breath (max m floor.val) outcome p') ∨
    ((∃ e, outcome = .Err (.Calculation e)) ∧ p' = p ∧
      StopsShort p.depth p.probe (stopSegments p.depth.val breath (60000 * search.trial.val)))

/-- `AscentPlanner::try_hold`. -/
theorem try_hold_spec (p : deco_core.plan.AscentPlanner) (hm : ModelValid p.probe)
    (hd : 0 ≤ p.depth.val) (hcap : p.config.max_stop_minutes.val ≤ 20160)
    (breath : deco_core.model.Breath) (hb : BreathValid breath) (nextUp : deco_core.units.Meters)
    (floor : Std.U32) (hfloor : floor.val ≤ 20160) (search : deco_core.plan.HoldSearch)
    (hs : SearchValid search p.config.max_stop_minutes.val) :
    deco_core.plan.AscentPlanner.try_hold p breath nextUp floor search ⦃ outcome p' =>
      Tried p breath nextUp floor search outcome p' ⦄ := by
  have habove := hs.above
  have hcapped := hs.capped
  have hpos : search.trial > 0#u32 := by scalar_tac
  unfold deco_core.plan.AscentPlanner.try_hold
  simp only [massert, hpos, ite_true]
  refine spec_ok_bind ?_
  step as ⟨i, hi⟩
  step with minutes_new_spec search.trial i hi as ⟨t, ht⟩
  have htn : t.val.toNat = 60000 * search.trial.val := by omega
  step with ceiling_after_on_spec p.probe hm p.depth hd t (by omega) (by omega) breath hb
    as ⟨r, hr⟩
  rw [htn] at hr
  rcases hr with ⟨c, after, hr, hc, hvalid, hdive⟩ | ⟨⟨e, hr⟩, hshort⟩
  swap
  · subst hr
    simp only [result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨⟨e, rfl⟩, rfl, hshort⟩
  subst hr
  simp only [result_branch_ok, bind_ok]
  step with meters_le_spec as ⟨cleared, hcleared⟩
  rw [hc] at hcleared
  step with advance_spec search cleared p.config.max_stop_minutes hs as ⟨out, search', hadv⟩
  rw [hcleared] at hadv
  rcases hadv with ⟨m, hadv, hout, hm0, hm1⟩ | ⟨hadv, hout, hs'⟩ | ⟨hadv, hout⟩
  · subst hout
    simp only [result_branch_ok, bind_ok]
    step as ⟨n, hn⟩
    refine WP.spec_mono (settle_spec p hm hd breath hb n (by omega) (by omega)) ?_
    rintro ⟨outcome, p'⟩ h
    simp only [WP.uncurry'] at h ⊢
    refine .inl ⟨after, hdive, hvalid, ?_⟩
    rw [hadv]; simp only; rw [← hn]; exact h
  · subst hout
    simp only [result_branch_ok, bind_ok, WP.spec_ok]
    refine .inl ⟨after, hdive, hvalid, ?_⟩
    rw [hadv]; exact ⟨search', rfl, hs', rfl, rfl⟩
  · subst hout
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    refine .inl ⟨after, hdive, hvalid, ?_⟩
    rw [hadv]; exact ⟨rfl, rfl⟩

end DecoLink
