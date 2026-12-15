import DecoSpec.HoldSearch
import Mathlib.Tactic.Ring

/-! The ascent planner's loop: it surfaces, or reports a stop longer than the
cap, within a bounded number of steps.

`AscentPlanner::step` in `src/plan.rs` is a machine with three phases. In
`Travel` it plans a leg up from the current depth and takes it; on arrival it
surfaces, starts a stop search if the ceiling is deeper than the next stop up,
holds a gas switch's least time, or travels on. In `Hold` it tries one stop
length (`HoldSearch::advance`) and, once the search settles, holds the stop
(the longer of the found length and the switch time) and travels on. This file
models that machine with the tissue model left abstract: depths are positions
on the stop grid counted up from the surface, and what the model answers about
a leg, a ceiling, a trial hold or a stop is an oracle.

The search is `HoldSearch` from `DecoSpec/HoldSearch.lean`, so a stop takes at
most `searchFuel cap` trials when a longer hold is never harder to leave. The
loop's progress rests on two more properties of the tissue model, stated as
hypotheses: a leg that does not go up needs a stop (the ceiling is deeper than
the next stop up), and the leg right after a stop goes up. Both hold when
waiting and ascending do not raise the ceiling, which `DecoSpec/StopCeiling.lean`
proves for compartments that are off-gassing; beyond that they are assumptions.
Under them the planner ends, surfaced or with the stop too long, within
`(d + 1) (2 searchFuel cap + 4)` steps from depth `d` (`planner_terminates`):
it never exhausts an iteration budget at least that large. -/
namespace DecoSpec

/-- What the tissue model answers, for a model state of type `M` and depths on
the stop grid (`0` is the surface). -/
structure PlannerOracle (M : Type) where
  /-- Take the planned leg up from a depth: the model after it and the depth reached. -/
  leg : M → ℕ → M × ℕ
  /-- The ceiling at a depth is at or above the next stop up: no stop needed. -/
  clears : M → ℕ → Bool
  /-- The least time to hold at a depth on arriving, for a gas switch. -/
  floor : M → ℕ → ℕ
  /-- Holding this many minutes at a depth clears the next stop up. -/
  clearsAfter : M → ℕ → ℕ → Bool
  /-- The model after holding this many minutes at a depth. -/
  settle : M → ℕ → ℕ → M

/-- The planner's phase, as `Phase` in `src/plan.rs`. -/
inductive PlannerPhase
  | travel
  | hold (search : HoldSearch) (floor : ℕ)
  | surfaced

/-- The planner's state: the model, the depth reached, and the phase. -/
structure PlannerState (M : Type) where
  model : M
  depth : ℕ
  phase : PlannerPhase

variable {M : Type} (o : PlannerOracle M) (cap : ℕ)

/-- One step, as `AscentPlanner::step`: the next state, or `none` when the
planner has surfaced or the stop runs past the cap. -/
def plannerNext (st : PlannerState M) : Option (PlannerState M) :=
  match st.phase with
  | .surfaced => none
  | .travel =>
    let arrived := o.leg st.model st.depth
    if arrived.2 = 0 then none
    else if o.clears arrived.1 arrived.2 = false then
      some ⟨arrived.1, arrived.2, .hold HoldSearch.init (o.floor arrived.1 arrived.2)⟩
    else if o.floor arrived.1 arrived.2 = 0 then some ⟨arrived.1, arrived.2, .travel⟩
    else some ⟨o.settle arrived.1 arrived.2 (o.floor arrived.1 arrived.2), arrived.2, .travel⟩
  | .hold s f =>
    match s.advance (o.clearsAfter st.model st.depth s.trial) cap with
    | .tooLong => none
    | .settled m => some ⟨o.settle st.model st.depth (max m f), st.depth, .travel⟩
    | .next s' => some ⟨st.model, st.depth, .hold s' f⟩

/-- Whether the planner ends within `fuel` steps. -/
def plannerEnds : ℕ → PlannerState M → Prop
  | 0, _ => False
  | fuel + 1, st =>
    match plannerNext o cap st with
    | none => True
    | some st' => plannerEnds fuel st'

theorem plannerEnds_mono : ∀ (f g : ℕ) (st : PlannerState M), f ≤ g →
    plannerEnds o cap f st → plannerEnds o cap g st := by
  intro f
  induction f with
  | zero => intro g st _ h; exact absurd h (by simp [plannerEnds])
  | succ f ih =>
    intro g st hfg h
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    simp only [plannerEnds] at h ⊢
    cases hn : plannerNext o cap st with
    | none => trivial
    | some st' => rw [hn] at h; exact ih g st' (by omega) h

/-- A stop search that `runSearch` finishes within `fuel` trials ends the
planner, or leaves it travelling from the same depth after the settled stop,
within `fuel` steps. -/
theorem plannerEnds_hold (M0 : M) (d fl : ℕ) :
    ∀ (fuel : ℕ) (s : HoldSearch) (r : Option ℕ),
      runSearch (o.clearsAfter M0 d) cap fuel s = some r →
      ∀ g, (∀ m, r = some m → plannerEnds o cap g ⟨o.settle M0 d (max m fl), d, .travel⟩) →
        plannerEnds o cap (fuel + g) ⟨M0, d, .hold s fl⟩ := by
  intro fuel
  induction fuel with
  | zero => intro s r h; simp [runSearch] at h
  | succ f ih =>
    intro s r hrun g hcont
    rw [show f + 1 + g = (f + g) + 1 by omega]
    simp only [plannerEnds, plannerNext]
    simp only [runSearch] at hrun
    cases hadv : s.advance (o.clearsAfter M0 d s.trial) cap with
    | tooLong => trivial
    | settled m =>
      rw [hadv] at hrun
      simp only [Option.some.injEq] at hrun
      exact plannerEnds_mono o cap g _ _ (by omega) (hcont m hrun.symm)
    | next s' =>
      rw [hadv] at hrun
      exact ih s' r hrun g hcont

section Terminates

variable (hcap : 1 ≤ cap)
  (hmono : ∀ M d a b, a ≤ b → o.clearsAfter M d a = true → o.clearsAfter M d b = true)
  (hnostall : ∀ M d, 1 ≤ d → (o.leg M d).2 = d → o.clears (o.leg M d).1 d = false)
  (hsettled : ∀ M d m, 1 ≤ d → (o.leg (o.settle M d m) d).2 < d)
  (hup : ∀ M d, (o.leg M d).2 ≤ d)
include hcap hmono

/-- The stop search at a depth finishes within `searchFuel cap` trials. -/
theorem search_finishes (M0 : M) (d : ℕ) :
    ∃ r, runSearch (o.clearsAfter M0 d) cap (searchFuel cap) HoldSearch.init = some r := by
  cases hc : o.clearsAfter M0 d cap with
  | true =>
    obtain ⟨m, hm, -⟩ := holdSearch_first_clearing (o.clearsAfter M0 d) cap (hmono M0 d) hcap hc
    exact ⟨some m, hm⟩
  | false =>
    exact ⟨none, holdSearch_too_long (o.clearsAfter M0 d) cap (hmono M0 d) hcap hc⟩

/-- After a leg lands at `y`, with the planner known to end from any travel at
`y`, it ends from the travel that took the leg. -/
private theorem plannerEnds_landing (y : ℕ) (g : ℕ)
    (hy : ∀ M', plannerEnds o cap g ⟨M', y, .travel⟩) (M0 : M) (x : ℕ)
    (hleg : (o.leg M0 x).2 = y) :
    plannerEnds o cap (searchFuel cap + 1 + g) ⟨M0, x, .travel⟩ := by
  rw [show searchFuel cap + 1 + g = (searchFuel cap + g) + 1 by omega]
  simp only [plannerEnds, plannerNext]
  set arrived := o.leg M0 x
  rw [hleg]
  split_ifs with h0 hc hf
  · trivial
  · obtain ⟨r, hr⟩ := search_finishes o cap hcap hmono arrived.1 y
    exact plannerEnds_hold o cap arrived.1 y _ _ _ _ hr g (fun m _ => hy _)
  · exact plannerEnds_mono o cap g _ _ (by omega) (hy _)
  · exact plannerEnds_mono o cap g _ _ (by omega) (hy _)

include hnostall hsettled hup in
/-- From travel at depth `d`, the planner surfaces or reports a stop past the
cap within `(d + 1) (2 searchFuel cap + 4)` steps. -/
theorem planner_terminates :
    ∀ d (M0 : M), plannerEnds o cap ((d + 1) * (2 * searchFuel cap + 4)) ⟨M0, d, .travel⟩ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro M0
  set S := searchFuel cap
  set y := (o.leg M0 d).2 with hydef
  have hyd : y ≤ d := hup M0 d
  rcases Nat.lt_or_ge y d with hlt | hge
  · -- The leg goes up: from where it lands, the planner ends by induction.
    have := plannerEnds_landing o cap hcap hmono y ((y + 1) * (2 * S + 4)) (ih y hlt) M0 d rfl
    exact plannerEnds_mono o cap _ _ _ (by nlinarith) this
  · -- The leg does not go up: a stop is needed there, and the leg after it goes up.
    have hyeq : y = d := le_antisymm hyd hge
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · subst hd0
      rw [show (0 + 1) * (2 * S + 4) = (2 * S + 3) + 1 by ring]
      simp only [plannerEnds, plannerNext]
      rw [show (o.leg M0 0).2 = 0 by omega]
      simp
    have hstop := hnostall M0 d hd1 hyeq
    obtain ⟨r, hr⟩ := search_finishes o cap hcap hmono (o.leg M0 d).1 d
    have hafter : ∀ m, r = some m →
        plannerEnds o cap (S + 1 + d * (2 * S + 4))
          ⟨o.settle (o.leg M0 d).1 d (max m (o.floor (o.leg M0 d).1 d)), d, .travel⟩ := by
      intro m _
      set M2 := o.settle (o.leg M0 d).1 d (max m (o.floor (o.leg M0 d).1 d))
      have hprog := hsettled (o.leg M0 d).1 d (max m (o.floor (o.leg M0 d).1 d)) hd1
      set y2 := (o.leg M2 d).2
      have := plannerEnds_landing o cap hcap hmono y2 ((y2 + 1) * (2 * S + 4)) (ih y2 hprog) M2 d rfl
      exact plannerEnds_mono o cap _ _ _ (by nlinarith) this
    have hhold := plannerEnds_hold o cap (o.leg M0 d).1 d (o.floor (o.leg M0 d).1 d) S
      HoldSearch.init r hr (S + 1 + d * (2 * S + 4)) hafter
    rw [show (d + 1) * (2 * S + 4) = (S + (S + 1 + d * (2 * S + 4)) + 2) + 1 by ring]
    simp only [plannerEnds, plannerNext]
    rw [show (o.leg M0 d).2 = d by omega]
    simp only [show d ≠ 0 by omega, ite_false, hstop, ite_true]
    exact plannerEnds_mono o cap _ _ _ (Nat.le_add_right _ 2) hhold

end Terminates

end DecoSpec
