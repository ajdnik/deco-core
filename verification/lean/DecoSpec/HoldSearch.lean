import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! The planner's search for the shortest whole-minute stop.

Trial lengths double until a hold clears the stop, then the bracket between
the longest hold that did not clear and the shortest that did is halved down
to adjacent minutes. The first theorems are the arithmetic facts that make
each step of that search make progress. The rest model the whole search as
`HoldSearch::advance` in `src/plan.rs` runs it, and show that when a longer hold
is never harder to leave it settles on the first minute that clears, or reports
the cap, within `2 * clog₂ cap + 2` trials. Whether a longer hold really is never
harder to leave is a property of the tissue model, not of this search. -/
namespace DecoSpec

/-- The next, longer trial after `minutes` did not clear, under a cap. `none`
when the cap has been reached. -/
def nextTrial (minutes cap : ℕ) : Option ℕ :=
  if cap ≤ minutes then none else some (min (max (2 * minutes) 1) cap)

/-- The trial that halves the bracket between `lo` and `hi`. -/
def bisectTrial (lo hi : ℕ) : ℕ := lo + (hi - lo) / 2

theorem nextTrial_none_iff (minutes cap : ℕ) :
    nextTrial minutes cap = none ↔ cap ≤ minutes := by
  unfold nextTrial
  split_ifs with h <;> simp [h]

/-- A next trial is strictly longer and within the cap. -/
theorem nextTrial_progress (minutes cap next : ℕ) (h : nextTrial minutes cap = some next) :
    minutes < next ∧ next ≤ cap := by
  unfold nextTrial at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  omega

/-- Doubling: unless the cap or the first minute intervenes. -/
theorem nextTrial_doubles (minutes cap : ℕ) (h0 : 0 < minutes) (hc : 2 * minutes ≤ cap) :
    nextTrial minutes cap = some (2 * minutes) := by
  unfold nextTrial
  have : ¬cap ≤ minutes := by omega
  simp only [this, ite_false, Option.some.injEq]
  omega

/-- While the bracket is wider than a minute, the halving trial lies strictly
inside it. -/
theorem bisectTrial_between (lo hi : ℕ) (h : 1 < hi - lo) :
    lo < bisectTrial lo hi ∧ bisectTrial lo hi < hi := by
  unfold bisectTrial
  omega

/-- Whichever way the halving trial comes out, the bracket gets narrower. -/
theorem bisectTrial_narrows (lo hi : ℕ) (h : 1 < hi - lo) :
    hi - bisectTrial lo hi < hi - lo ∧ bisectTrial lo hi - lo < hi - lo := by
  unfold bisectTrial
  omega

/-- A bracket of width `w` closes in at most `w - 1` halvings: each one leaves
at most half, rounded up. -/
theorem bisectTrial_halves (lo hi : ℕ) (h : 1 < hi - lo) :
    hi - bisectTrial lo hi ≤ (hi - lo + 1) / 2 ∧ bisectTrial lo hi - lo ≤ (hi - lo + 1) / 2 := by
  unfold bisectTrial
  omega

/-- The search's state, field for field as `HoldSearch` in `src/plan.rs`. -/
structure HoldSearch where
  /-- Longest hold tried that did not clear; zero before any has. -/
  lo : ℕ
  /-- Shortest hold tried that cleared. -/
  hi : Option ℕ
  /-- The hold to try next. -/
  trial : ℕ

/-- A search that has tried nothing, starting at one minute. -/
def HoldSearch.init : HoldSearch := ⟨0, none, 1⟩

/-- What one step of the search leads to. -/
inductive SearchStep
  | next (s : HoldSearch)
  | settled (minutes : ℕ)
  | tooLong

/-- One step: take in whether the current trial cleared, and choose the next.
Mirrors `HoldSearch::advance`; `tooLong` is its `StopTooLong` error. -/
def HoldSearch.advance (s : HoldSearch) (cleared : Bool) (cap : ℕ) : SearchStep :=
  if cleared then
    if s.trial - s.lo ≤ 1 then .settled s.trial
    else .next ⟨s.lo, some s.trial, bisectTrial s.lo s.trial⟩
  else
    match s.hi with
    | some h => if h - s.trial ≤ 1 then .settled h else .next ⟨s.trial, some h, bisectTrial s.trial h⟩
    | none =>
      match nextTrial s.trial cap with
      | none => .tooLong
      | some t => .next ⟨s.trial, none, t⟩

/-- Run the search against a clearing test, for at most `fuel` trials. `none`
when the fuel runs out; `some none` when the cap is reported. -/
def runSearch (clears : ℕ → Bool) (cap : ℕ) : ℕ → HoldSearch → Option (Option ℕ)
  | 0, _ => none
  | fuel + 1, s =>
    match s.advance (clears s.trial) cap with
    | .tooLong => some none
    | .settled m => some (some m)
    | .next s' => runSearch clears cap fuel s'

/-- Trials the search may need under a cap. -/
def searchFuel (cap : ℕ) : ℕ := 2 * Nat.clog 2 cap + 2

/-- `m` is the shortest whole-minute hold, up to the cap, that clears. -/
def FirstClearing (clears : ℕ → Bool) (cap m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ cap ∧ clears m = true ∧ ∀ n, 1 ≤ n → n < m → clears n = false

/-- There is only one first clearing minute. -/
theorem firstClearing_unique (clears : ℕ → Bool) (cap m m' : ℕ)
    (h : FirstClearing clears cap m) (h' : FirstClearing clears cap m') : m = m' := by
  obtain ⟨h1, -, hc, hmin⟩ := h
  obtain ⟨h1', -, hc', hmin'⟩ := h'
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · simp [hmin' m h1 hlt] at hc
  · exact heq
  · simp [hmin m' h1' hgt] at hc'

private theorem clog_halves (g : ℕ) (hg : 2 ≤ g) :
    Nat.clog 2 ((g + 1) / 2) + 1 = Nat.clog 2 g := by
  have h : g + 2 - 1 = g + 1 := by omega
  rw [Nat.clog_of_two_le (by norm_num) hg, h]

private theorem clog_double (t : ℕ) (ht : 1 ≤ t) : Nat.clog 2 (2 * t) = Nat.clog 2 t + 1 := by
  rw [Nat.clog_of_two_le (by norm_num) (by omega)]
  congr 2
  omega

section Search

variable (clears : ℕ → Bool) (cap : ℕ)
  (hmono : ∀ a b, a ≤ b → clears a = true → clears b = true)
include hmono

/-- Below a failed hold nothing clears. -/
private theorem below_failed (t : ℕ) (ht : clears t = false) :
    ∀ n, 1 ≤ n → n ≤ t → clears n = false := by
  intro n _ hn
  by_contra hc
  simp [hmono n t hn (by simpa using hc)] at ht

/-- The bisection phase settles on the first clearing minute within
`clog₂` of the bracket's width trials. -/
private theorem run_bisect : ∀ g fuel lo h, h - lo = g → 2 ≤ g → h ≤ cap →
    clears h = true → (∀ n, 1 ≤ n → n ≤ lo → clears n = false) → Nat.clog 2 g ≤ fuel →
    ∃ m, runSearch clears cap fuel ⟨lo, some h, bisectTrial lo h⟩ = some (some m) ∧
      FirstClearing clears cap m := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro fuel lo h hg hg2 hcap hh hlo hfuel
  have hpos := Nat.clog_pos (b := 2) (by norm_num) hg2
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hhalf := clog_halves g hg2
  obtain ⟨hb0, hb1⟩ := bisectTrial_between lo h (by omega)
  obtain ⟨hn0, hn1⟩ := bisectTrial_halves lo h (by omega)
  set t := bisectTrial lo h with ht
  cases hct : clears t with
  | true =>
    simp only [runSearch, HoldSearch.advance, hct, ite_true]
    split_ifs with hgap
    · exact ⟨t, rfl, by omega, by omega, hct, fun n hn hnt => hlo n hn (by omega)⟩
    · have hmono_g := Nat.clog_mono_right 2 (show t - lo ≤ (g + 1) / 2 by omega)
      exact ih (t - lo) (by omega) f lo t rfl (by omega) (by omega) hct hlo (by omega)
  | false =>
    simp only [runSearch, HoldSearch.advance, hct, Bool.false_eq_true, ite_false]
    split_ifs with hgap
    · exact ⟨h, rfl, by omega, hcap, hh,
        fun n hn hnh => below_failed clears hmono t hct n hn (by omega)⟩
    · have hmono_g := Nat.clog_mono_right 2 (show h - t ≤ (g + 1) / 2 by omega)
      exact ih (h - t) (by omega) f t h rfl (by omega) hcap hh
        (below_failed clears hmono t hct) (by omega)

/-- The doubling phase, followed by bisection once a trial clears. -/
private theorem run_double (hcap : 1 ≤ cap) : ∀ k fuel lo t, cap - t = k → 1 ≤ t → t ≤ cap →
    lo < t → (∀ n, 1 ≤ n → n ≤ lo → clears n = false) →
    2 * Nat.clog 2 cap - Nat.clog 2 t + 1 + (if t < cap then 1 else 0) ≤ fuel →
    (clears cap = true → ∃ m, runSearch clears cap fuel ⟨lo, none, t⟩ = some (some m) ∧
      FirstClearing clears cap m) ∧
    (clears cap = false → runSearch clears cap fuel ⟨lo, none, t⟩ = some none) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro fuel lo t hk ht1 htc hlo hbelow hfuel
  have hct_le := Nat.clog_mono_right 2 htc
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by split_ifs at hfuel <;> omega⟩
  cases hct : clears t with
  | true =>
    have hcapc := hmono t cap htc hct
    refine ⟨fun _ => ?_, fun h => by simp [hcapc] at h⟩
    simp only [runSearch, HoldSearch.advance, hct, ite_true]
    split_ifs with hgap
    · exact ⟨t, rfl, ht1, htc, hct, fun n hn hnt => hbelow n hn (by omega)⟩
    · have hg := Nat.clog_mono_right 2 (show t - lo ≤ t by omega)
      exact run_bisect clears cap hmono (t - lo) f lo t rfl (by omega) htc hct hbelow
        (by split_ifs at hfuel <;> omega)
  | false =>
    have hbelow' := below_failed clears hmono t hct
    simp only [runSearch, HoldSearch.advance, hct, Bool.false_eq_true, ite_false]
    by_cases hdone : cap ≤ t
    · have htcap : t = cap := by omega
      subst htcap
      simp only [nextTrial, hdone, ite_true]
      exact ⟨fun h => by simp [hct] at h, fun _ => trivial⟩
    · have hlt : t < cap := by omega
      simp only [nextTrial, hdone, ite_false]
      have hnext : min (max (2 * t) 1) cap = min (2 * t) cap := by
        rw [max_eq_left (by omega)]
      rw [hnext]
      rw [ite_eq_left hlt] at hfuel
      have hfuel' : 2 * Nat.clog 2 cap - Nat.clog 2 (min (2 * t) cap) + 1 +
          (if min (2 * t) cap < cap then 1 else 0) ≤ f := by
        rcases le_total (2 * t) cap with h2 | h2
        · have h2c := Nat.clog_mono_right 2 h2
          rw [clog_double t ht1] at h2c
          rw [min_eq_left h2, clog_double t ht1]
          split_ifs <;> omega
        · rw [min_eq_right h2, ite_eq_right (lt_irrefl _)]
          omega
      exact ih (cap - min (2 * t) cap) (by omega) f t (min (2 * t) cap) rfl
        (by omega) (min_le_right _ _) (by omega) hbelow' hfuel'

/-- When the cap clears, the search settles on the first clearing minute,
within `searchFuel cap` trials. -/
theorem holdSearch_first_clearing (hcap : 1 ≤ cap) (h : clears cap = true) :
    ∃ m, runSearch clears cap (searchFuel cap) HoldSearch.init = some (some m) ∧
      FirstClearing clears cap m :=
  (run_double clears cap hmono hcap (cap - 1) _ 0 1 rfl le_rfl hcap (by norm_num)
    (fun n hn h0 => by omega) (by unfold searchFuel; split_ifs <;> simp)).1 h

/-- When the cap does not clear, the search reports it, within `searchFuel cap`
trials. -/
theorem holdSearch_too_long (hcap : 1 ≤ cap) (h : clears cap = false) :
    runSearch clears cap (searchFuel cap) HoldSearch.init = some none :=
  (run_double clears cap hmono hcap (cap - 1) _ 0 1 rfl le_rfl hcap (by norm_num)
    (fun n hn h0 => by omega) (by unfold searchFuel; split_ifs <;> simp)).2 h

end Search

end DecoSpec
