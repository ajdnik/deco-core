import Mathlib.Tactic.Linarith

/-! The planner's search for the shortest whole-minute stop.

Trial lengths double until a hold clears the stop, then the bracket between
the longest hold that did not clear and the shortest that did is halved down
to adjacent minutes. These are the arithmetic facts that make each step of
that search make progress. They say nothing about whether a longer hold is
always easier to leave. -/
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
  simp only [this, if_false, Option.some.injEq]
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

end DecoSpec
