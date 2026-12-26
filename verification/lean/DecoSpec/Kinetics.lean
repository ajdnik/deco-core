import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Real-number specification of one inert gas in one tissue compartment.
Pressures use bar, time uses minutes, and k is the positive decay rate (1/min).
These theorems say nothing about the library's arithmetic; the `Fixed*` files do.
-/
namespace DecoSpec

/-- Constant inspired pressure, with arbitrary initial tissue pressure. -/
noncomputable def haldane (initial inspired k t : ℝ) : ℝ :=
  inspired + (initial - inspired) * Real.exp (-k * t)

/-- Linear inspired pressure ramp `start + rate * t`. -/
noncomputable def schreiner (initial start rate k t : ℝ) : ℝ :=
  start + rate * (t - 1 / k) -
    (start - initial - rate / k) * Real.exp (-k * t)

theorem haldane_initial (initial inspired k : ℝ) :
    haldane initial inspired k 0 = initial := by
  simp [haldane]

theorem haldane_equilibrium (pressure k t : ℝ) :
    haldane pressure pressure k t = pressure := by
  simp [haldane]

theorem schreiner_initial (initial start rate k : ℝ) :
    schreiner initial start rate k 0 = initial := by
  simp only [schreiner, mul_zero, Real.exp_zero, zero_sub, mul_one]
  ring

theorem schreiner_stationary (initial start k t : ℝ) :
    schreiner initial start 0 k t = haldane initial start k t := by
  simp only [schreiner, haldane, zero_mul, zero_div, sub_zero, add_zero]
  ring

theorem decay_range (k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    0 < Real.exp (-k * t) ∧ Real.exp (-k * t) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hk ht]

theorem haldane_containment (initial inspired k t : ℝ)
    (hk : 0 ≤ k) (ht : 0 ≤ t) :
    min initial inspired ≤ haldane initial inspired k t ∧
      haldane initial inspired k t ≤ max initial inspired := by
  obtain ⟨he, he1⟩ := decay_range k t hk ht
  rcases le_total initial inspired with h | h
  · rw [min_eq_left h, max_eq_right h]
    unfold haldane
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) he.le,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he1)]
  · rw [min_eq_right h, max_eq_left h]
    unfold haldane
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) he.le,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he1)]

private theorem decay_derivative (k t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-k * s))
      (-k * Real.exp (-k * t)) t := by
  exact ((hasDerivAt_id t).const_mul (-k)).exp.congr_deriv
    (show Real.exp (-k * t) * (-k * 1) = _ by ring)

/-- The constant-pressure expression satisfies the tissue uptake ODE. -/
theorem haldane_ode (initial inspired k t : ℝ) :
    HasDerivAt (haldane initial inspired k)
      (k * (inspired - haldane initial inspired k t)) t := by
  exact ((hasDerivAt_const t inspired).add
    ((decay_derivative k t).const_mul (initial - inspired))).congr_deriv
    (by unfold haldane; ring)

/-- The moving-pressure expression satisfies the linear-ramp uptake ODE. -/
theorem schreiner_ode (initial start rate k t : ℝ) (hk : k ≠ 0) :
    HasDerivAt (schreiner initial start rate k)
      (k * (start + rate * t - schreiner initial start rate k t)) t := by
  exact (((hasDerivAt_const t start).add
    (((hasDerivAt_id t).sub_const (1 / k)).const_mul rate)).sub
    ((decay_derivative k t).const_mul (start - initial - rate / k))).congr_deriv
    (by unfold schreiner; field_simp; ring)

/-- The real decay rate corresponding to a half-time. -/
noncomputable def decayRate (halfTime : ℝ) : ℝ := Real.log 2 / halfTime

theorem decayRate_positive (halfTime : ℝ) (hh : 0 < halfTime) :
    0 < decayRate halfTime := by
  exact div_pos (Real.log_pos (by norm_num)) hh

/-- Coefficients in the moving-pressure solution form a convex combination. -/
theorem ramp_weight_bounds (x : ℝ) (hx : 0 < x) :
    Real.exp (-x) ≤ (1 - Real.exp (-x)) / x ∧
      (1 - Real.exp (-x)) / x ≤ 1 := by
  have he := (Real.exp_pos (-x)).le
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) he
  constructor
  · apply (le_div_iff₀ hx).mpr
    nlinarith
  · apply (div_le_iff₀ hx).mpr
    have h := Real.add_one_le_exp (-x)
    linarith

theorem schreiner_convex_form (initial start rate k t : ℝ)
    (hk : k ≠ 0) (ht : t ≠ 0) :
    schreiner initial start rate k t =
      Real.exp (-k * t) * initial +
      ((1 - Real.exp (-k * t)) / (k * t) - Real.exp (-k * t)) * start +
      (1 - (1 - Real.exp (-k * t)) / (k * t)) * (start + rate * t) := by
  unfold schreiner
  field_simp
  ring

/-- A linear pressure ramp stays inside any interval containing its initial
 tissue tension and both inspired-pressure endpoints. Rates may have either sign. -/
theorem schreiner_bounds (initial start rate k t lo hi : ℝ)
    (hk : 0 < k) (ht : 0 < t)
    (hi0 : lo ≤ initial) (hi1 : initial ≤ hi)
    (hs0 : lo ≤ start) (hs1 : start ≤ hi)
    (he0 : lo ≤ start + rate * t) (he1 : start + rate * t ≤ hi) :
    lo ≤ schreiner initial start rate k t ∧
      schreiner initial start rate k t ≤ hi := by
  obtain ⟨hq0, hq1⟩ := ramp_weight_bounds (k * t) (mul_pos hk ht)
  simp only [← neg_mul] at hq0 hq1
  have hw0 := (Real.exp_pos (-k * t)).le
  have hw1 := sub_nonneg.mpr hq0
  have hw2 := sub_nonneg.mpr hq1
  rw [schreiner_convex_form initial start rate k t (ne_of_gt hk) (ne_of_gt ht)]
  constructor
  · nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hi0),
      mul_nonneg hw1 (sub_nonneg.mpr hs0),
      mul_nonneg hw2 (sub_nonneg.mpr he0)]
  · nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hi1),
      mul_nonneg hw1 (sub_nonneg.mpr hs1),
      mul_nonneg hw2 (sub_nonneg.mpr he1)]

/-- Spending one half-time moves exactly halfway to inspired pressure. -/
theorem haldane_at_halfTime (initial inspired halfTime : ℝ) (hh : 0 < halfTime) :
    haldane initial inspired (decayRate halfTime) halfTime = (initial + inspired) / 2 := by
  have hx : -(decayRate halfTime) * halfTime = -Real.log 2 := by
    unfold decayRate
    field_simp
  unfold haldane
  rw [hx, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Splitting a constant-pressure exposure leaves the real solution unchanged. -/
theorem haldane_split (initial inspired k t s : ℝ) :
    haldane initial inspired k (t + s) =
      haldane (haldane initial inspired k t) inspired k s := by
  unfold haldane
  rw [show -k * (t + s) = -k * t + -k * s by ring, Real.exp_add]
  ring

/-- Splitting a linear ramp requires advancing its inspired-pressure origin. -/
theorem schreiner_split (initial start rate k t s : ℝ) :
    schreiner initial start rate k (t + s) =
      schreiner (schreiner initial start rate k t) (start + rate * t) rate k s := by
  unfold schreiner
  rw [show -k * (t + s) = -k * t + -k * s by ring, Real.exp_add]
  ring

/-- Include time zero in the moving-pressure enclosure theorem. -/
theorem schreiner_bounds_nonnegative_time (initial start rate k t lo hi : ℝ)
    (hk : 0 < k) (ht : 0 ≤ t)
    (hi0 : lo ≤ initial) (hi1 : initial ≤ hi)
    (hs0 : lo ≤ start) (hs1 : start ≤ hi)
    (he0 : lo ≤ start + rate * t) (he1 : start + rate * t ≤ hi) :
    lo ≤ schreiner initial start rate k t ∧
      schreiner initial start rate k t ≤ hi := by
  rcases eq_or_lt_of_le ht with hz | hp
  · subst t
    simpa only [schreiner_initial] using And.intro hi0 hi1
  · exact schreiner_bounds initial start rate k t lo hi hk hp hi0 hi1 hs0 hs1 he0 he1

end DecoSpec
