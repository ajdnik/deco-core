import DecoSpec.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The tissue equation with any continuous inspired pressure, in integral form.

`dP/ds = k (I(s) - P)` from `P(0) = x` has the solution

```text
P(T) = x e^(-kT) + ∫₀ᵀ k e^(-k(T-s)) I(s) ds
```

(`tensionRun`). For a linear `I` this is the Schreiner equation
(`tensionRun_linear`). A run splits at any time into two runs
(`tensionRun_split`); two runs whose inspired pressures stay within `ε` of
each other end within the larger of `ε` and their starting difference
(`tensionRun_close`); and a run stays within any interval that holds its start
and its inspired pressure (`tensionRun_bounds`). These state a rebreather loop
leg that crosses a boundary where the loop changes character exactly, without
cutting it into pieces. -/
namespace DecoSpec

open intervalIntegral

/-- The tension after `T` minutes from `x`, breathing `I(s)` at time `s`. -/
noncomputable def tensionRun (x : ℝ) (I : ℝ → ℝ) (k T : ℝ) : ℝ :=
  x * Real.exp (-k * T) + ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * I s

private theorem kernel_continuous (I : ℝ → ℝ) (k T : ℝ) (hI : Continuous I) :
    Continuous (fun s => k * Real.exp (-k * (T - s)) * I s) := by
  fun_prop

/-- The kernel integrated against a linear input. -/
theorem kernel_integral_linear (A R k T : ℝ) (hk : 0 < k) :
    ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * (A + R * s) =
      A + R * (T - 1 / k) - (A - R / k) * Real.exp (-k * T) := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s => Real.exp (-k * (T - s)) * (A + R * s - R / k))
        (k * Real.exp (-k * (T - s)) * (A + R * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -k * (T - s)) k s := by
      have := ((hasDerivAt_id s).const_sub T).const_mul (-k)
      simpa using this
    have h3 : HasDerivAt (fun s => Real.exp (-k * (T - s)) * (A + R * s - R / k))
        (Real.exp (-k * (T - s)) * k * (A + R * s - R / k) + Real.exp (-k * (T - s)) * (R * 1)) s :=
      (h1.exp).mul (((hasDerivAt_id s).const_mul R).const_add A |>.sub_const (R / k))
    convert h3 using 1
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((kernel_continuous (fun s => A + R * s) k T (by fun_prop)).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
  ring_nf

/-- For a linear inspired pressure, the run is the Schreiner equation. -/
theorem tensionRun_linear (x A R k T : ℝ) (hk : 0 < k) :
    tensionRun x (fun s => A + R * s) k T = schreiner x A R k T := by
  unfold tensionRun schreiner
  rw [kernel_integral_linear A R k T hk]
  ring

/-- The kernel's total weight over `T` minutes. -/
theorem kernel_integral_one (k T : ℝ) (hk : 0 < k) :
    ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) = 1 - Real.exp (-k * T) := by
  have := kernel_integral_linear 1 0 k T hk
  simp only [zero_mul, add_zero, zero_div, sub_zero, mul_one, one_mul] at this
  exact this

/-- A run splits at any time `T₁` into a run from the tension then. -/
theorem tensionRun_split (x : ℝ) (I : ℝ → ℝ) (k T₁ T₂ : ℝ) (hI : Continuous I) :
    tensionRun x I k (T₁ + T₂) =
      tensionRun (tensionRun x I k T₁) (fun s => I (T₁ + s)) k T₂ := by
  unfold tensionRun
  have hc := kernel_continuous I k (T₁ + T₂) hI
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 T₁) (hc.intervalIntegrable T₁ _)]
  -- The first part: the earlier run's integral, decayed over `T₂`.
  have h1 : ∫ s in (0 : ℝ)..T₁, k * Real.exp (-k * (T₁ + T₂ - s)) * I s =
      Real.exp (-k * T₂) * ∫ s in (0 : ℝ)..T₁, k * Real.exp (-k * (T₁ - s)) * I s := by
    rw [← integral_const_mul]
    congr 1
    ext s
    rw [show -k * (T₁ + T₂ - s) = -k * T₂ + -k * (T₁ - s) by ring, Real.exp_add]
    ring
  -- The second part: shifted to start at zero.
  have h2 : ∫ s in T₁..(T₁ + T₂), k * Real.exp (-k * (T₁ + T₂ - s)) * I s =
      ∫ s in (0 : ℝ)..T₂, k * Real.exp (-k * (T₂ - s)) * I (T₁ + s) := by
    have := integral_comp_add_left (fun s => k * Real.exp (-k * (T₁ + T₂ - s)) * I s) T₁
      (a := 0) (b := T₂)
    simp only [add_zero] at this
    rw [← this]
    congr 1
    ext s
    rw [show T₁ + T₂ - (T₁ + s) = T₂ - s by ring]
  rw [h1, h2, show -k * (T₁ + T₂) = -k * T₁ + -k * T₂ by ring, Real.exp_add]
  ring

/-- Two runs over the same time whose inspired pressures stay within `ε`: the
starting difference decays, and `ε` takes its place. -/
theorem tensionRun_close_weighted (x y : ℝ) (I J : ℝ → ℝ) (k T ε : ℝ) (hk : 0 < k) (hT : 0 ≤ T)
    (hI : Continuous I) (hJ : Continuous J) (hε : ∀ s ∈ Set.Icc 0 T, |I s - J s| ≤ ε) :
    |tensionRun x I k T - tensionRun y J k T| ≤
      |x - y| * Real.exp (-k * T) + ε * (1 - Real.exp (-k * T)) := by
  unfold tensionRun
  have hcI := kernel_continuous I k T hI
  have hcJ := kernel_continuous J k T hJ
  rw [show x * Real.exp (-k * T) + (∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * I s) -
      (y * Real.exp (-k * T) + ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * J s) =
      (x - y) * Real.exp (-k * T) +
        ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * (I s - J s) by
    have : ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * (I s - J s) =
        (∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * I s) -
          ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * J s := by
      rw [← integral_sub (hcI.intervalIntegrable _ _) (hcJ.intervalIntegrable _ _)]
      congr 1; ext s; ring
    rw [this]; ring]
  obtain ⟨hE0, hE1⟩ := decay_range k T hk.le hT
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0 ⟨le_rfl, hT⟩)
  have hD : Continuous (fun s => k * Real.exp (-k * (T - s)) * (I s - J s)) :=
    kernel_continuous (fun s => I s - J s) k T (hI.sub hJ)
  have hint : |∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * (I s - J s)| ≤
      ε * (1 - Real.exp (-k * T)) := by
    refine (abs_integral_le_integral_abs hT).trans ?_
    rw [← kernel_integral_one k T hk, ← integral_const_mul]
    refine integral_mono_on hT (hD.abs.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s => ε * (k * Real.exp (-k * (T - s))))).intervalIntegrable _ _)
      (fun s hs => ?_)
    rw [abs_mul, abs_of_pos (mul_pos hk (Real.exp_pos _))]
    calc k * Real.exp (-k * (T - s)) * |I s - J s| ≤ k * Real.exp (-k * (T - s)) * ε :=
          mul_le_mul_of_nonneg_left (hε s hs) (mul_pos hk (Real.exp_pos _)).le
      _ = ε * (k * Real.exp (-k * (T - s))) := by ring
  have := abs_add_le ((x - y) * Real.exp (-k * T))
    (∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * (I s - J s))
  rw [abs_mul, abs_of_pos hE0] at this
  linarith

/-- Two runs over the same time whose inspired pressures stay within `ε` end
within the larger of `ε` and their starting difference. -/
theorem tensionRun_close (x y : ℝ) (I J : ℝ → ℝ) (k T ε : ℝ) (hk : 0 < k) (hT : 0 ≤ T)
    (hI : Continuous I) (hJ : Continuous J) (hε : ∀ s ∈ Set.Icc 0 T, |I s - J s| ≤ ε) :
    |tensionRun x I k T - tensionRun y J k T| ≤ max |x - y| ε := by
  have h := tensionRun_close_weighted x y I J k T ε hk hT hI hJ hε
  obtain ⟨hE0, hE1⟩ := decay_range k T hk.le hT
  have h1 : |x - y| * Real.exp (-k * T) ≤ max |x - y| ε * Real.exp (-k * T) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le
  have h2 : ε * (1 - Real.exp (-k * T)) ≤ max |x - y| ε * (1 - Real.exp (-k * T)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  nlinarith

/-- A larger difference `ε + M` for a time `T` adds at most `k T M` to what the
smaller one allows. -/
theorem tensionRun_close_brief (x y : ℝ) (I J : ℝ → ℝ) (k T ε M m : ℝ) (hk : 0 < k) (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hI : Continuous I) (hJ : Continuous J)
    (hε : ∀ s ∈ Set.Icc 0 T, |I s - J s| ≤ ε + M) (hx : |x - y| ≤ m) (hm : ε ≤ m) :
    |tensionRun x I k T - tensionRun y J k T| ≤ m + k * T * M := by
  have h := tensionRun_close_weighted x y I J k T (ε + M) hk hT hI hJ hε
  obtain ⟨hE0, hE1⟩ := decay_range k T hk.le hT
  have hE2 := Real.add_one_le_exp (-k * T)
  have h1 : |x - y| * Real.exp (-k * T) ≤ m * Real.exp (-k * T) :=
    mul_le_mul_of_nonneg_right hx hE0.le
  have h2 : ε * (1 - Real.exp (-k * T)) ≤ m * (1 - Real.exp (-k * T)) :=
    mul_le_mul_of_nonneg_right hm (by linarith)
  have h3 : M * (1 - Real.exp (-k * T)) ≤ M * (k * T) :=
    mul_le_mul_of_nonneg_left (by linarith) hM
  linarith

/-- A run stays within any interval that holds its start and its inspired
pressure. -/
theorem tensionRun_bounds (x : ℝ) (I : ℝ → ℝ) (k T lo hi : ℝ) (hk : 0 < k) (hT : 0 ≤ T)
    (hI : Continuous I) (hx : lo ≤ x ∧ x ≤ hi) (hb : ∀ s ∈ Set.Icc 0 T, lo ≤ I s ∧ I s ≤ hi) :
    lo ≤ tensionRun x I k T ∧ tensionRun x I k T ≤ hi := by
  obtain ⟨hE0, hE1⟩ := decay_range k T hk.le hT
  have hc := kernel_continuous I k T hI
  have hw : Continuous (fun s => k * Real.exp (-k * (T - s))) := by fun_prop
  have hlo : lo * (1 - Real.exp (-k * T)) ≤
      ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * I s := by
    rw [← kernel_integral_one k T hk, ← integral_const_mul]
    refine integral_mono_on hT ((hw.const_mul lo).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun s hs => ?_)
    have := mul_le_mul_of_nonneg_left (hb s hs).1 (mul_pos hk (Real.exp_pos (-k * (T - s)))).le
    linarith
  have hhi : ∫ s in (0 : ℝ)..T, k * Real.exp (-k * (T - s)) * I s ≤
      hi * (1 - Real.exp (-k * T)) := by
    rw [← kernel_integral_one k T hk, ← integral_const_mul]
    refine integral_mono_on hT (hc.intervalIntegrable _ _) ((hw.const_mul hi).intervalIntegrable _ _)
      (fun s hs => ?_)
    have := mul_le_mul_of_nonneg_left (hb s hs).2 (mul_pos hk (Real.exp_pos (-k * (T - s)))).le
    linarith
  unfold tensionRun
  constructor <;> nlinarith

/-- A run depends only on the inspired pressure over its own time. -/
theorem tensionRun_congr (x : ℝ) (I J : ℝ → ℝ) (k T : ℝ) (hT : 0 ≤ T)
    (h : ∀ s ∈ Set.Icc 0 T, I s = J s) : tensionRun x I k T = tensionRun x J k T := by
  unfold tensionRun
  congr 1
  refine integral_congr (fun s hs => ?_)
  rw [Set.uIcc_of_le hT] at hs
  simp only [h s hs]

/-- No time, no change. -/
theorem tensionRun_zero (x : ℝ) (I : ℝ → ℝ) (k : ℝ) : tensionRun x I k 0 = x := by
  simp [tensionRun]

/-- `I` is affine on `[a, b]`: it follows the line through its values at the ends. -/
def AffineOn (I : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ s ∈ Set.Icc a b, I s = I a + (I b - I a) / (b - a) * (s - a)

/-- Two runs whose inspired pressures are within `ε` in the middle of the run,
on `[a, b]` if that is an interval, and within `ε + M` before and after. -/
theorem tensionRun_close_ends (x y : ℝ) (I J : ℝ → ℝ) (k T a b ε M : ℝ) (hk : 0 < k)
    (h0a : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hM : 0 ≤ M) (hI : Continuous I) (hJ : Continuous J)
    (hmid : a < b → ∀ s ∈ Set.Icc a b, |I s - J s| ≤ ε) (hall : ∀ s ∈ Set.Icc 0 T, |I s - J s| ≤ ε + M) :
    |tensionRun x I k T - tensionRun y J k T| ≤ max |x - y| ε + k * (a + (T - b)) * M := by
  set m := max |x - y| ε
  have hsI := fun c d => tensionRun_split x I k c d hI
  have hsJ := fun c d => tensionRun_split y J k c d hJ
  have h1 := tensionRun_close_brief x y I J k a ε M m hk h0a hM hI hJ
    (fun s hs => hall s ⟨hs.1, by linarith [hs.2]⟩) (le_max_left _ _) (le_max_right _ _)
  have hkaM : 0 ≤ k * a * M := by positivity
  have h2' : |tensionRun x I k b - tensionRun y J k b| ≤ m + k * a * M := by
    rcases eq_or_lt_of_le hab with heq | hlt
    · rw [← heq]; exact h1
    · have h2 := tensionRun_close (tensionRun x I k a) (tensionRun y J k a) (fun s => I (a + s))
        (fun s => J (a + s)) k (b - a) ε hk (by linarith) (by fun_prop) (by fun_prop)
        (fun s hs => hmid hlt (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      rw [← hsI, ← hsJ, show a + (b - a) = b by ring] at h2
      exact h2.trans (max_le h1 (by linarith [le_max_right |x - y| ε]))
  have h3 := tensionRun_close_brief (tensionRun x I k b) (tensionRun y J k b) (fun s => I (b + s))
    (fun s => J (b + s)) k (T - b) ε M (m + k * a * M) hk (by linarith) hM (by fun_prop)
    (by fun_prop) (fun s hs => hall (b + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩) h2'
    (by linarith [le_max_right |x - y| ε])
  rw [← hsI, ← hsJ, show b + (T - b) = T by ring] at h3
  linarith

end DecoSpec
