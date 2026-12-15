import DecoSpec.LoopRamp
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

/-- Two runs over the same time whose inspired pressures stay within `ε` end
within the larger of `ε` and their starting difference. -/
theorem tensionRun_close (x y : ℝ) (I J : ℝ → ℝ) (k T ε : ℝ) (hk : 0 < k) (hT : 0 ≤ T)
    (hI : Continuous I) (hJ : Continuous J) (hε : ∀ s ∈ Set.Icc 0 T, |I s - J s| ≤ ε) :
    |tensionRun x I k T - tensionRun y J k T| ≤ max |x - y| ε := by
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
  have h1 : |x - y| * Real.exp (-k * T) ≤ max |x - y| ε * Real.exp (-k * T) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hE0.le
  have h2 : ε * (1 - Real.exp (-k * T)) ≤ max |x - y| ε * (1 - Real.exp (-k * T)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  nlinarith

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

/-- A run over a window where the inspired pressure is affine is a Schreiner
update. -/
theorem tensionRun_affine (x : ℝ) (I : ℝ → ℝ) (k a b : ℝ) (hk : 0 < k) (hab : a ≤ b)
    (hI : AffineOn I a b) :
    tensionRun x (fun s => I (a + s)) k (b - a) =
      schreiner x (I a) ((I b - I a) / (b - a)) k (b - a) := by
  rw [← tensionRun_linear x (I a) ((I b - I a) / (b - a)) k (b - a) hk]
  refine tensionRun_congr _ _ _ _ _ (by linarith) (fun s hs => ?_)
  rw [hI (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ring_nf

theorem schreiner_zero (P A R k : ℝ) : schreiner P A R k 0 = P := by
  unfold schreiner; rw [mul_zero, Real.exp_zero]; ring

/-- `schreiner_duration_close` allowing an empty piece. -/
private theorem schreiner_scale_close (P A Δ k ℓ c δ : ℝ) (hk : 0 < k) (hℓ : 0 ≤ ℓ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hd : |c - 1| ≤ δ) :
    |schreiner P A (Δ / (c * ℓ)) k (c * ℓ) - schreiner P A (Δ / ℓ) k ℓ| ≤
      (2 * |A - P| + 3 * |Δ|) * δ := by
  rcases hℓ.lt_or_eq with hℓ | hℓ
  · refine schreiner_duration_close P A Δ k ℓ (c * ℓ) δ hk hℓ hδ0 hδ1 ?_
    rw [show c * ℓ - ℓ = (c - 1) * ℓ by ring, abs_mul, abs_of_pos hℓ]
    exact mul_le_mul_of_nonneg_right hd hℓ.le
  · subst hℓ
    simp only [mul_zero, schreiner_zero, sub_self, abs_zero]
    positivity

-- A three-piece composition; it needs more than the default elaboration budget.
set_option maxHeartbeats 1000000 in
/-- A run whose inspired pressure is affine on three consecutive windows, played
`c` times as slowly, ends within `30 M δ` of the original, for `|c - 1| ≤ δ` and
an inspired pressure and start of magnitude at most `M`. -/
theorem tensionRun_rescale (x : ℝ) (I : ℝ → ℝ) (k T c δ τ₁ τ₂ M : ℝ) (hk : 0 < k)
    (hI : Continuous I) (h0 : 0 ≤ τ₁) (h12 : τ₁ ≤ τ₂) (h2T : τ₂ ≤ T) (hc : 0 < c)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hd : |c - 1| ≤ δ)
    (ha₁ : AffineOn I 0 τ₁) (ha₂ : AffineOn I τ₁ τ₂) (ha₃ : AffineOn I τ₂ T)
    (hx : |x| ≤ M) (hb : ∀ s ∈ Set.Icc 0 T, |I s| ≤ M) :
    |tensionRun x (fun s => I (s / c)) k (c * T) - tensionRun x I k T| ≤ 30 * M * δ := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hx
  have hcne : c ≠ 0 := ne_of_gt hc
  set J := fun s => I (s / c)
  have hJ : Continuous J := hI.comp (continuous_id.div_const c)
  -- Split both runs at the piece ends.
  have hsplitI : tensionRun x I k T = tensionRun (tensionRun (tensionRun x I k τ₁)
      (fun s => I (τ₁ + s)) k (τ₂ - τ₁)) (fun s => I (τ₂ + s)) k (T - τ₂) := by
    have e1 := tensionRun_split x I k τ₁ (T - τ₁) hI
    have e2 := tensionRun_split (tensionRun x I k τ₁) (fun s => I (τ₁ + s)) k (τ₂ - τ₁) (T - τ₂)
      (by fun_prop)
    rw [show τ₁ + (T - τ₁) = T by ring] at e1
    rw [show τ₂ - τ₁ + (T - τ₂) = T - τ₁ by ring] at e2
    rw [e1, e2]
    congr 1
    ext s; ring_nf
  have hsplitJ : tensionRun x J k (c * T) = tensionRun (tensionRun (tensionRun x J k (c * τ₁))
      (fun s => J (c * τ₁ + s)) k (c * (τ₂ - τ₁))) (fun s => J (c * τ₂ + s)) k (c * (T - τ₂)) := by
    have e1 := tensionRun_split x J k (c * τ₁) (c * (T - τ₁)) hJ
    have e2 := tensionRun_split (tensionRun x J k (c * τ₁)) (fun s => J (c * τ₁ + s)) k
      (c * (τ₂ - τ₁)) (c * (T - τ₂)) (by fun_prop)
    rw [show c * τ₁ + c * (T - τ₁) = c * T by ring] at e1
    rw [show c * (τ₂ - τ₁) + c * (T - τ₂) = c * (T - τ₁) by ring] at e2
    rw [e1, e2]
    congr 1
    ext s; simp only [J]; ring_nf
  -- Each piece of each run is a Schreiner update.
  have hpieceI : ∀ a b P, a ≤ b → AffineOn I a b →
      tensionRun P (fun s => I (a + s)) k (b - a) =
        schreiner P (I a) ((I b - I a) / (b - a)) k (b - a) :=
    fun a b P hab hab' => tensionRun_affine P I k a b hk hab hab'
  have hpieceJ : ∀ a b P, a ≤ b → AffineOn I a b →
      tensionRun P (fun s => J (c * a + s)) k (c * (b - a)) =
        schreiner P (I a) ((I b - I a) / (c * (b - a))) k (c * (b - a)) := by
    intro a b P hab hab'
    rw [← tensionRun_linear P (I a) ((I b - I a) / (c * (b - a))) k (c * (b - a)) hk]
    refine tensionRun_congr _ _ _ _ _ (by positivity) (fun s hs => ?_)
    simp only [J]
    have hs' : a + s / c ∈ Set.Icc a b := by
      constructor
      · have : 0 ≤ s / c := div_nonneg hs.1 hc.le
        linarith
      · have : s / c ≤ b - a := by rw [div_le_iff₀ hc]; linarith [hs.2]
        linarith
    rw [show (c * a + s) / c = a + s / c by field_simp, hab' _ hs']
    rcases hab.lt_or_eq with hlt | heq
    · field_simp; ring
    · subst heq; simp
  have hfirstI : tensionRun x I k τ₁ = tensionRun x (fun s => I (0 + s)) k (τ₁ - 0) := by
    simp only [zero_add, sub_zero]
  have hfirstJ : tensionRun x J k (c * τ₁) = tensionRun x (fun s => J (c * 0 + s)) k (c * (τ₁ - 0)) := by
    simp only [mul_zero, zero_add, sub_zero]
  rw [hsplitI, hsplitJ, hfirstI, hfirstJ, hpieceI 0 τ₁ x h0 ha₁, hpieceJ 0 τ₁ x h0 ha₁,
    hpieceJ τ₁ τ₂ _ h12 ha₂, hpieceI τ₁ τ₂ _ h12 ha₂, hpieceJ τ₂ T _ h2T ha₃, hpieceI τ₂ T _ h2T ha₃]
  -- The real tensions at the piece ends, bounded by `M`.
  have hbnd : ∀ τ, 0 ≤ τ → τ ≤ T → |tensionRun x I k τ| ≤ M := by
    intro τ hτ hτT
    have := tensionRun_bounds x I k τ (-M) M hk hτ hI (abs_le.mp hx)
      (fun s hs => abs_le.mp (hb s ⟨hs.1, hs.2.trans hτT⟩))
    exact abs_le.mpr this
  have hP1 : schreiner x (I 0) ((I τ₁ - I 0) / (τ₁ - 0)) k (τ₁ - 0) = tensionRun x I k τ₁ := by
    rw [hfirstI, hpieceI 0 τ₁ x h0 ha₁]
  have hP2 : schreiner (tensionRun x I k τ₁) (I τ₁) ((I τ₂ - I τ₁) / (τ₂ - τ₁)) k (τ₂ - τ₁) =
      tensionRun x I k τ₂ := by
    rw [← hpieceI τ₁ τ₂ _ h12 ha₂, ← tensionRun_split x I k τ₁ (τ₂ - τ₁) hI]
    congr 1; ring
  have hIb : ∀ s ∈ Set.Icc 0 T, |I s| ≤ M := hb
  have hI0 := hIb 0 ⟨le_rfl, h0.trans (h12.trans h2T)⟩
  have hI1 := hIb τ₁ ⟨h0, h12.trans h2T⟩
  have hI2 := hIb τ₂ ⟨h0.trans h12, h2T⟩
  have hI3 := hIb T ⟨h0.trans (h12.trans h2T), le_rfl⟩
  have hR1 := hbnd τ₁ h0 (h12.trans h2T)
  have hR2 := hbnd τ₂ (h0.trans h12) h2T
  -- Per piece: the duration change, then carrying the incoming difference.
  have step : ∀ P P' A Δ ℓ, 0 ≤ ℓ → |A| ≤ M → |P| ≤ M → |Δ| ≤ 2 * M →
      |schreiner P' A (Δ / (c * ℓ)) k (c * ℓ) - schreiner P A (Δ / ℓ) k ℓ| ≤
        |P' - P| + 10 * M * δ := by
    intro P P' A Δ ℓ hℓ hA hP hΔ
    have h1 := schreiner_close P' P A A (Δ / (c * ℓ)) (Δ / (c * ℓ)) k (c * ℓ) hk (by positivity)
    simp only [sub_self, abs_zero, mul_zero, add_zero] at h1
    rw [max_eq_left (abs_nonneg _)] at h1
    have h2 := schreiner_scale_close P A Δ k ℓ c δ hk hℓ hδ0 hδ1 hd
    have hAP : |A - P| ≤ 2 * M := by
      have := abs_sub A P; linarith
    have h3 : (2 * |A - P| + 3 * |Δ|) * δ ≤ 10 * M * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ0; linarith
    have := abs_sub_le (schreiner P' A (Δ / (c * ℓ)) k (c * ℓ)) (schreiner P A (Δ / (c * ℓ)) k (c * ℓ))
      (schreiner P A (Δ / ℓ) k ℓ)
    linarith
  have hd1 : |I τ₁ - I 0| ≤ 2 * M := by have := abs_sub (I τ₁) (I 0); linarith
  have hd2 : |I τ₂ - I τ₁| ≤ 2 * M := by have := abs_sub (I τ₂) (I τ₁); linarith
  have hd3 : |I T - I τ₂| ≤ 2 * M := by have := abs_sub (I T) (I τ₂); linarith
  have s1 := step x x (I 0) (I τ₁ - I 0) (τ₁ - 0) (by linarith) hI0 hx hd1
  rw [sub_self, abs_zero, zero_add, hP1] at s1
  set Q1 := schreiner x (I 0) ((I τ₁ - I 0) / (c * (τ₁ - 0))) k (c * (τ₁ - 0))
  have s2 := step (tensionRun x I k τ₁) Q1 (I τ₁) (I τ₂ - I τ₁) (τ₂ - τ₁) (by linarith) hI1 hR1 hd2
  rw [hP2] at s2
  set Q2 := schreiner Q1 (I τ₁) ((I τ₂ - I τ₁) / (c * (τ₂ - τ₁))) k (c * (τ₂ - τ₁))
  have s3 := step (tensionRun x I k τ₂) Q2 (I τ₂) (I T - I τ₂) (T - τ₂) (by linarith) hI2 hR2 hd3
  have : schreiner (schreiner (schreiner x (I 0) ((I τ₁ - I 0) / (τ₁ - 0)) k (τ₁ - 0)) (I τ₁)
      ((I τ₂ - I τ₁) / (τ₂ - τ₁)) k (τ₂ - τ₁)) (I τ₂) ((I T - I τ₂) / (T - τ₂)) k (T - τ₂) =
      schreiner (tensionRun x I k τ₂) (I τ₂) ((I T - I τ₂) / (T - τ₂)) k (T - τ₂) := by
    rw [hP1, hP2]
  rw [this]
  linarith

end DecoSpec
