import DecoSpec.FixedRamp
import DecoSpec.TensionRun

/-! One tissue update in fixed point, against the real tissue equation.

`haldane_tension` and `schreiner_tension` in `src/tissue.rs` move a tension by
its uptake of the difference to the starting inspired pressure, plus the ramp's
share of the change. Pressures are integers in steps of `2^-40` bar. The real
update is `tensionRun`, the solution of the tissue equation for the real
inspired pressure over the same time. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- One update: `P` is the tension, `A` and `E` the inspired pressure at the start
and the end, `t` the duration and `h` the half-time in milliseconds. With `A = E`
the second product is zero, which is the constant-depth path. -/
def fxStep (P A E : ℤ) (t h : ℕ) : ℤ :=
  if t = 0 then P
  else P + scaleFx (A - P) (uptakeOf t h) + scaleFx (E - A) (rampOf t h)

/-- The code skips a compartment already at a steady inspired pressure; the
update would not change it. -/
theorem fxStep_steady (P : ℤ) (t h : ℕ) : fxStep P P P t h = P := by
  simp [fxStep, scaleFx_zero]

/-- Milliseconds as minutes. -/
noncomputable def minutes (t : ℕ) : ℝ := (t : ℝ) / 60000

theorem minutes_nonneg (t : ℕ) : 0 ≤ minutes t := by unfold minutes; positivity

/-- The rate constant of a half-time in milliseconds, per minute. -/
noncomputable def msRate (h : ℕ) : ℝ := decayRate (minutes h)

theorem msRate_pos (h : ℕ) (hh : 0 < h) : 0 < msRate h :=
  decayRate_positive _ (by unfold minutes; have : (0 : ℝ) < h := by exact_mod_cast hh
                           positivity)

theorem msRate_minutes (t h : ℕ) : msRate h * minutes t = t / h * Real.log 2 := by
  unfold msRate decayRate minutes
  by_cases hh : (h : ℝ) = 0
  · simp [hh]
  · field_simp

/-- What one update may add to the difference between the computed and the real
tension: half a step for each product, and the kernels' error. A hold has one
product, a depth change two. -/
noncomputable def holdBudget (t : ℕ) : ℝ := 1 / 2 ^ 41 + ((t : ℝ) + 10) / 2 ^ 56

noncomputable def rampBudget (t : ℕ) : ℝ := 1 / 2 ^ 40 + ((t : ℝ) + 10) / 2 ^ 56

theorem holdBudget_nonneg (t : ℕ) : 0 ≤ holdBudget t := by unfold holdBudget; positivity
theorem rampBudget_nonneg (t : ℕ) : 0 ≤ rampBudget t := by unfold rampBudget; positivity
theorem holdBudget_le_ramp (t : ℕ) : holdBudget t ≤ rampBudget t := by
  unfold holdBudget rampBudget
  have : (1 : ℝ) / 2 ^ 41 ≤ 1 / 2 ^ 40 := by norm_num
  linarith

/-- The update written with the lag. -/
theorem schreiner_lag (P A D k T : ℝ) (hk : 0 < k) (hT : 0 < T) :
    schreiner P A (D / T) k T =
      P + (A - P) * (1 - Real.exp (-(k * T))) + D * (1 - lag (k * T)) := by
  unfold schreiner lag
  rw [show -k * T = -(k * T) by ring]
  field_simp
  ring

/-- One computed update, against the exact solution for a straight line between the
computed inspired pressures. -/
theorem fxStep_exact (P A E : ℤ) (t h : ℕ) (ht : 0 < t) (ht1 : t ≤ 2 ^ 50) (hh : 0 < h)
    (hh1 : h ≤ 2 ^ 26) (hAP : |((A - P : ℤ) : ℝ)| ≤ 32 * 2 ^ 40)
    (hEA : |((E - A : ℤ) : ℝ)| ≤ 32 * 2 ^ 40) :
    |(fxStep P A E t h : ℝ) / 2 ^ 40 -
      schreiner (P / 2 ^ 40) (A / 2 ^ 40) ((E / 2 ^ 40 - A / 2 ^ 40) / minutes t) (msRate h)
        (minutes t)| ≤ if A = E then holdBudget t else rampBudget t := by
  have hT : 0 < minutes t := by
    unfold minutes; have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  rw [schreiner_lag _ _ _ _ _ (msRate_pos h hh) hT, msRate_minutes]
  obtain ⟨-, hU⟩ := uptakeOf_error t h hh
  obtain ⟨-, hR⟩ := rampOf_error t h ht ht1 hh hh1
  have e1 := scaleFx_error (A - P) (uptakeOf t h)
  have e2 := scaleFx_error (E - A) (rampOf t h)
  unfold fxStep
  rw [ite_eq_right (by omega : ¬t = 0)]
  set u := (uptakeOf t h : ℝ) / 2 ^ 64
  set r := (rampOf t h : ℝ) / 2 ^ 64
  set U := 1 - Real.exp (-(t / h * Real.log 2))
  set L := 1 - lag (t / h * Real.log 2)
  set s1 := scaleFx (A - P) (uptakeOf t h)
  rw [Int.cast_add, Int.cast_add]
  have k1 : |((A - P : ℤ) : ℝ) * (u - U)| ≤ 32 * 2 ^ 40 * ((t + 8) / 2 ^ 64) := by
    rw [abs_mul]; exact mul_le_mul hAP hU (abs_nonneg _) (by positivity)
  have k2 : |((E - A : ℤ) : ℝ) * (r - L)| ≤ 32 * 2 ^ 40 * ((7 * t + 70) / 2 ^ 64) := by
    rw [abs_mul]; exact mul_le_mul hEA hR (abs_nonneg _) (by positivity)
  have hsplit : ((P : ℝ) + s1 + (scaleFx (E - A) (rampOf t h) : ℝ)) / 2 ^ 40 -
      ((P : ℝ) / 2 ^ 40 + ((A : ℝ) / 2 ^ 40 - P / 2 ^ 40) * U +
        ((E : ℝ) / 2 ^ 40 - A / 2 ^ 40) * L) =
      ((((s1 : ℝ) - ((A - P : ℤ) : ℝ) * u) + ((A - P : ℤ) : ℝ) * (u - U)) +
        (((scaleFx (E - A) (rampOf t h) : ℝ) - ((E - A : ℤ) : ℝ) * r) +
          ((E - A : ℤ) : ℝ) * (r - L))) / 2 ^ 40 := by
    push_cast; ring
  rw [hsplit, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40),
    div_le_iff₀ (by positivity)]
  have b1 := (abs_add_le _ _).trans (add_le_add e1 k1)
  have b2 := (abs_add_le _ _).trans (add_le_add e2 k2)
  split_ifs with hAE
  · subst hAE
    simp only [sub_self, scaleFx_zero, Int.cast_zero, zero_mul, add_zero]
    refine b1.trans ?_
    unfold holdBudget
    have : (0 : ℝ) ≤ t := by positivity
    rw [show (1 / 2 ^ 41 + ((t : ℝ) + 10) / 2 ^ 56) * 2 ^ 40 = 1 / 2 + (t + 10) / 2 ^ 16 by
      ring, show 32 * 2 ^ 40 * (((t : ℝ) + 8) / 2 ^ 64) = (t + 8) / 2 ^ 19 by ring]
    have : ((t : ℝ) + 8) / 2 ^ 19 ≤ (t + 10) / 2 ^ 16 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  · refine ((abs_add_le _ _).trans (add_le_add b1 b2)).trans ?_
    unfold rampBudget
    rw [show (1 / 2 ^ 40 + ((t : ℝ) + 10) / 2 ^ 56) * 2 ^ 40 = 1 + (t + 10) / 2 ^ 16 by ring,
      show 32 * 2 ^ 40 * (((t : ℝ) + 8) / 2 ^ 64) = (t + 8) / 2 ^ 19 by ring,
      show 32 * 2 ^ 40 * ((7 * (t : ℝ) + 70) / 2 ^ 64) = (7 * t + 70) / 2 ^ 19 by ring]
    have : (0 : ℝ) ≤ t := by positivity
    have : ((t : ℝ) + 8) / 2 ^ 19 + (7 * t + 70) / 2 ^ 19 ≤ (t + 10) / 2 ^ 16 := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith

/-- The straight line between two computed inspired pressures, in bar. -/
noncomputable def fxLine (A E : ℤ) (T s : ℝ) : ℝ :=
  (A : ℝ) / 2 ^ 40 + ((E : ℝ) / 2 ^ 40 - A / 2 ^ 40) / T * s

theorem fxLine_continuous (A E : ℤ) (T : ℝ) : Continuous (fxLine A E T) := by
  unfold fxLine; fun_prop

/-- One computed update against the real tissue equation from another tension:
the difference carries over, and the update adds its budget. Before `a` and after
`b` the computed inspired pressure may be a further `M` out. -/
theorem fxStep_close (P A E : ℤ) (t h : ℕ) (y ε M a b : ℝ) (I : ℝ → ℝ) (ht1 : t ≤ 2 ^ 50)
    (hh : 0 < h) (hh1 : h ≤ 2 ^ 26) (hAP : |((A - P : ℤ) : ℝ)| ≤ 32 * 2 ^ 40)
    (hEA : |((E - A : ℤ) : ℝ)| ≤ 32 * 2 ^ 40) (hI : Continuous I)
    (h0a : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ minutes t) (hM : 0 ≤ M)
    (hmid : a < b → ∀ s ∈ Set.Icc a b, |fxLine A E (minutes t) s - I s| ≤ ε)
    (hall : ∀ s ∈ Set.Icc 0 (minutes t), |fxLine A E (minutes t) s - I s| ≤ ε + M) :
    |(fxStep P A E t h : ℝ) / 2 ^ 40 - tensionRun y I (msRate h) (minutes t)| ≤
      max |(P : ℝ) / 2 ^ 40 - y| ε + msRate h * (a + (minutes t - b)) * M +
        if A = E then holdBudget t else rampBudget t := by
  have hk := msRate_pos h hh
  have hrun := tensionRun_close_ends (P / 2 ^ 40) y (fxLine A E (minutes t)) I (msRate h)
    (minutes t) a b ε M hk h0a hab hbT hM (fxLine_continuous A E _) hI hmid hall
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have h0 : minutes 0 = 0 := by simp [minutes]
    have hb : (0 : ℝ) ≤ if A = E then holdBudget 0 else rampBudget 0 := by
      split_ifs; exacts [holdBudget_nonneg 0, rampBudget_nonneg 0]
    rw [h0, tensionRun_zero, tensionRun_zero] at hrun
    rw [h0, tensionRun_zero]
    simp only [fxStep, ite_true]
    linarith
  · have hex := fxStep_exact P A E t h ht ht1 hh hh1 hAP hEA
    rw [← tensionRun_linear _ _ _ _ _ hk] at hex
    have := abs_sub_le ((fxStep P A E t h : ℝ) / 2 ^ 40)
      (tensionRun (P / 2 ^ 40) (fxLine A E (minutes t)) (msRate h) (minutes t))
      (tensionRun y I (msRate h) (minutes t))
    have hex' : |(fxStep P A E t h : ℝ) / 2 ^ 40 -
        tensionRun (P / 2 ^ 40) (fxLine A E (minutes t)) (msRate h) (minutes t)| ≤
          if A = E then holdBudget t else rampBudget t := hex
    linarith

/-- The same when the inspired pressures stay within `ε` throughout. -/
theorem fxStep_close_steady (P A E : ℤ) (t h : ℕ) (y ε : ℝ) (I : ℝ → ℝ) (ht1 : t ≤ 2 ^ 50)
    (hh : 0 < h) (hh1 : h ≤ 2 ^ 26) (hAP : |((A - P : ℤ) : ℝ)| ≤ 32 * 2 ^ 40)
    (hEA : |((E - A : ℤ) : ℝ)| ≤ 32 * 2 ^ 40) (hI : Continuous I)
    (hall : ∀ s ∈ Set.Icc 0 (minutes t), |fxLine A E (minutes t) s - I s| ≤ ε) :
    |(fxStep P A E t h : ℝ) / 2 ^ 40 - tensionRun y I (msRate h) (minutes t)| ≤
      max |(P : ℝ) / 2 ^ 40 - y| ε + if A = E then holdBudget t else rampBudget t := by
  have := fxStep_close P A E t h y ε 0 0 (minutes t) I ht1 hh hh1 hAP hEA hI le_rfl
    (minutes_nonneg t) le_rfl le_rfl (fun _ => hall) (fun s hs => by rw [add_zero]; exact hall s hs)
  simpa using this

/-- A line that is within `ε` of another at both ends of an interval is within `ε`
throughout. -/
theorem line_close (T A E A' E' ε s : ℝ) (hs : s ∈ Set.Icc 0 T) (hA : |A - A'| ≤ ε)
    (hE : |E - E'| ≤ ε) : |(A + (E - A) / T * s) - (A' + (E' - A') / T * s)| ≤ ε := by
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with hT | hT
  · have : s = 0 := le_antisymm (hs.2.trans hT.symm.le) hs.1
    subst this; simpa using hA
  · set w := s / T
    have hw0 : 0 ≤ w := div_nonneg hs.1 hT.le
    have hw1 : w ≤ 1 := (div_le_one hT).mpr hs.2
    rw [show (A + (E - A) / T * s) - (A' + (E' - A') / T * s) =
      (1 - w) * (A - A') + w * (E - E') by simp only [w]; field_simp; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (by linarith : 0 ≤ 1 - w)]
    nlinarith

end DecoSpec
