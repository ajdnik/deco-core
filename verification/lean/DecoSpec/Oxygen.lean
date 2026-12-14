import DecoSpec.Kinetics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real oxygen-clock specifications. The 0.5 threshold and 0.83 exponent
describe the implemented formula, not a medical safety theorem. Floating-point
pow accuracy, table refinement and overflow handling remain separate. -/
namespace DecoSpec

noncomputable def cnsCharge (current pressure duration limit : ℝ) : ℝ :=
  if pressure ≤ 1 / 2 then current else current + duration / limit

noncomputable def otuCharge (current pressure duration : ℝ) : ℝ :=
  if pressure ≤ 1 / 2 then current
  else current + duration * Real.rpow ((pressure - 1 / 2) / (1 / 2)) (83 / 100)

noncomputable def cnsRecovery (current elapsed : ℝ) : ℝ :=
  haldane current 0 (decayRate 90) elapsed

theorem oxygen_threshold_unchanged (cns otu pressure duration limit : ℝ)
    (hp : pressure ≤ 1 / 2) :
    cnsCharge cns pressure duration limit = cns ∧ otuCharge otu pressure duration = otu := by
  simp only [cnsCharge, otuCharge, ite_eq_left hp, and_self]

theorem cnsCharge_nondecreasing (current pressure duration limit : ℝ)
    (ht : 0 ≤ duration) (hl : 0 < limit) : current ≤ cnsCharge current pressure duration limit := by
  unfold cnsCharge
  split_ifs
  · rfl
  · exact le_add_of_nonneg_right (div_nonneg ht hl.le)

theorem otuCharge_nondecreasing (current pressure duration : ℝ) (ht : 0 ≤ duration) :
    current ≤ otuCharge current pressure duration := by
  unfold otuCharge
  split_ifs with hp
  · rfl
  · apply le_add_of_nonneg_right
    apply mul_nonneg ht
    apply Real.rpow_nonneg
    have : 0 ≤ pressure - 1 / 2 := by linarith
    exact div_nonneg this (by norm_num)

theorem cnsCharge_split (current pressure first second limit : ℝ) :
    cnsCharge (cnsCharge current pressure first limit) pressure second limit =
      cnsCharge current pressure (first + second) limit := by
  unfold cnsCharge
  split_ifs <;> ring

theorem otuCharge_split (current pressure first second : ℝ) :
    otuCharge (otuCharge current pressure first) pressure second =
      otuCharge current pressure (first + second) := by
  unfold otuCharge
  split_ifs <;> ring

theorem cnsRecovery_bounds (current elapsed : ℝ) (hc : 0 ≤ current) (ht : 0 ≤ elapsed) :
    0 ≤ cnsRecovery current elapsed ∧ cnsRecovery current elapsed ≤ current := by
  have h := haldane_containment current 0 (decayRate 90) elapsed
    (decayRate_positive 90 (by norm_num)).le ht
  simpa [cnsRecovery, min_eq_right hc, max_eq_left hc] using h

theorem cnsRecovery_half_time (current : ℝ) : cnsRecovery current 90 = current / 2 := by
  have h := haldane_at_halfTime current 0 90 (by norm_num)
  simpa [cnsRecovery] using h

theorem cnsRecovery_split (current first second : ℝ) :
    cnsRecovery (cnsRecovery current first) second = cnsRecovery current (first + second) := by
  exact (haldane_split current 0 (decayRate 90) first second).symm

end DecoSpec
