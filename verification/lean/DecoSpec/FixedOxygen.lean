import DecoSpec.FixedPressure
import DecoSpec.FixedUptake
import DecoSpec.Oxygen

/-! The CNS clock's recovery and its limit table in fixed point:
`decay_cns_unchecked` and `interpolate` in `src/oxygen.rs`.

The oxygen units (OTU) and the limit past the table's end go through `log2` and
`exp2` of a pressure, which these files do not cover; `verification/lean/FIXED.md`
says how they are checked. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- `decay_cns_unchecked`, with the 90 minute half-time in milliseconds. -/
def cnsRecoveryFx (current : ℤ) (t : ℕ) : ℤ := current - scaleFx current (uptakeOf t 5400000)

/-- Recovery never raises the clock or takes it below zero. -/
theorem cnsRecoveryFx_range (current : ℤ) (t : ℕ) (hc : 0 ≤ current) :
    0 ≤ cnsRecoveryFx current t ∧ cnsRecoveryFx current t ≤ current := by
  have h := (scaleFx_range current _ (uptakeOf_error t 5400000 (by norm_num)).1).1 hc
  unfold cnsRecoveryFx; omega

/-- The computed recovery is within half a step of the real one, and the kernel's
error on the clock's own size. -/
theorem cnsRecoveryFx_error (current : ℤ) (t : ℕ) (hc : 0 ≤ current) :
    |(cnsRecoveryFx current t : ℝ) / 2 ^ 40 -
      cnsRecovery ((current : ℝ) / 2 ^ 40) ((t : ℝ) / 60000)| ≤
        1 / 2 ^ 41 + (current : ℝ) / 2 ^ 40 * (((t : ℝ) + 8) / 2 ^ 64) := by
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  have hcR : (0 : ℝ) ≤ (current : ℝ) / 2 ^ 40 := by
    have : (0 : ℝ) ≤ current := by exact_mod_cast hc
    positivity
  have e1 := scaleFx_error current (uptakeOf t 5400000)
  obtain ⟨-, e2⟩ := uptakeOf_error t 5400000 (by norm_num)
  have harg : (t : ℝ) / ((5400000 : ℕ) : ℝ) * Real.log 2 = decayRate 90 * (t / 60000) := by
    unfold decayRate; norm_num; ring
  rw [harg] at e2
  unfold cnsRecoveryFx cnsRecovery haldane
  rw [Int.cast_sub, show -decayRate 90 * ((t : ℝ) / 60000) = -(decayRate 90 * (t / 60000)) by ring]
  set E := Real.exp (-(decayRate 90 * ((t : ℝ) / 60000)))
  set u := (uptakeOf t 5400000 : ℝ) / 2 ^ 64
  set s := (scaleFx current (uptakeOf t 5400000) : ℝ)
  set c := (current : ℝ) / 2 ^ 40
  have e1' : |(s - current * u) / 2 ^ 40| ≤ 1 / 2 ^ 41 := by
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu]; exact e1.trans (by norm_num)
  have e2' : |c * (u - (1 - E))| ≤ c * ((t + 8) / 2 ^ 64) := by
    rw [abs_mul, abs_of_nonneg hcR]; exact mul_le_mul_of_nonneg_left e2 hcR
  have h := (abs_add_le _ _).trans (add_le_add e1' e2')
  rw [show ((current : ℝ) - s) / 2 ^ 40 - (0 + (c - 0) * E) =
    -((s - current * u) / 2 ^ 40 + c * (u - (1 - E))) by simp only [c]; ring, abs_neg]
  exact h

/-- One segment of `interpolate`, from `m₀` at `p₀` to `m₁` at `p₁`. -/
def cnsInterpFx (p₀ m₀ p₁ m₁ p : ℤ) : ℤ :=
  m₀ + scaleFx (m₁ - m₀) (shareFx (p - p₀).natAbs (p₁ - p₀).natAbs)

/-- Within a segment a higher pressure never gives a longer limit, and every limit
lies between the segment's two. The table's segments share their ends, so the
same holds along the whole table. -/
theorem cnsInterpFx_antitone (p₀ m₀ p₁ m₁ p q : ℤ) (hfall : m₁ ≤ m₀) (hp : p₀ ≤ p) (hpq : p ≤ q) :
    cnsInterpFx p₀ m₀ p₁ m₁ q ≤ cnsInterpFx p₀ m₀ p₁ m₁ p ∧
      m₁ ≤ cnsInterpFx p₀ m₀ p₁ m₁ p ∧ cnsInterpFx p₀ m₀ p₁ m₁ p ≤ m₀ := by
  have hs := shareFx_mono (p - p₀).natAbs (q - p₀).natAbs (p₁ - p₀).natAbs (by omega)
  have h1 := (scaleFx_mono (m₁ - m₀) _ _ hs).2 (by omega)
  have h2 := (scaleFx_range (m₁ - m₀) _ (shareFx_lt (p - p₀).natAbs (p₁ - p₀).natAbs)).2 (by omega)
  unfold cnsInterpFx
  omega

/-- The end of a segment is the table's own limit. -/
theorem cnsInterpFx_end (p₀ m₀ p₁ m₁ : ℤ) (h : (m₁ - m₀).natAbs < 2 ^ 62) :
    cnsInterpFx p₀ m₀ p₁ m₁ p₁ = m₁ := by
  have : shareFx (p₁ - p₀).natAbs (p₁ - p₀).natAbs = 2 ^ 64 - 1 := by simp [shareFx]
  unfold cnsInterpFx
  rw [this, scaleFx_whole _ h]; ring

end DecoSpec
