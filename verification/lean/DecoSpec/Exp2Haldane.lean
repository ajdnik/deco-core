import DecoSpec.Exp2Reduction

/-! The Haldane kernel over every finite, nonpositive exp2 argument.

`Exp2Limits.lean` and `Exp2Reduction.lean` bound the three regions libm 0.2.16
treats differently: near zero it returns one, past underflow zero, and in
between the rounded table/polynomial core, scaled. Here the regions are joined
into one description of libm's output and one bound that holds in all of them.

The exact outputs near zero and past underflow, and the central output's upper
bound of one, come from the Kani harnesses `exp2_nonpositive_tiny_range`,
`exp2_nonpositive_underflow_range` and `exp2_nonpositive_polynomial_range`. The
central output's lower bound of zero is proved here. -/
namespace DecoSpec

/-- Every finite binary64 value is an integer multiple of the least subnormal. -/
theorem binary64_subnormal_multiple (x : ℝ) (hx : Binary64Value x) :
    ∃ n : ℤ, x = n * (2 : ℝ) ^ (-1074 : ℤ) := by
  obtain ⟨m, e, -, he0, -, rfl⟩ := hx
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  have hsplit : (2 : ℝ) ^ e = (2 : ℝ) ^ (((e + 1074).toNat : ℕ) : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  rw [hsplit, zpow_natCast]
  push_cast
  ring

/-- A finite binary64 value above minus the least subnormal is nonnegative. -/
theorem binary64_value_nonneg (x : ℝ) (hx : Binary64Value x)
    (hlo : -((2 : ℝ) ^ (-1074 : ℤ)) < x) : 0 ≤ x := by
  obtain ⟨n, rfl⟩ := binary64_subnormal_multiple x hx
  have hq : 0 < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hn : -1 < n := by
    have : (-1 : ℝ) < n := by
      by_contra h
      push_neg at h
      nlinarith
    exact_mod_cast this
  exact mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ n by omega)) hq.le

/-- What libm's exp2 returns for a finite, nonpositive argument `x`, region by
region: exactly one near zero, zero past underflow, and in between the rounded
table/polynomial core scaled by `2^scale`. The regions may overlap at their
edges; each one alone bounds the error. -/
def Exp2Output (rnd : ℝ → ℝ) (x computed : ℝ) : Prop :=
  (-(1 / 2 ^ 54) ≤ x ∧ computed = 1) ∨
  (x ≤ -1075 ∧ computed = 0) ∨
  (-1075 < x ∧ ∃ (s uf z0 z : ℝ) (k : ℤ),
    Binary64Nearest (x + exp2Redux) s ∧ Binary64Nearest (s - exp2Redux) uf ∧
    Binary64Nearest (x - uf) z0 ∧ s = exp2Redux + k / 256 ∧
    Binary64Nearest (z0 - exp2TableOffset (exp2Index k)) z ∧
    Binary64Nearest (binary64Exp2Core rnd (exp2TableValue (exp2Index k)) z *
      (2 : ℝ) ^ exp2Scale k) computed)

/-- The scaled central output is never negative. -/
theorem binary64_exp2_central_nonneg (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd 31)
    (x s uf z0 z computed : ℝ) (k : ℤ) (hxv : Binary64Value x) (hx0 : -1075 < x) (hx1 : x ≤ 0)
    (hs : Binary64Nearest (x + exp2Redux) s)
    (huf : Binary64Nearest (s - exp2Redux) uf)
    (hz0 : Binary64Nearest (x - uf) z0) (hsk : s = exp2Redux + k / 256)
    (hz : Binary64Nearest (z0 - exp2TableOffset (exp2Index k)) z)
    (hres : Binary64Nearest (binary64Exp2Core rnd (exp2TableValue (exp2Index k)) z *
      (2 : ℝ) ^ exp2Scale k) computed) : 0 ≤ computed := by
  obtain ⟨k', hsk', hacc⟩ := binary64_exp2_central_accuracy rnd hr x s uf z0 hxv hx0 hx1 hs huf hz0
  have hkk : k = k' := by
    have : (k : ℝ) = k' := by linarith
    exact_mod_cast this
  subst hkk
  have h := abs_le.mp (hacc z computed hz hres)
  have he := Real.exp_pos (x * Real.log 2)
  have hq : 0 < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hsmall : Real.exp (x * Real.log 2) / 10 ^ 12 ≤ Real.exp (x * Real.log 2) :=
    div_le_self he.le (by norm_num)
  have h1 := h.1
  apply binary64_value_nonneg computed hres.1
  -- Name the least subnormal so linarith treats it as one quantity.
  generalize (2 : ℝ) ^ (-1074 : ℤ) = q at h1 hq ⊢
  linarith

/-- One bound for the Haldane kernel over every finite, nonpositive exp2
argument, whichever region of libm's exp2 it falls in. -/
theorem binary64_haldane_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd 31)
    (initial inspired t halfTime argument computed : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ halfTime)
    (hdiv : Binary64Nearest (-t / halfTime) argument)
    (hexp : Exp2Output rnd argument computed) (hd1 : computed ≤ 1) :
    |binary64Interpolation rnd initial inspired computed -
      haldane initial inspired (decayRate halfTime) t| ≤
      16 * ((1 / 10 ^ 12 + (2 : ℝ) ^ (-1074 : ℤ) / 2) + Real.log 2 *
        (|(-t / halfTime)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2)) + 1 / 10 ^ 13 := by
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl1 : Real.log 2 ≤ 7 / 10 := by linarith [log_two_certified_bounds.2]
  have hq : 0 < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hdivb : 0 ≤ Real.log 2 * (|(-t / halfTime)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2) :=
    mul_nonneg hl0 (by positivity)
  rcases hexp with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, s, uf, z0, z, k, hs, huf, hz0, hsk, hz, hres⟩
  · have h := binary64_haldane_tiny_error rnd hr initial inspired t halfTime argument
      hi0 hi1 hp0 hp1 ht0 ht1 hh hdiv hx
    have htiny : Real.log 2 / 2 ^ 54 ≤ 1 / 10 ^ 12 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    linarith
  · have h := binary64_haldane_underflow_error rnd hr initial inspired t halfTime argument
      hi0 hi1 hp0 hp1 ht0 ht1 hh hdiv hx
    have hunder : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 10 ^ 12 := by norm_num
    linarith
  · have hx1 : argument ≤ 0 := binary64_nearest_nonpositive _ _
      (haldane_argument_nonpos t halfTime ht0 (by linarith)) hdiv
    have hd0 := binary64_exp2_central_nonneg rnd hr argument s uf z0 z computed k hdiv.1 hx hx1
      hs huf hz0 hsk hz hres
    obtain ⟨k', hsk', hacc⟩ := binary64_haldane_central_error rnd hr initial inspired t halfTime
      argument s uf z0 hi0 hi1 hp0 hp1 ht0 ht1 hh hdiv hx hs huf hz0
    have hkk : k = k' := by
      have : (k : ℝ) = k' := by linarith
      exact_mod_cast this
    subst hkk
    exact hacc z computed hz hres hd0 hd1

end DecoSpec
