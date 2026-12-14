import DecoSpec.Exp2Haldane
import DecoSpec.CeilingRounding
import DecoSpec.Oxygen

/-! CNS recovery under binary64 rounding.

`decay_cns_unchecked` in `src/oxygen.rs` multiplies the CNS clock by
`exp2(-t / 90)` for a positive surface interval `t`. The division and the
product are rounded, and `exp2` is libm's, whose accuracy over every finite,
nonpositive argument is certified in `Exp2Reduction.lean` and
`Exp2Limits.lean`. This file composes them with the real recovery formula
`cnsRecovery` from `Oxygen.lean`. -/
namespace DecoSpec

-- 2^-1074 is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- libm's exp2 is within `10^-12 + 2^-1074` of the real `2^x` for every
finite, nonpositive binary64 argument, whichever of its regions `x` is in. -/
theorem exp2Output_accuracy (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd 31) (x d : ℝ)
    (hxv : Binary64Value x) (hx : x ≤ 0) (hexp : Exp2Output rnd x d) :
    |d - Real.exp (x * Real.log 2)| ≤ 1 / 10 ^ 12 + (2 : ℝ) ^ (-1074 : ℤ) := by
  have hq : 0 < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hl1 : Real.log 2 ≤ 7 / 10 := by linarith [log_two_certified_bounds.2]
  rcases hexp with ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ | ⟨hx0, s, uf, z0, z, k, hs, huf, hz0, hsk, hz, hres⟩
  · have h := exp2_tiny_accuracy x hx0 hx
    have : Real.log 2 / 2 ^ 54 ≤ 1 / 10 ^ 12 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  · have h := exp2_underflow_accuracy x hx0
    have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 10 ^ 12 := by norm_num
    linarith
  · obtain ⟨k', hsk', hacc⟩ := binary64_exp2_central_accuracy rnd hr x s uf z0 hxv hx0 hx hs huf hz0
    have hkk : k = k' := by
      have : (k : ℝ) = k' := by linarith
      exact_mod_cast this
    subst hkk
    have h := hacc z d hz hres
    have hE : Real.exp (x * Real.log 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx (Real.log_nonneg (by norm_num)))
    have : Real.exp (x * Real.log 2) / 10 ^ 12 ≤ 1 / 10 ^ 12 :=
      div_le_div_of_nonneg_right hE (by norm_num)
    linarith

/-- `decay_cns_unchecked` in binary64. `argument` is the rounded `-t / 90` and
`decay` is what libm's exp2 returns for it. -/
noncomputable def fpCnsRecovery (rnd : ℝ → ℝ) (current t decay : ℝ) : ℝ :=
  if 0 < t then rnd (current * decay) else current

-- 2^-1074 is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- The computed CNS recovery is within a fixed small budget of the real one,
for a clock of at most 16 (1600%) and any finite surface interval. The last
term is the rounded division's, which grows with the interval while the clock
itself decays. -/
theorem fpCnsRecovery_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (current t argument decay : ℝ) (hc0 : 0 ≤ current) (hc1 : current ≤ 16)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max)
    (hdiv : Binary64Nearest (-t / 90) argument) (hexp : Exp2Output rnd argument decay) :
    |fpCnsRecovery rnd current t decay - cnsRecovery current t| ≤
      1 / 2 ^ 47 + 16 * (1 / 10 ^ 12 + (2 : ℝ) ^ (-1074 : ℤ)) +
        16 * (Real.log 2 * (|(-t / 90)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2)) := by
  have hq : 0 < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdivb : 0 ≤ Real.log 2 * (|(-t / 90)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2) :=
    mul_nonneg hl0 (by positivity)
  have hreal : cnsRecovery current t = current * Real.exp ((-t / 90) * Real.log 2) := by
    rw [cnsRecovery, haldane, decayRate_exponent]; ring
  rw [hreal]
  unfold fpCnsRecovery
  split_ifs with htp
  swap
  · -- No time has passed: nothing changes, in either.
    have : t = 0 := le_antisymm (not_lt.mp htp) ht0
    subst this
    norm_num
    positivity
  have hr31 : RoundsNearestOn rnd 31 := fun x hx => hr x (hx.trans (by norm_num))
  have hx : argument ≤ 0 := binary64_nearest_nonpositive _ _
    (haldane_argument_nonpos t 90 ht0 (by norm_num)) hdiv
  have hacc := exp2Output_accuracy rnd hr31 argument decay hdiv.1 hx hexp
  set E := Real.exp (argument * Real.log 2)
  set Eq := Real.exp ((-t / 90) * Real.log 2)
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx hl0)
  have hEq : |E - Eq| ≤ Real.log 2 * (|(-t / 90)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2) := by
    have hl := nonpositive_exp_lipschitz (argument * Real.log 2) ((-t / 90) * Real.log 2)
      (mul_nonpos_of_nonpos_of_nonneg hx hl0)
      (mul_nonpos_of_nonpos_of_nonneg (haldane_argument_nonpos t 90 ht0 (by norm_num)) hl0)
    rw [← sub_mul, abs_mul, abs_of_nonneg hl0] at hl
    have hdiv' := binary64_haldane_division_error t 90 argument ht0 ht1 (by norm_num) hdiv
    calc |E - Eq| ≤ |argument - -t / 90| * Real.log 2 := hl
      _ ≤ (|(-t / 90)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hdiv' hl0
      _ = _ := by ring
  -- The product stays small enough for the fixed rounding error.
  have hd : |decay| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub decay E
    have hEn : |E| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact hE1
    have : (1 : ℝ) / 10 ^ 12 + (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := by
      have : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 := by
        rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith [show (1 : ℝ) / 10 ^ 12 ≤ 1 / 2 by norm_num]
    linarith
  have hprod : |current * decay| ≤ 64 := by
    rw [abs_mul, abs_of_nonneg hc0]; nlinarith [abs_nonneg decay]
  have hround := rnd_error_64 rnd (2 ^ 60) _ hr (by norm_num) hprod
  have hid : rnd (current * decay) - current * Eq =
      (rnd (current * decay) - current * decay) + current * (decay - E) + current * (E - Eq) := by
    ring
  rw [hid]
  have h3 : |current * (decay - E)| ≤ 16 * (1 / 10 ^ 12 + (2 : ℝ) ^ (-1074 : ℤ)) := by
    rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul hc1 hacc (abs_nonneg _) (by norm_num)
  have h4 : |current * (E - Eq)| ≤
      16 * (Real.log 2 * (|(-t / 90)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2)) := by
    rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul hc1 hEq (abs_nonneg _) (by norm_num)
  have h5 := abs_add_le ((rnd (current * decay) - current * decay) + current * (decay - E))
    (current * (E - Eq))
  have h6 := abs_add_le (rnd (current * decay) - current * decay) (current * (decay - E))
  linarith

end DecoSpec
