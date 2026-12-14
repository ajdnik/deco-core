import DecoSpec.Rounding
import Mathlib.Algebra.Order.Floor.Ring

/-! Finite binary64 value semantics and nearest-rounding contracts.
Signed zeros have the same real interpretation. NaNs and infinities are outside
this relation. No assertion about a compiler or hardware is introduced as an axiom.
The bounds hold for either tie choice, hence also for ties-to-even. -/
namespace DecoSpec

/-- Noncanonical dyadic representation of finite binary64 real values.
The exponent -1074 includes the entire subnormal grid. -/
def Binary64Value (x : ℝ) : Prop :=
  ∃ (m e : ℤ), |m| < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧ x = m * (2 : ℝ) ^ e

/-- Relational nearest rounding; finiteness is part of the operation contract. -/
def Binary64Nearest (x rounded : ℝ) : Prop :=
  Binary64Value rounded ∧ ∀ y, Binary64Value y → |rounded - x| ≤ |y - x|

/-- `rnd` rounds to nearest on every exact result of magnitude at most `bound`.
This is the primitive-operation contract the composed theorems assume. -/
def RoundsNearestOn (rnd : ℝ → ℝ) (bound : ℝ) : Prop :=
  ∀ x, |x| ≤ bound → Binary64Nearest x (rnd x)

/-- Real interpretation of finite IEEE sign, biased exponent and fraction fields.
Exponent zero uses the subnormal grid; both signed zeros interpret as zero. -/
noncomputable def binary64Decode (negative : Bool) (exponent fraction : ℕ) : ℝ :=
  let m : ℤ := if exponent = 0 then fraction else 2 ^ 52 + fraction
  let e : ℤ := if exponent = 0 then -1074 else (exponent : ℤ) - 1075
  (if negative then -(m : ℝ) else (m : ℝ)) * (2 : ℝ) ^ e

/-- Every finite binary64 field encoding belongs to the rounding format. -/
theorem binary64_decode_value (negative : Bool) (exponent fraction : ℕ)
    (he : exponent < 2047) (hf : fraction < 2 ^ 52) :
    Binary64Value (binary64Decode negative exponent fraction) := by
  let m : ℤ := if exponent = 0 then fraction else 2 ^ 52 + fraction
  let e : ℤ := if exponent = 0 then -1074 else (exponent : ℤ) - 1075
  have hm0 : 0 ≤ m := by dsimp [m]; split_ifs <;> positivity
  have hm1 : m < 2 ^ 53 := by dsimp [m]; split_ifs <;> omega
  have he0 : -1074 ≤ e := by dsimp [e]; split_ifs <;> omega
  have he1 : e ≤ 971 := by dsimp [e]; split_ifs <;> omega
  cases negative with
  | false => exact ⟨m, e, by rwa [abs_of_nonneg hm0], he0, he1, rfl⟩
  | true =>
    refine ⟨-m, e, ?_, he0, he1, ?_⟩
    · rwa [abs_neg, abs_of_nonneg hm0]
    · simp [binary64Decode, m, e]

/-- Nearest rounding preserves nonpositive arguments, including negative zero
under the real interpretation. -/
theorem binary64_nearest_nonpositive (x rounded : ℝ) (hx : x ≤ 0)
    (hr : Binary64Nearest x rounded) : rounded ≤ 0 := by
  have hz : Binary64Value 0 := ⟨0, -1074, by norm_num, by norm_num, by norm_num, by simp⟩
  have h := hr.2 0 hz
  rw [zero_sub, abs_neg, abs_of_nonpos hx] at h
  have := (abs_le.mp h).2
  linarith

/-- A representable exact result has zero rounding error. -/
theorem binary64_nearest_exact (x rounded : ℝ)
    (hx : Binary64Value x) (hr : Binary64Nearest x rounded) : rounded = x := by
  have h := hr.2 x hx
  simpa only [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] using h

/-- Nearest rounding is within half a step of the `2^e` grid whenever the grid
point nearest `x` is representable. -/
private theorem binary64_round_to_grid (x rounded : ℝ) (e : ℤ)
    (hv : Binary64Value ((⌊x / (2 : ℝ) ^ e + 1 / 2⌋ : ℝ) * (2 : ℝ) ^ e))
    (hr : Binary64Nearest x rounded) : |rounded - x| ≤ (2 : ℝ) ^ e / 2 := by
  have hq : 0 < (2 : ℝ) ^ e := zpow_pos (by norm_num) _
  have hl := mul_le_mul_of_nonneg_right (Int.floor_le (x / (2 : ℝ) ^ e + 1 / 2)) hq.le
  have hh := mul_le_mul_of_nonneg_right
    (Int.lt_floor_add_one (x / (2 : ℝ) ^ e + 1 / 2)).le hq.le
  have hcancel : x / (2 : ℝ) ^ e * (2 : ℝ) ^ e = x := div_mul_cancel₀ _ (ne_of_gt hq)
  exact (hr.2 _ hv).trans (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)

/-- The nearest grid index stays within half a step of the scaled value. -/
private theorem grid_index_bounds (x : ℝ) (e : ℤ) (bound : ℝ) (hx : |x / (2 : ℝ) ^ e| ≤ bound) :
    -bound - 1 < (⌊x / (2 : ℝ) ^ e + 1 / 2⌋ : ℝ) ∧
      (⌊x / (2 : ℝ) ^ e + 1 / 2⌋ : ℝ) ≤ bound + 1 / 2 := by
  have hlo := Int.floor_le (x / (2 : ℝ) ^ e + 1 / 2)
  have hhi := Int.lt_floor_add_one (x / (2 : ℝ) ^ e + 1 / 2)
  have hab := abs_le.mp hx
  constructor <;> linarith

/-- A nearby finite grid point bounds nearest rounding, even across underflow.
The margin ensures the constructed significand fits in 53 bits. -/
theorem binary64_grid_error (x rounded : ℝ) (e : ℤ)
    (he0 : -1074 ≤ e) (he1 : e ≤ 971)
    (hx : |x / (2 : ℝ) ^ e| ≤ 2 ^ 53 - 1)
    (hr : Binary64Nearest x rounded) : |rounded - x| ≤ (2 : ℝ) ^ e / 2 := by
  obtain ⟨hlo, hhi⟩ := grid_index_bounds x e _ hx
  have hmreal : |(⌊x / (2 : ℝ) ^ e + 1 / 2⌋ : ℝ)| < (2 : ℝ) ^ 53 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hm : |⌊x / (2 : ℝ) ^ e + 1 / 2⌋| < (2 : ℤ) ^ 53 := by exact_mod_cast hmreal
  exact binary64_round_to_grid x rounded e ⟨_, e, hm, he0, he1, rfl⟩ hr

/-- Uniform absolute budget used by the interpolation proof. This includes
arbitrarily tiny exact results; there is no normal-number precondition. -/
theorem binary64_small_error (x rounded : ℝ) (hx : |x| ≤ 31)
    (hr : Binary64Nearest x rounded) : |rounded - x| ≤ 1 / 2 ^ 48 := by
  have hgrid : |x / (2 : ℝ) ^ (-48 : ℤ)| ≤ 2 ^ 53 - 1 := by
    rw [abs_div, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    norm_num
    linarith
  have h := binary64_grid_error x rounded (-48) (by norm_num) (by norm_num) hgrid hr
  norm_num at h ⊢
  linarith

/-- Gradual-underflow rounding: at or below the smallest normal magnitude,
the absolute error is at most half the least positive subnormal. -/
theorem binary64_subnormal_error (x rounded : ℝ)
    (hx : |x| ≤ (2 : ℝ) ^ (-1022 : ℤ))
    (hr : Binary64Nearest x rounded) : |rounded - x| ≤ (2 : ℝ) ^ (-1074 : ℤ) / 2 := by
  apply binary64_grid_error x rounded (-1074) (by norm_num) (by norm_num) _ hr
  rw [abs_div, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
  apply (div_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
  apply hx.trans
  -- 2^-1074 is past the default limit on evaluated powers.
  set_option exponentiation.threshold 1100 in norm_num

private theorem binary64_grid_endpoint (m e : ℤ) (hm : |m| ≤ 2 ^ 53)
    (he0 : -1074 ≤ e) (he1 : e ≤ 970) : Binary64Value (m * (2 : ℝ) ^ e) := by
  rcases lt_or_eq_of_le hm with hm | hm
  · exact ⟨m, e, hm, he0, by linarith, rfl⟩
  · have hm' : m = 2 ^ 53 ∨ m = -(2 ^ 53) := (abs_eq (by norm_num)).mp hm
    rcases hm' with hm' | hm'
    · refine ⟨2 ^ 52, e + 1, by norm_num, by linarith, by linarith, ?_⟩
      rw [hm', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring
    · refine ⟨-(2 ^ 52), e + 1, by norm_num, by linarith, by linarith, ?_⟩
      rw [hm', zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring

private theorem binary64_full_grid_error (x rounded : ℝ) (e : ℤ)
    (he0 : -1074 ≤ e) (he1 : e ≤ 970)
    (hx : |x / (2 : ℝ) ^ e| ≤ 2 ^ 53)
    (hr : Binary64Nearest x rounded) : |rounded - x| ≤ (2 : ℝ) ^ e / 2 := by
  obtain ⟨hlo, hhi⟩ := grid_index_bounds x e _ hx
  have hmlo : -(2 ^ 53 : ℤ) - 1 < ⌊x / (2 : ℝ) ^ e + 1 / 2⌋ := by exact_mod_cast hlo
  have hmhi : ⌊x / (2 : ℝ) ^ e + 1 / 2⌋ < (2 ^ 53 : ℤ) + 1 := by
    have : (⌊x / (2 : ℝ) ^ e + 1 / 2⌋ : ℝ) < (2 : ℝ) ^ 53 + 1 := by linarith
    exact_mod_cast this
  have hm : |⌊x / (2 : ℝ) ^ e + 1 / 2⌋| ≤ (2 : ℤ) ^ 53 := abs_le.mpr ⟨by omega, by omega⟩
  exact binary64_round_to_grid x rounded e (binary64_grid_endpoint _ e hm he0 he1) hr

/-- Nearest rounding of a value of magnitude at most `2^k` is off by at most
`2^(k-54)`: half a unit in the last place at the top of that binade. -/
theorem binary64_pow2_error (x rounded : ℝ) (k : ℤ) (hk0 : -1021 ≤ k) (hk1 : k ≤ 1023)
    (hx : |x| ≤ (2 : ℝ) ^ k) (hr : Binary64Nearest x rounded) :
    |rounded - x| ≤ (2 : ℝ) ^ (k - 54) := by
  have hq : (0 : ℝ) < 2 ^ (k - 53) := zpow_pos (by norm_num) _
  have hgrid : |x / (2 : ℝ) ^ (k - 53)| ≤ 2 ^ 53 := by
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    calc |x| ≤ (2 : ℝ) ^ k := hx
      _ = 2 ^ 53 * 2 ^ (k - 53) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have h := binary64_full_grid_error x rounded (k - 53) (by omega) (by omega) hgrid hr
  calc |rounded - x| ≤ (2 : ℝ) ^ (k - 53) / 2 := h
    _ = 2 ^ (k - 54) := by
      rw [show k - 53 = (k - 54) + 1 by ring, zpow_add₀ (by norm_num)]; ring

/-- Largest finite binary64 magnitude, interpreted as an exact real. -/
noncomputable def binary64Max : ℝ := (2 ^ 53 - 1) * (2 : ℝ) ^ (971 : ℤ)

-- Lean v4.36 unifies literal powers such as `2^-1022` by reducing them, which
-- needs more than the default recursion depth.
set_option maxRecDepth 20000 in
/-- Standard mixed relative/absolute nearest-rounding bound, including gradual
underflow. The exact result is restricted to the finite representable range. -/
theorem binary64_rounding_error (x rounded : ℝ) (hx : |x| ≤ binary64Max)
    (hr : Binary64Nearest x rounded) :
    |rounded - x| ≤ |x| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2 := by
  by_cases htiny : |x| ≤ (2 : ℝ) ^ (-1022 : ℤ)
  · have h := binary64_subnormal_error x rounded htiny hr
    have hnonneg : 0 ≤ |x| / (2 : ℝ) ^ 53 := div_nonneg (abs_nonneg _) (by positivity)
    linarith
  have hrel : |rounded - x| ≤ |x| / 2 ^ 53 := by
    by_cases htop : (2 : ℝ) ^ (1023 : ℤ) ≤ |x|
    · have hgrid : |x / (2 : ℝ) ^ (971 : ℤ)| ≤ 2 ^ 53 - 1 := by
        rw [abs_div, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
        apply (div_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
        exact hx
      have h := binary64_grid_error x rounded 971 (by norm_num) (by norm_num) hgrid hr
      apply h.trans
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 53)).mpr
      calc
        (2 : ℝ) ^ (971 : ℤ) / 2 * 2 ^ 53 = (2 : ℝ) ^ (1023 : ℤ) := by
          set_option exponentiation.threshold 1100 in norm_num
        _ ≤ |x| := htop
    · obtain ⟨n, hnlo, hnhi⟩ := exists_mem_Ico_zpow
        (lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022)) (le_of_not_ge htiny))
        (by norm_num : (1 : ℝ) < 2)
      have hn0 : -1022 ≤ n := by
        have h : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (n + 1) :=
          (lt_of_not_ge htiny).trans hnhi
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
        omega
      have hn1 : n ≤ 1022 := by
        have h : (2 : ℝ) ^ n < (2 : ℝ) ^ (1023 : ℤ) := hnlo.trans_lt (lt_of_not_ge htop)
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
        omega
      have hscale : (2 : ℝ) ^ (n - 52) = (2 : ℝ) ^ n / 2 ^ 52 := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have hnext : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      have hgrid : |x / (2 : ℝ) ^ (n - 52)| ≤ 2 ^ 53 := by
        rw [abs_div, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
        apply (div_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
        rw [hscale]
        rw [hnext] at hnhi
        linarith
      have h := binary64_full_grid_error x rounded (n - 52) (by omega) (by omega) hgrid hr
      apply h.trans
      rw [hscale]
      linarith
  have hnonneg : 0 ≤ (2 : ℝ) ^ (-1074 : ℤ) / 2 := by positivity
  linarith

/-- Haldane division cannot exceed the finite range when h >= 1. Its rounding
error includes the half-subnormal term, so zero and tiny quotients are covered. -/
theorem binary64_haldane_division_error (t halfTime argument : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ halfTime)
    (hr : Binary64Nearest (-t / halfTime) argument) :
    |argument - (-t / halfTime)| ≤ |(-t / halfTime)| / 2 ^ 53 +
      (2 : ℝ) ^ (-1074 : ℤ) / 2 := by
  apply binary64_rounding_error _ _ _ hr
  rw [abs_div, abs_neg, abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ halfTime)]
  exact (div_le_self ht0 hh).trans ht1

/-- The production operation order, interpreted using a rounding function. -/
noncomputable def binary64Interpolation (rnd : ℝ → ℝ) (initial inspired decay : ℝ) : ℝ :=
  if 1 / 2 < decay then
    rnd (initial + rnd (rnd (inspired - initial) * rnd (1 - decay)))
  else
    rnd (inspired + rnd (rnd (initial - inspired) * decay))

private theorem interpolation_path_contract (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (a b w : ℝ) (ha : |a| ≤ 16) (hab : |b - a| ≤ 16) (hw : |w| ≤ 3 / 4) :
    |rnd (b - a) - (b - a)| ≤ 1 / 2 ^ 48 ∧
    |rnd (rnd (b - a) * w) - rnd (b - a) * w| ≤ 1 / 2 ^ 48 ∧
    |rnd (a + rnd (rnd (b - a) * w)) - (a + rnd (rnd (b - a) * w))| ≤
      1 / 2 ^ 48 := by
  have hs := binary64_small_error (b - a) (rnd (b - a)) (by linarith) (hr _ (by linarith))
  have hsabs : |rnd (b - a)| ≤ 17 := by
    have h := abs_add_le (rnd (b - a) - (b - a)) (b - a)
    simp only [sub_add_cancel] at h
    linarith
  have hpabs : |rnd (b - a) * w| ≤ 13 := by
    rw [abs_mul]
    have h := mul_le_mul hsabs hw (abs_nonneg w) (by norm_num : (0 : ℝ) ≤ 17)
    linarith
  have hm := binary64_small_error (rnd (b - a) * w) (rnd (rnd (b - a) * w))
    (by linarith) (hr _ (by linarith))
  have hmabs : |rnd (rnd (b - a) * w)| ≤ 14 := by
    have h := abs_add_le (rnd (rnd (b - a) * w) - rnd (b - a) * w) (rnd (b - a) * w)
    simp only [sub_add_cancel] at h
    linarith
  have hsum : |a + rnd (rnd (b - a) * w)| ≤ 31 := by
    linarith [abs_add_le a (rnd (rnd (b - a) * w))]
  exact ⟨hs, hm, binary64_small_error _ _ hsum (hr _ hsum)⟩

/-- Discharge all four residual hypotheses for the actual interpolation order.
Only nearest-rounding semantics remain as a primitive-operation contract. -/
theorem binary64_interpolation_residuals (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (initial inspired decay : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (hd0 : 0 ≤ decay) (hd1 : decay ≤ 1) :
    ∃ es ec em ea : ℝ,
      |es| ≤ 1 / 2 ^ 48 ∧ |ec| ≤ 1 / 2 ^ 48 ∧
      |em| ≤ 1 / 2 ^ 48 ∧ |ea| ≤ 1 / 2 ^ 48 ∧
      binary64Interpolation rnd initial inspired decay =
        roundedInterpolation initial inspired decay es ec em ea := by
  have hi : |initial| ≤ 16 := by rwa [abs_of_nonneg hi0]
  have hp : |inspired| ≤ 16 := by rwa [abs_of_nonneg hp0]
  have hspan : |inspired - initial| ≤ 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hd : 1 / 2 < decay
  · have hcinput : |1 - decay| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - decay)]
      linarith
    have hc := binary64_small_error (1 - decay) (rnd (1 - decay))
      (by linarith) (hr _ (by linarith))
    have hcabs : |rnd (1 - decay)| ≤ 3 / 4 := by
      have h := abs_add_le (rnd (1 - decay) - (1 - decay)) (1 - decay)
      simp only [sub_add_cancel] at h
      linarith
    obtain ⟨hs, hm, ha⟩ := interpolation_path_contract rnd hr initial inspired
      (rnd (1 - decay)) hi hspan hcabs
    refine ⟨rnd (inspired - initial) - (inspired - initial), rnd (1 - decay) - (1 - decay),
      rnd (rnd (inspired - initial) * rnd (1 - decay)) - rnd (inspired - initial) * rnd (1 - decay),
      rnd (initial + rnd (rnd (inspired - initial) * rnd (1 - decay))) -
        (initial + rnd (rnd (inspired - initial) * rnd (1 - decay))), hs, hc, hm, ha, ?_⟩
    simp only [binary64Interpolation, roundedInterpolation, ite_eq_left hd]
    ring
  · have hw : |decay| ≤ 3 / 4 := by rw [abs_of_nonneg hd0]; linarith
    have hspan' : |initial - inspired| ≤ 16 := by simpa only [abs_sub_comm] using hspan
    obtain ⟨hs, hm, ha⟩ := interpolation_path_contract rnd hr inspired initial decay hp hspan' hw
    refine ⟨rnd (initial - inspired) - (initial - inspired), 0,
      rnd (rnd (initial - inspired) * decay) - rnd (initial - inspired) * decay,
      rnd (inspired + rnd (rnd (initial - inspired) * decay)) -
        (inspired + rnd (rnd (initial - inspired) * decay)), hs, by norm_num, hm, ha, ?_⟩
    simp only [binary64Interpolation, roundedInterpolation, ite_eq_right hd]
    ring

/-- Haldane interpolation accuracy with no independent residual assumptions. -/
theorem binary64_haldane_rounding_bound (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (initial inspired k t computed delta : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (hd0 : 0 ≤ computed) (hd1 : computed ≤ 1)
    (hdecay : |computed - Real.exp (-k * t)| ≤ delta) :
    |binary64Interpolation rnd initial inspired computed - haldane initial inspired k t| ≤
      16 * delta + 1 / 10 ^ 13 := by
  obtain ⟨es, ec, em, ea, hs, hc, hm, ha, heq⟩ :=
    binary64_interpolation_residuals rnd hr initial inspired computed hi0 hi1 hp0 hp1 hd0 hd1
  rw [heq]
  exact haldane_rounding_budget initial inspired k t computed es ec em ea delta
    hi0 hi1 hp0 hp1 hd0 hd1 hdecay hs hc hm ha

/-- Composition of primitive rounding contracts with the Haldane error ledger.
The remaining numerical approximation hypothesis is the libm error bound. -/
theorem binary64_haldane_forward_error (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (initial inspired t halfTime argument computed libError : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ halfTime)
    (hd0 : 0 ≤ computed) (hd1 : computed ≤ 1)
    (hdiv : Binary64Nearest (-t / halfTime) argument)
    (hlib : |computed - Real.exp (argument * Real.log 2)| ≤ libError) :
    |binary64Interpolation rnd initial inspired computed -
      haldane initial inspired (decayRate halfTime) t| ≤
      16 * (libError + Real.log 2 *
        (|(-t / halfTime)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2)) + 1 / 10 ^ 13 := by
  have hx : argument ≤ 0 := binary64_nearest_nonpositive _ _
    (haldane_argument_nonpos t halfTime ht0 (by linarith)) hdiv
  apply binary64_haldane_rounding_bound rnd hr initial inspired (decayRate halfTime) t
    computed _ hi0 hi1 hp0 hp1 hd0 hd1
  exact haldane_decay_error_sources t halfTime argument computed _ libError ht0
    (by linarith) hx (binary64_haldane_division_error t halfTime argument ht0 ht1 hh hdiv) hlib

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

-- Lean v4.36 unifies literal powers such as `2^-1022` by reducing them, which
-- needs more than the default recursion depth.
set_option maxRecDepth 20000 in
/-- A finite binary64 value above minus the least subnormal is nonnegative. -/
theorem binary64_value_nonneg (x : ℝ) (hx : Binary64Value x)
    (hlo : -((2 : ℝ) ^ (-1074 : ℤ)) < x) : 0 ≤ x := by
  obtain ⟨n, rfl⟩ := binary64_subnormal_multiple x hx
  have hq : 0 < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hn : -1 < n := by
    have : (-1 : ℝ) < n := by
      -- Name the least subnormal so nlinarith does not expand it.
      generalize (2 : ℝ) ^ (-1074 : ℤ) = q at hq hlo
      by_contra h
      push Not at h
      nlinarith
    exact_mod_cast this
  exact mul_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ n by omega)) hq.le

end DecoSpec
