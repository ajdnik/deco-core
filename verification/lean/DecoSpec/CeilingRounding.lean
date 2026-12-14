import DecoSpec.Reference
import DecoSpec.Exp2Haldane

/-! The ceiling bisection under binary64 rounding.

`compartment_ceiling` evaluates the sliding-GF allowance and bisects in f64.
This file models each of those operations as a separately rounded binary64
result, in the style of `Binary64.lean`, and shows:

* the computed allowance is within `2^-31` bar (under half a nanobar) of the
  real one, at every pressure the bisection can evaluate (`fpAllowed_error`);
* the rounded bisection keeps its midpoints inside the bracket and its bracket
  within `tension / 2^n + 2^-45` wide;
* so at the computed ceiling the real allowance falls short of the tension by
  at most `2^-31` bar, and the same holds at every deeper pressure
  (`fpCompartmentCeiling_spec`). Rounding can admit at most that much extra
  supersaturation.

The domain is the model's: pressures up to 16 bar, a surface pressure of at
least half a bar, published coefficients (`0 ≤ a ≤ 2`, `2/5 ≤ b ≤ 1`) and
gradient factors in `[0, 1]`. The coefficients are taken as the values the
blend computed; rounding in the blend itself is not covered here. -/
namespace DecoSpec

/-! ### Facts about nearest rounding -/

/-- A representable lower bound survives rounding. -/
theorem nearest_ge_of_representable (x r v : ℝ) (hv : Binary64Value v) (hvx : v ≤ x)
    (hr : Binary64Nearest x r) : v ≤ r := by
  have h := hr.2 v hv
  rw [abs_of_nonpos (by linarith : v - x ≤ 0)] at h
  have := (abs_le.mp h).1
  linarith

/-- A representable upper bound survives rounding. -/
theorem nearest_le_of_representable (x r v : ℝ) (hv : Binary64Value v) (hxv : x ≤ v)
    (hr : Binary64Nearest x r) : r ≤ v := by
  have h := hr.2 v hv
  rw [abs_of_nonneg (by linarith : 0 ≤ v - x)] at h
  have := (abs_le.mp h).2
  linarith

/-- Nearest rounding, as a function, never reverses order. -/
theorem rnd_monotone (rnd : ℝ → ℝ) (bound x y : ℝ) (hr : RoundsNearestOn rnd bound)
    (hx : |x| ≤ bound) (hy : |y| ≤ bound) (hxy : x ≤ y) : rnd x ≤ rnd y := by
  by_contra hlt
  push Not at hlt
  have h1 := (hr x hx).2 _ (hr y hy).1
  have h2 := (hr y hy).2 _ (hr x hx).1
  -- Each is at least as close to its own input as the other is, which forces
  -- the inputs to coincide, and then so do the outputs.
  have hsq1 : (rnd x - x) ^ 2 ≤ (rnd y - x) ^ 2 := by
    rw [← sq_abs, ← sq_abs (rnd y - x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq2 : (rnd y - y) ^ 2 ≤ (rnd x - y) ^ 2 := by
    rw [← sq_abs, ← sq_abs (rnd x - y)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hyx : y ≤ x := by nlinarith
  have : x = y := le_antisymm hxy hyx
  subst this
  exact lt_irrefl _ hlt

theorem binary64Value_zero : Binary64Value 0 :=
  ⟨0, 0, by norm_num, by norm_num, by norm_num, by simp⟩

theorem binary64Value_one : Binary64Value 1 :=
  ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩

/-- Rounding error for values up to 64 in magnitude. -/
theorem rnd_error_64 (rnd : ℝ → ℝ) (bound x : ℝ) (hr : RoundsNearestOn rnd bound)
    (hb : 64 ≤ bound) (hx : |x| ≤ 64) : |rnd x - x| ≤ 1 / 2 ^ 47 := by
  have hgrid : |x / (2 : ℝ) ^ (-46 : ℤ)| ≤ 2 ^ 53 - 1 := by
    rw [abs_div, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    rw [div_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    calc |x| ≤ 64 := hx
      _ ≤ (2 ^ 53 - 1) * (2 : ℝ) ^ (-46 : ℤ) := by norm_num
  have h := binary64_grid_error x (rnd x) (-46) (by norm_num) (by norm_num) hgrid
    (hr x (hx.trans hb))
  norm_num at h ⊢
  linarith

/-- Sterbenz: subtracting two binary64 values within a factor of two is exact. -/
theorem binary64_sterbenz (x y : ℝ) (hx : Binary64Value x) (hy : Binary64Value y)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx2 : x ≤ 2 * y) : Binary64Value (x - y) := by
  obtain ⟨mx, ex, hmx, hex0, hex1, rfl⟩ := hx
  obtain ⟨my, ey, hmy, hey0, hey1, rfl⟩ := hy
  have hp : ∀ e : ℤ, (0 : ℝ) < 2 ^ e := fun e => zpow_pos (by norm_num) e
  -- Write both on the finer of the two grids.
  rcases le_total ex ey with hle | hle
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, ey = ex + d := ⟨(ey - ex).toNat, by omega⟩
    have hsplit : (my : ℝ) * 2 ^ ey = (my * 2 ^ d : ℤ) * 2 ^ ex := by
      rw [hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
    refine ⟨mx - my * 2 ^ d, ex, ?_, hex0, hex1, by rw [hsplit]; push_cast; ring⟩
    -- The difference is at most the smaller operand, which already fits.
    have hval : ((mx - my * 2 ^ d : ℤ) : ℝ) * 2 ^ ex = (mx : ℝ) * 2 ^ ex - my * 2 ^ ey := by
      rw [hsplit]; push_cast; ring
    have hdiff : (0 : ℝ) ≤ ((mx - my * 2 ^ d : ℤ) : ℝ) * 2 ^ ex ∧
        ((mx - my * 2 ^ d : ℤ) : ℝ) * 2 ^ ex ≤ (mx : ℝ) * 2 ^ ex / 2 := by
      rw [hval]
      constructor <;> linarith
    have hm0 : (0 : ℝ) ≤ ((mx - my * 2 ^ d : ℤ) : ℝ) :=
      nonneg_of_mul_nonneg_left hdiff.1 (hp ex)
    have hm1 : ((mx - my * 2 ^ d : ℤ) : ℝ) ≤ (mx : ℝ) / 2 := by
      have := hdiff.2
      rw [mul_div_right_comm] at this
      exact le_of_mul_le_mul_right this (hp ex)
    have hmxr : |(mx : ℝ)| < 2 ^ 53 := by exact_mod_cast hmx
    have : |((mx - my * 2 ^ d : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [abs_of_nonneg hm0]
      linarith [le_abs_self (mx : ℝ)]
    exact_mod_cast this
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, ex = ey + d := ⟨(ex - ey).toNat, by omega⟩
    have hsplit : (mx : ℝ) * 2 ^ ex = (mx * 2 ^ d : ℤ) * 2 ^ ey := by
      rw [hd, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
    refine ⟨mx * 2 ^ d - my, ey, ?_, hey0, hey1, by rw [hsplit]; push_cast; ring⟩
    have hval : ((mx * 2 ^ d - my : ℤ) : ℝ) * 2 ^ ey = (mx : ℝ) * 2 ^ ex - my * 2 ^ ey := by
      rw [hsplit]; push_cast; ring
    have hdiff : (0 : ℝ) ≤ ((mx * 2 ^ d - my : ℤ) : ℝ) * 2 ^ ey ∧
        ((mx * 2 ^ d - my : ℤ) : ℝ) * 2 ^ ey ≤ (my : ℝ) * 2 ^ ey := by
      rw [hval]
      constructor <;> linarith
    have hm0 : (0 : ℝ) ≤ ((mx * 2 ^ d - my : ℤ) : ℝ) :=
      nonneg_of_mul_nonneg_left hdiff.1 (hp ey)
    have hm1 : ((mx * 2 ^ d - my : ℤ) : ℝ) ≤ (my : ℝ) :=
      le_of_mul_le_mul_right hdiff.2 (hp ey)
    have hmyr : |(my : ℝ)| < 2 ^ 53 := by exact_mod_cast hmy
    have : |((mx * 2 ^ d - my : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [abs_of_nonneg hm0]
      linarith [le_abs_self (my : ℝ)]
    exact_mod_cast this

/-- Values of at least half a bar sit on the `2^-53` grid. -/
theorem binary64_half_grid (x : ℝ) (hx : Binary64Value x) (hx1 : 1 / 2 ≤ x) :
    ∃ n : ℤ, x = n * (2 : ℝ) ^ (-53 : ℤ) := by
  obtain ⟨m, e, hm, he0, -, rfl⟩ := hx
  have hp : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  -- `|m| < 2^53` and `m 2^e ≥ 1/2` force `e ≥ -53`.
  have he : -53 ≤ e := by
    by_contra hlt
    push Not at hlt
    have hmr : (m : ℝ) < 2 ^ 53 := by
      have := (abs_lt.mp (show |(m : ℝ)| < 2 ^ 53 by exact_mod_cast hm)).2
      exact this
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hm0 : (0 : ℝ) ≤ m := by
      by_contra h; push Not at h; nlinarith
    have : (m : ℝ) * 2 ^ e < 2 ^ 53 * 2 ^ (-54 : ℤ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hm0)
        (mul_lt_mul_of_pos_right hmr (zpow_pos (by norm_num) _))
    norm_num at this
    linarith
  refine ⟨m * 2 ^ (e + 53).toNat, ?_⟩
  have hsplit : (2 : ℝ) ^ e = (2 : ℝ) ^ (((e + 53).toNat : ℕ) : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  rw [hsplit, zpow_natCast]
  push_cast
  ring

/-- The rounded difference of two pressures of at least half a bar is zero or
at least `2^-53` in size. -/
theorem rnd_sub_ge (rnd : ℝ → ℝ) (bound x y : ℝ) (hr : RoundsNearestOn rnd bound)
    (hx : Binary64Value x) (hy : Binary64Value y) (hx1 : 1 / 2 ≤ x) (hy1 : 1 / 2 ≤ y)
    (hyx : y < x) (hd : |x - y| ≤ bound) : (2 : ℝ) ^ (-53 : ℤ) ≤ rnd (x - y) := by
  obtain ⟨nx, rfl⟩ := binary64_half_grid x hx hx1
  obtain ⟨ny, rfl⟩ := binary64_half_grid y hy hy1
  have hq : (0 : ℝ) < 2 ^ (-53 : ℤ) := zpow_pos (by norm_num) _
  have hn : ny < nx := by
    have : (ny : ℝ) < nx := lt_of_mul_lt_mul_right hyx hq.le
    exact_mod_cast this
  have hge : (2 : ℝ) ^ (-53 : ℤ) ≤ nx * 2 ^ (-53 : ℤ) - ny * 2 ^ (-53 : ℤ) := by
    have : (1 : ℝ) ≤ nx - ny := by exact_mod_cast (show (1 : ℤ) ≤ nx - ny by omega)
    nlinarith
  exact nearest_ge_of_representable _ _ _
    ⟨1, -53, by norm_num, by norm_num, by norm_num, by simp⟩ hge (hr _ hd)

/-! ### The computed gradient factor -/

/-- Clamping to `[0, 1]` never moves two values further apart. -/
theorem unitClamp_lipschitz (x y : ℝ) : |unitClamp x - unitClamp y| ≤ |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := neg_abs_le (x - y)
  rw [abs_le]
  unfold unitClamp
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

/-- `math::lerp` in binary64: the nearer endpoint plus the rounded step. -/
noncomputable def fpLerp (rnd : ℝ → ℝ) (low high w : ℝ) : ℝ :=
  if 1 / 2 < w then rnd (high + rnd (rnd (low - high) * rnd (1 - w)))
  else rnd (low + rnd (rnd (high - low) * w))

/-- `GradientFactors::at` in binary64: GF High without a positive span, else
the rounded fraction clamped and interpolated. -/
noncomputable def fpGradientFactor (rnd : ℝ → ℝ) (low high p first surface : ℝ) : ℝ :=
  if 0 < rnd (first - surface) then
    fpLerp rnd low high (unitClamp (rnd (rnd (first - p) / rnd (first - surface))))
  else high

theorem fpLerp_error (rnd : ℝ → ℝ) (bound low high w : ℝ) (hr : RoundsNearestOn rnd bound)
    (hb : 64 ≤ bound) (hl0 : 0 ≤ low) (hl1 : low ≤ 1) (hh0 : 0 ≤ high) (hh1 : high ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |fpLerp rnd low high w - (low + (high - low) * w)| ≤ 6 / 2 ^ 47 := by
  have e := fun x hx => rnd_error_64 rnd bound x hr hb hx
  unfold fpLerp
  split_ifs with hw
  · -- `high + (low - high)(1 - w)`, each operation rounded once.
    set d := rnd (low - high)
    set c := rnd (1 - w)
    have hd := e (low - high) (by rw [abs_le]; constructor <;> linarith)
    have hc := e (1 - w) (by rw [abs_le]; constructor <;> linarith)
    have hdb : |d| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub d (low - high)
      have : |low - high| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      linarith [abs_sub_abs_le_abs_sub d (low - high)]
    have hcb : |c| ≤ 1 := by
      have : |1 - w| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      linarith [abs_sub_abs_le_abs_sub c (1 - w)]
    have hpb : |d * c| ≤ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg d, abs_nonneg c]
    have hp := e (d * c) (by linarith)
    have hsb : |high + rnd (d * c)| ≤ 64 := by
      have := abs_add_le high (rnd (d * c))
      have : |rnd (d * c)| ≤ 3 := by linarith [abs_sub_abs_le_abs_sub (rnd (d * c)) (d * c)]
      rw [abs_of_nonneg hh0] at *; linarith
    have hs := e _ hsb
    have hid : rnd (high + rnd (d * c)) - (low + (high - low) * w) =
        (rnd (high + rnd (d * c)) - (high + rnd (d * c))) + (rnd (d * c) - d * c) +
          d * (c - (1 - w)) + (d - (low - high)) * (1 - w) := by ring
    rw [hid]
    have h4 := abs_add_four_le (rnd (high + rnd (d * c)) - (high + rnd (d * c)))
      (rnd (d * c) - d * c) (d * (c - (1 - w))) ((d - (low - high)) * (1 - w))
    have h5 : |d * (c - (1 - w))| ≤ 2 / 2 ^ 47 := by
      rw [abs_mul]; nlinarith [abs_nonneg d, abs_nonneg (c - (1 - w))]
    have h6 : |(d - (low - high)) * (1 - w)| ≤ 1 / 2 ^ 47 * 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - w)]
      exact mul_le_mul hd (by linarith) (by linarith) (by positivity)
    linarith
  · -- `low + (high - low) w`.
    set d := rnd (high - low)
    have hd := e (high - low) (by rw [abs_le]; constructor <;> linarith)
    have hdb : |d| ≤ 2 := by
      have : |high - low| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      linarith [abs_sub_abs_le_abs_sub d (high - low)]
    have hpb : |d * w| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hw0]; nlinarith [abs_nonneg d]
    have hp := e (d * w) (by linarith)
    have hsb : |low + rnd (d * w)| ≤ 64 := by
      have := abs_add_le low (rnd (d * w))
      have : |rnd (d * w)| ≤ 3 := by linarith [abs_sub_abs_le_abs_sub (rnd (d * w)) (d * w)]
      rw [abs_of_nonneg hl0] at *; linarith
    have hs := e _ hsb
    have hid : rnd (low + rnd (d * w)) - (low + (high - low) * w) =
        (rnd (low + rnd (d * w)) - (low + rnd (d * w))) + (rnd (d * w) - d * w) +
          (d - (high - low)) * w := by ring
    rw [hid]
    have h3 := abs_add_le ((rnd (low + rnd (d * w)) - (low + rnd (d * w))) +
      (rnd (d * w) - d * w)) ((d - (high - low)) * w)
    have h3' := abs_add_le (rnd (low + rnd (d * w)) - (low + rnd (d * w))) (rnd (d * w) - d * w)
    have h6 : |(d - (high - low)) * w| ≤ 1 / 2 ^ 47 * 1 := by
      rw [abs_mul, abs_of_nonneg hw0]
      exact mul_le_mul hd hw1 hw0 (by positivity)
    linarith

/-- The computed fraction of the way from the reference to the surface is
within `2^-38` of the real one, after clamping. -/
theorem fpFraction_error (rnd : ℝ → ℝ) (p first surface : ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hp : Binary64Value p) (hp0 : 0 ≤ p) (hp1 : p ≤ 16)
    (hf : Binary64Value first) (hs : Binary64Value surface)
    (hs0 : 1 / 2 ≤ surface) (hsf : surface < first) (hf1 : first ≤ 16) :
    |unitClamp (rnd (rnd (first - p) / rnd (first - surface))) -
      unitClamp ((first - p) / (first - surface))| ≤ 1 / 2 ^ 38 := by
  have hb : (64 : ℝ) ≤ 2 ^ 60 := by norm_num
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr hb hx
  have hsmall : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans hb
  have hspan := rnd_sub_ge rnd (2 ^ 60) first surface hr hf hs (by linarith) hs0 hsf
    (hsmall _ (by rw [abs_le]; constructor <;> linarith))
  have hq : (0 : ℝ) < 2 ^ (-53 : ℤ) := zpow_pos (by norm_num) _
  set S := rnd (first - surface) with hSdef
  have hS : 0 < S := lt_of_lt_of_le hq hspan
  have hnum := e (first - p) (by rw [abs_le]; constructor <;> linarith)
  set N := rnd (first - p) with hNdef
  have hNb : |N| ≤ 17 := by
    have : |first - p| ≤ 16 := by rw [abs_le]; constructor <;> linarith
    linarith [abs_sub_abs_le_abs_sub N (first - p)]
  -- The quotient stays in the rounding domain: `S ≥ 2^-53`.
  have hquot : |N / S| ≤ 2 ^ 60 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have : (2 : ℝ) ^ 60 * 2 ^ (-53 : ℤ) = 2 ^ 7 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    nlinarith
  have hspan0 : 0 < first - surface := by linarith
  by_cases hdeep : first ≤ p
  · -- Deeper than the reference: both fractions clamp to zero.
    have hN : N ≤ 0 := binary64_nearest_nonpositive _ _ (by linarith)
      (hr _ (hsmall _ (by rw [abs_le]; constructor <;> linarith)))
    have hQ : rnd (N / S) ≤ 0 := binary64_nearest_nonpositive _ _
      (div_nonpos_of_nonpos_of_nonneg hN hS.le) (hr _ hquot)
    rw [unitClamp_of_nonpos _ hQ, unitClamp_of_nonpos _
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hspan0.le)]
    norm_num
  by_cases hshallow : p ≤ surface
  · -- At or above the surface: both clamp to one.
    have hNS : S ≤ N := rnd_monotone rnd (2 ^ 60) _ _ hr
      (hsmall _ (by rw [abs_le]; constructor <;> linarith))
      (hsmall _ (by rw [abs_le]; constructor <;> linarith)) (by linarith)
    have hQ : 1 ≤ rnd (N / S) := nearest_ge_of_representable _ _ _ binary64Value_one
      ((one_le_div hS).mpr hNS) (hr _ hquot)
    rw [unitClamp_of_one_le _ hQ, unitClamp_of_one_le _
      ((one_le_div hspan0).mpr (by linarith))]
    norm_num
  push Not at hdeep hshallow
  -- On the sliding stretch the clamp is 1-Lipschitz, so bound the quotients.
  refine (unitClamp_lipschitz _ _).trans ?_
  have hreal0 : 0 ≤ (first - p) / (first - surface) := div_nonneg (by linarith) hspan0.le
  have hreal1 : (first - p) / (first - surface) ≤ 1 := (div_le_one hspan0).mpr (by linarith)
  by_cases hnear : first ≤ 2 * surface
  · -- Reference within a factor of two of the surface: both subtractions are
    -- exact (Sterbenz), so only the division rounds.
    have hSx : S = first - surface := binary64_nearest_exact _ _
      (binary64_sterbenz _ _ hf hs (by linarith) hsf.le hnear) (hr _ (hsmall _
        (by rw [abs_le]; constructor <;> linarith)))
    have hNx : N = first - p := binary64_nearest_exact _ _
      (binary64_sterbenz _ _ hf hp hp0 hdeep.le (by linarith)) (hr _ (hsmall _
        (by rw [abs_le]; constructor <;> linarith)))
    rw [hNx, hSx]
    have := e ((first - p) / (first - surface)) (by rw [abs_le]; constructor <;> linarith)
    linarith
  · -- Reference more than twice the surface: the span is over half a bar, so
    -- the rounding of each subtraction moves the quotient very little.
    push Not at hnear
    have hspan_big : 1 / 2 < first - surface := by linarith
    have hspan_e := e (first - surface) (by rw [abs_le]; constructor <;> linarith)
    have hS2 : 1 / 2 - 1 / 2 ^ 47 ≤ S := by linarith [(abs_le.mp hspan_e).1]
    have hsum : |N / S - (first - p) / (first - surface)| ≤ 1 / 2 ^ 39 := by
      rw [div_sub_div _ _ (ne_of_gt hS) (ne_of_gt hspan0), abs_div,
        abs_of_pos (mul_pos hS hspan0)]
      rw [div_le_iff₀ (mul_pos hS hspan0)]
      have hid : N * (first - surface) - S * (first - p) =
          (N - (first - p)) * (first - surface) - (S - (first - surface)) * (first - p) := by ring
      rw [hid]
      have h1 : |(N - (first - p)) * (first - surface)| ≤ 1 / 2 ^ 47 * 16 := by
        rw [abs_mul, abs_of_pos hspan0]
        exact mul_le_mul hnum (by linarith) hspan0.le (by positivity)
      have h2 : |(S - (first - surface)) * (first - p)| ≤ 1 / 2 ^ 47 * 16 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < first - p)]
        exact mul_le_mul hspan_e (by linarith) (by linarith) (by positivity)
      have h3 := abs_sub _ _ |>.trans (add_le_add h1 h2)
      nlinarith
    have hqb : |N / S| ≤ 64 := by
      have := abs_sub_abs_le_abs_sub (N / S) ((first - p) / (first - surface))
      have : |(first - p) / (first - surface)| ≤ 1 := by
        rw [abs_of_nonneg hreal0]; exact hreal1
      linarith
    have hround := e (N / S) hqb
    have := abs_sub_le (rnd (N / S)) (N / S) ((first - p) / (first - surface))
    linarith

/-- The computed gradient factor is within `2^-37` of the real one. -/
theorem fpGradientFactor_error (rnd : ℝ → ℝ) (low high p first surface : ℝ)
    (hr : RoundsNearestOn rnd (2 ^ 60))
    (hl0 : 0 ≤ low) (hl1 : low ≤ 1) (hh0 : 0 ≤ high) (hh1 : high ≤ 1)
    (hp : Binary64Value p) (hp0 : 0 ≤ p) (hp1 : p ≤ 16)
    (hf : Binary64Value first) (hs : Binary64Value surface)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 16) (hf0 : 0 ≤ first) (hf1 : first ≤ 16) :
    |fpGradientFactor rnd low high p first surface - gradientFactor low high p first surface| ≤
      1 / 2 ^ 37 := by
  have hb : (64 : ℝ) ≤ 2 ^ 60 := by norm_num
  unfold fpGradientFactor gradientFactor
  by_cases hsf : surface < first
  · have hspan := rnd_sub_ge rnd (2 ^ 60) first surface hr hf hs (by linarith) hs0 hsf
      (by rw [abs_le]; constructor <;> linarith)
    have hpos : 0 < rnd (first - surface) := lt_of_lt_of_le (zpow_pos (by norm_num) _) hspan
    rw [ite_eq_left hpos, ite_eq_left hsf]
    have hw := fpFraction_error rnd p first surface hr hp hp0 hp1 hf hs hs0 hsf hf1
    set wc := unitClamp (rnd (rnd (first - p) / rnd (first - surface)))
    set w := unitClamp ((first - p) / (first - surface))
    have hwc := unitClamp_bounds (rnd (rnd (first - p) / rnd (first - surface)))
    have hlerp := fpLerp_error rnd (2 ^ 60) low high wc hr hb hl0 hl1 hh0 hh1 hwc.1 hwc.2
    have hstep : |(high - low) * (wc - w)| ≤ 1 / 2 ^ 38 := by
      rw [abs_mul]
      have : |high - low| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (wc - w), abs_nonneg (high - low)]
    have := abs_add_le (fpLerp rnd low high wc - (low + (high - low) * wc))
      ((high - low) * (wc - w))
    have hid : fpLerp rnd low high wc - (low + (high - low) * w) =
        (fpLerp rnd low high wc - (low + (high - low) * wc)) + (high - low) * (wc - w) := by ring
    rw [hid]
    linarith
  · have hneg : rnd (first - surface) ≤ 0 := binary64_nearest_nonpositive _ _ (by linarith)
      (hr _ (by rw [abs_le]; constructor <;> linarith))
    rw [ite_eq_right (not_lt.mpr hneg), ite_eq_right hsf]
    norm_num

/-! ### The computed allowance -/

/-- `allowed_tension` in binary64: `P + gf (m - P)` with `m = a + P / b`, each
operation rounded. -/
noncomputable def fpAllowed (rnd : ℝ → ℝ) (low high first surface a b p : ℝ) : ℝ :=
  rnd (p + rnd (fpGradientFactor rnd low high p first surface * rnd (rnd (a + rnd (p / b)) - p)))

/-- The computed allowance is within `2^-31` bar of the real one. -/
theorem fpAllowed_error (rnd : ℝ → ℝ) (low high first surface a b p : ℝ)
    (hr : RoundsNearestOn rnd (2 ^ 60))
    (hl0 : 0 ≤ low) (hl1 : low ≤ 1) (hh0 : 0 ≤ high) (hh1 : high ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 2) (hb0 : 2 / 5 ≤ b) (hb1 : b ≤ 1)
    (hp : Binary64Value p) (hp0 : 0 ≤ p) (hp1 : p ≤ 16)
    (hf : Binary64Value first) (hs : Binary64Value surface)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 16) (hf0 : 0 ≤ first) (hf1 : first ≤ 16) :
    |fpAllowed rnd low high first surface a b p - slidingAllowed low high first surface a b p| ≤
      1 / 2 ^ 31 := by
  have hb : (64 : ℝ) ≤ 2 ^ 60 := by norm_num
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr hb hx
  have hbpos : 0 < b := by linarith
  have hg := fpGradientFactor_error rnd low high p first surface hr hl0 hl1 hh0 hh1 hp hp0 hp1
    hf hs hs0 hs1 hf0 hf1
  have hgr := gradientFactor_bounds low high p first surface
  set gc := fpGradientFactor rnd low high p first surface
  set g := gradientFactor low high p first surface
  have hg0 : 0 ≤ g := le_trans (le_min hl0 hh0) hgr.1
  have hg1 : g ≤ 1 := le_trans hgr.2 (max_le hl1 hh1)
  have hgc' : |gc| ≤ 1 + 1 / 2 ^ 37 := by
    have := abs_sub_abs_le_abs_sub gc g
    rw [abs_of_nonneg hg0] at this
    linarith
  have hgc : |gc| ≤ 2 := hgc'.trans (by norm_num)
  -- `p / b` is at most 40.
  have hpb0 : 0 ≤ p / b := div_nonneg hp0 hbpos.le
  have hpb1 : p / b ≤ 40 := by rw [div_le_iff₀ hbpos]; nlinarith
  have hpp : p ≤ p / b := by rw [le_div_iff₀ hbpos]; nlinarith
  have r1 := e (p / b) (by rw [abs_le]; constructor <;> linarith)
  set d := rnd (p / b)
  have r2 := e (a + d) (by
    have := (abs_le.mp r1); rw [abs_le]; constructor <;> linarith)
  set m := rnd (a + d)
  have r3 := e (m - p) (by
    have := (abs_le.mp r1); have := (abs_le.mp r2); rw [abs_le]; constructor <;> linarith)
  set diff := rnd (m - p)
  -- The rounded `m - P` differs from the real `a + P/b - P` by the three residuals.
  set D := a + p / b - p
  have hD0 : 0 ≤ D := by linarith
  have hD1 : D ≤ 42 := by linarith
  have hdiff : |diff - D| ≤ 3 / 2 ^ 47 := by
    have hid : diff - D = (diff - (m - p)) + (m - (a + d)) + (d - p / b) := by ring
    rw [hid]
    have := abs_add_le ((diff - (m - p)) + (m - (a + d))) (d - p / b)
    have := abs_add_le (diff - (m - p)) (m - (a + d))
    linarith
  have hdiffb : |diff| ≤ 43 := by
    have := abs_sub_abs_le_abs_sub diff D
    rw [abs_of_nonneg hD0] at this
    linarith
  have hprodb : |gc * diff| ≤ 44 := by
    rw [abs_mul]
    calc |gc| * |diff| ≤ (1 + 1 / 2 ^ 37) * 43 :=
          mul_le_mul hgc' hdiffb (abs_nonneg _) (by positivity)
      _ ≤ 44 := by norm_num
  have r4 := e (gc * diff) (hprodb.trans (by norm_num))
  set prod := rnd (gc * diff)
  have r5 := e (p + prod) (by
    have := abs_sub_abs_le_abs_sub prod (gc * diff)
    have := abs_add_le p prod
    rw [abs_of_nonneg hp0] at *; linarith)
  show |rnd (p + prod) - allowedTension a b g p| ≤ 1 / 2 ^ 31
  unfold allowedTension
  have hid : rnd (p + prod) - (p + g * (a + p / b - p)) =
      (rnd (p + prod) - (p + prod)) + (prod - gc * diff) + gc * (diff - D) + (gc - g) * D := by
    simp only [D]; ring
  rw [hid]
  have h4 := abs_add_four_le (rnd (p + prod) - (p + prod)) (prod - gc * diff) (gc * (diff - D))
    ((gc - g) * D)
  have h5 : |gc * (diff - D)| ≤ 2 * (3 / 2 ^ 47) := by
    rw [abs_mul]; exact mul_le_mul hgc hdiff (abs_nonneg _) (by norm_num)
  have h6 : |(gc - g) * D| ≤ 1 / 2 ^ 37 * 42 := by
    rw [abs_mul, abs_of_nonneg hD0]; exact mul_le_mul hg hD1 hD0 (by positivity)
  have : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 47 + 2 * (3 / 2 ^ 47) + 1 / 2 ^ 37 * 42 ≤ 1 / 2 ^ 31 := by
    norm_num
  linarith

/-! ### The rounded bisection -/

/-- `(lo + hi) / 2.0` in binary64: the sum rounded, then the halving rounded. -/
noncomputable def fpMidpoint (rnd : ℝ → ℝ) (lo hi : ℝ) : ℝ := rnd (rnd (lo + hi) / 2)

/-- `n` rounded halvings of `[0, tension]` against a computed allowance. -/
noncomputable def fpBisect (rnd : ℝ → ℝ) (allowed : ℝ → ℝ) (tension : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, tension)
  | n + 1 =>
    let s := fpBisect rnd allowed tension n
    if allowed (fpMidpoint rnd s.1 s.2) < tension then (fpMidpoint rnd s.1 s.2, s.2)
    else (s.1, fpMidpoint rnd s.1 s.2)

/-- Doubling a small binary64 value is exact. -/
theorem binary64_double (v : ℝ) (hv : Binary64Value v) (h0 : 0 ≤ v) (h1 : v ≤ 16) :
    Binary64Value (2 * v) := by
  obtain ⟨m, e, hm, he0, he1, rfl⟩ := hv
  rcases eq_or_ne m 0 with hm0 | hm0
  · subst hm0; simpa using binary64Value_zero
  have he : e ≤ 970 := by
    by_contra hlt
    push Not at hlt
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have hp : (2 : ℝ) ^ (5 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hpos : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
    have : |(m : ℝ) * 2 ^ e| ≤ 16 := by rw [abs_of_nonneg h0]; exact h1
    rw [abs_mul, abs_of_pos hpos] at this
    norm_num at hp
    nlinarith
  exact ⟨m, e + 1, hm, by omega, by omega, by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring⟩

/-- A rounded midpoint of a bracket of representable values stays in it, and is
within `2^-46` of the exact midpoint. -/
theorem fpMidpoint_spec (rnd : ℝ → ℝ) (lo hi : ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hlo : Binary64Value lo) (hhi : Binary64Value hi) (h0 : 0 ≤ lo) (hle : lo ≤ hi)
    (h1 : hi ≤ 16) :
    Binary64Value (fpMidpoint rnd lo hi) ∧ lo ≤ fpMidpoint rnd lo hi ∧
      fpMidpoint rnd lo hi ≤ hi ∧ |fpMidpoint rnd lo hi - (lo + hi) / 2| ≤ 1 / 2 ^ 46 := by
  have hb : (64 : ℝ) ≤ 2 ^ 60 := by norm_num
  have hsum : |lo + hi| ≤ 64 := by rw [abs_le]; constructor <;> linarith
  have hs := hr (lo + hi) (hsum.trans hb)
  have hs0 := nearest_ge_of_representable _ _ _ (binary64_double lo hlo h0 (by linarith))
    (by linarith) hs
  have hs1 := nearest_le_of_representable _ _ _ (binary64_double hi hhi (by linarith) h1)
    (by linarith) hs
  have es := rnd_error_64 rnd (2 ^ 60) _ hr hb hsum
  have hhalf : |rnd (lo + hi) / 2| ≤ 64 := by rw [abs_le]; constructor <;> linarith
  have hm := hr _ (hhalf.trans hb)
  have em := rnd_error_64 rnd (2 ^ 60) _ hr hb hhalf
  refine ⟨hm.1, nearest_ge_of_representable _ _ _ hlo (by linarith) hm,
    nearest_le_of_representable _ _ _ hhi (by linarith) hm, ?_⟩
  unfold fpMidpoint
  have hid : rnd (rnd (lo + hi) / 2) - (lo + hi) / 2 =
      (rnd (rnd (lo + hi) / 2) - rnd (lo + hi) / 2) + (rnd (lo + hi) - (lo + hi)) / 2 := by ring
  rw [hid]
  have := abs_add_le (rnd (rnd (lo + hi) / 2) - rnd (lo + hi) / 2) ((rnd (lo + hi) - (lo + hi)) / 2)
  rw [abs_div, abs_two] at this
  have : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 47 / 2 ≤ 1 / 2 ^ 46 := by norm_num
  linarith

/-- What the rounded bisection keeps true at every step, for a computed
allowance within `ε` of a real one on the bracket. -/
theorem fpBisect_invariant (rnd : ℝ → ℝ) (fc f : ℝ → ℝ) (tension ε : ℝ)
    (hr : RoundsNearestOn rnd (2 ^ 60)) (ht : Binary64Value tension) (ht0 : 0 ≤ tension)
    (ht1 : tension ≤ 16)
    (herr : ∀ p, Binary64Value p → 0 ≤ p → p ≤ tension → |fc p - f p| ≤ ε)
    (hf0 : tension - ε ≤ f tension) (n : ℕ) :
    let s := fpBisect rnd fc tension n
    Binary64Value s.1 ∧ Binary64Value s.2 ∧ 0 ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ tension ∧
      s.2 - s.1 ≤ tension / 2 ^ n + 2 / 2 ^ 46 ∧
      (s.1 = 0 ∨ fc s.1 < tension) ∧ tension - ε ≤ f s.2 := by
  induction n with
  | zero =>
    simp only [fpBisect]
    refine ⟨binary64Value_zero, ht, le_rfl, ht0, le_rfl, by norm_num, by simp, hf0⟩
  | succ n ih =>
    obtain ⟨hlo, hhi, h0, hle, h1, hw, hlo_unsafe, hhi_safe⟩ := ih
    set s := fpBisect rnd fc tension n
    obtain ⟨hmv, hm0, hm1, hmerr⟩ := fpMidpoint_spec rnd s.1 s.2 hr hlo hhi h0 hle (h1.trans ht1)
    have hpow : tension / 2 ^ (n + 1) = tension / 2 ^ n / 2 := by rw [pow_succ, div_div]
    have hm := abs_le.mp hmerr
    simp only [fpBisect]
    split_ifs with hc
    · exact ⟨hmv, hhi, by linarith, hm1, h1, by rw [hpow]; linarith, Or.inr hc, hhi_safe⟩
    · refine ⟨hlo, hmv, h0, hm0, hm1.trans h1, by rw [hpow]; linarith, hlo_unsafe, ?_⟩
      have := abs_le.mp (herr _ hmv (h0.trans hm0) (hm1.trans h1))
      linarith [not_lt.mp hc]

/-- What the rounded bisection finds. The real allowance at the computed
ceiling falls short of the tension by at most `ε`, and so does every deeper
pressure. If the real safe pressures at `tension + ε` are upward closed too,
none of them from zero up is more than the final bracket width shallower. -/
theorem fpBisect_spec (rnd : ℝ → ℝ) (fc f : ℝ → ℝ) (tension ε : ℝ) (n : ℕ)
    (hr : RoundsNearestOn rnd (2 ^ 60)) (ht : Binary64Value tension) (ht0 : 0 ≤ tension)
    (ht1 : tension ≤ 16)
    (herr : ∀ p, Binary64Value p → 0 ≤ p → p ≤ tension → |fc p - f p| ≤ ε)
    (hf0 : tension - ε ≤ f tension)
    (hup : ∀ p q, p ≤ q → tension - ε ≤ f p → tension - ε ≤ f q) :
    let c := (fpBisect rnd fc tension n).2
    tension - ε ≤ f c ∧ (∀ p, c ≤ p → tension - ε ≤ f p) ∧
      ((∀ p q, p ≤ q → tension + ε ≤ f p → tension + ε ≤ f q) →
        ∀ p, 0 ≤ p → tension + ε ≤ f p → c - (tension / 2 ^ n + 2 / 2 ^ 46) ≤ p) := by
  obtain ⟨hlo, -, h0, hle, h1, hw, hlo_unsafe, hhi_safe⟩ :=
    fpBisect_invariant rnd fc f tension ε hr ht ht0 ht1 herr hf0 n
  refine ⟨hhi_safe, fun p hp => hup _ p hp hhi_safe, fun hup' p hp0 hp => ?_⟩
  set s := fpBisect rnd fc tension n
  suffices s.1 ≤ p by linarith
  rcases hlo_unsafe with hz | hunsafe
  · rw [hz]; exact hp0
  · by_contra hlt
    push Not at hlt
    have hreal := abs_le.mp (herr _ hlo h0 (hle.trans h1))
    have := hup' p s.1 hlt.le hp
    linarith

/-- The compartment ceiling as `compartment_ceiling` computes it in binary64. -/
noncomputable def fpCompartmentCeiling (rnd : ℝ → ℝ) (low high first surface a b tension : ℝ) : ℝ :=
  (fpBisect rnd (fpAllowed rnd low high first surface a b) tension 30).2

/-- Rounding admits at most `2^-31` bar of extra supersaturation. At the
computed ceiling, and at every deeper pressure, the compartment's real
allowance falls short of its tension by at most `2^-31` bar. If the reference
covers the compartment with that much to spare, every pressure the real model
allows with that margin is at most `tension / 2^30 + 2^-45` above the computed
ceiling. -/
theorem fpCompartmentCeiling_spec (rnd : ℝ → ℝ) (low high first surface a b tension : ℝ)
    (hr : RoundsNearestOn rnd (2 ^ 60))
    (hl0 : 0 ≤ low) (hlh : low ≤ high) (hh1 : high ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 2) (hb0 : 2 / 5 ≤ b) (hb1 : b ≤ 1)
    (hf : Binary64Value first) (hs : Binary64Value surface)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 16) (hf0 : 0 ≤ first) (hf1 : first ≤ 16)
    (ht : Binary64Value tension) (ht0 : 0 ≤ tension) (ht1 : tension ≤ 16)
    (href : surface < first → tension ≤ allowedTension a b low first) :
    let c := fpCompartmentCeiling rnd low high first surface a b tension
    tension - 1 / 2 ^ 31 ≤ slidingAllowed low high first surface a b c ∧
      (∀ p, c ≤ p → tension - 1 / 2 ^ 31 ≤ slidingAllowed low high first surface a b p) ∧
      ((surface < first → tension + 1 / 2 ^ 31 ≤ allowedTension a b low first) →
        ∀ p, 0 ≤ p → tension + 1 / 2 ^ 31 ≤ slidingAllowed low high first surface a b p →
          c - (tension / 2 ^ 30 + 2 / 2 ^ 46) ≤ p) := by
  have hbpos : 0 < b := by linarith
  have herr : ∀ p, Binary64Value p → 0 ≤ p → p ≤ tension →
      |fpAllowed rnd low high first surface a b p - slidingAllowed low high first surface a b p| ≤
        1 / 2 ^ 31 := fun p hp hp0 hpt =>
    fpAllowed_error rnd low high first surface a b p hr hl0 (hlh.trans hh1) (hl0.trans hlh) hh1
      ha0 ha1 hb0 hb1 hp hp0 (hpt.trans ht1) hf hs hs0 hs1 hf0 hf1
  have hf0' : tension - 1 / 2 ^ 31 ≤ slidingAllowed low high first surface a b tension := by
    have := slidingAllowed_at_tension low high first surface a b tension hl0 hlh ha0 hbpos hb1 ht0
    have : (0 : ℝ) ≤ 1 / 2 ^ 31 := by positivity
    linarith
  have hspec := fpBisect_spec rnd (fpAllowed rnd low high first surface a b)
    (slidingAllowed low high first surface a b) tension (1 / 2 ^ 31) 30 hr ht ht0 ht1 herr hf0'
    (fun p q hpq hp => slidingAllowed_upward_closed low high first surface a b _ p q hl0 hlh hh1
      hbpos hb1 (fun h => by
        have := href h
        have : (0 : ℝ) ≤ 1 / 2 ^ 31 := by positivity
        linarith)
      hpq hp)
  exact ⟨hspec.1, hspec.2.1, fun hmargin => hspec.2.2 (fun p q hpq hp =>
    slidingAllowed_upward_closed low high first surface a b _ p q hl0 hlh hh1 hbpos hb1 hmargin
      hpq hp)⟩

end DecoSpec
