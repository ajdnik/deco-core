import DecoSpec.DiveRounding

/-! The Schreiner kernel under binary64 rounding.

`schreiner_tension` in `src/tissue.rs` updates a compartment across a depth
change, with the inspired pressure moving linearly from `A` at rate `R`:

```text
k = LN_2 / h
e = exp2(-t / h)
A + R (t - 1/k) - (A - P - R/k) e
```

Each operation is rounded. The expression subtracts terms of size `|R|/k`,
which is large for a steep ramp: a short transit over a given pressure change
has a large rate. The error bound below says so explicitly, through
`W ≥ |R| h`: for the ramps a planner or dive computer produces it is around
`10^-10` bar, and it grows without bound only as a transit's duration
approaches zero for a fixed pressure change.

Rust's `LN_2` is the same binary64 value as libm's first exp2 coefficient,
`exp2P1`, so its distance from `ln 2` is `exp2_coefficient_1_error`.

The decay is computed as `exp2(-t/h)`, so the exp2 certificate covers it
(`binary64_decay_error`). A real transit never amplifies a difference in its
starting tension or starting inspired pressure, and a rate error costs at most
the duration times it (`schreiner_close`); the rounded rate is off by at most
`2^-40 / t` (`fpRate_error`). Together with the constant-depth results this
bounds the reported ceiling after a dive of constant-depth segments and
transits (`fpDive_ceiling_steps`). -/
namespace DecoSpec

-- 2^-1074 is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- Relative rounding error, with an absolute floor far below anything here. -/
theorem rnd_rel_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (x : ℝ)
    (hx : |x| ≤ 2 ^ 60) : |rnd x - x| ≤ |x| / 2 ^ 53 + 1 / 2 ^ 60 := by
  have hmax : |x| ≤ binary64Max := by
    refine hx.trans ?_
    unfold binary64Max
    have h1 : (2 : ℝ) ^ (60 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (60 : ℤ) = 2 ^ 60 := by norm_num
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
  have h := binary64_rounding_error x (rnd x) hmax (hr x hx)
  have hq : (2 : ℝ) ^ (-1074 : ℤ) / 2 ≤ 1 / 2 ^ 60 := by
    have : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 := by norm_num
    have : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := (zpow_pos (by norm_num) _).le
    linarith
  linarith

/-- `schreiner_tension` in binary64: `ln2` is Rust's `LN_2` and `decay` is what
libm's exp2 returns for the rounded `-t / h`. -/
noncomputable def fpSchreiner (rnd : ℝ → ℝ) (ln2 initial start rate t h decay : ℝ) : ℝ :=
  rnd (rnd (start + rnd (rate * rnd (t - rnd (1 / rnd (ln2 / h))))) -
    rnd (rnd (rnd (start - initial) - rnd (rate / rnd (ln2 / h))) * decay))

-- A long chain of rounding steps; it needs more than the default elaboration budget.
set_option maxHeartbeats 1000000 in
/-- The rounded Schreiner kernel returns a binary64 value within
`(16 + 2W) δe + (W + 16) / 2^45` bar of the real Schreiner solution, for
`W ≥ |R| h` and a decay within `δe` of the real one. `W` carries the ramp's
steepness: the kernel cancels terms of size `|R|/k ≈ 1.44 |R| h`. -/
theorem fpSchreiner_error_and_value (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (ln2 initial start rate t h decay W δe : ℝ)
    (hln : |ln2 - Real.log 2| ≤ 1 / 2 ^ 54)
    (hA0 : -1 ≤ start) (hA1 : start ≤ 16) (hAP : |start - initial| ≤ 16)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (ht : 0 ≤ t) (ht1 : t ≤ 2 ^ 40) (hRt : |rate| * t ≤ 16)
    (hW : |rate| * h ≤ W) (hW1 : W ≤ 2 ^ 20)
    (he : |decay - Real.exp (-(decayRate h) * t)| ≤ δe) (hδ : δe ≤ 1 / 2 ^ 40) :
    Binary64Value (fpSchreiner rnd ln2 initial start rate t h decay) ∧
    |fpSchreiner rnd ln2 initial start rate t h decay -
      schreiner initial start rate (decayRate h) t| ≤
      (16 + 2 * W) * δe + (W + 16) / 2 ^ 45 := by
  have er := fun x hx => rnd_rel_error rnd hr x hx
  have hL0 := log_two_certified_bounds.1
  have hL1 := log_two_certified_bounds.2
  set L := Real.log 2
  have hLp : 0 < L := by linarith
  have hδ0 : 0 ≤ δe := (abs_nonneg _).trans he
  have hW0 : 0 ≤ W := le_trans (by positivity) hW
  have hR : |rate| ≤ W := le_trans (le_mul_of_one_le_right (abs_nonneg rate) hh0) hW
  have hRa := abs_nonneg rate
  set k := decayRate h with hk
  have hkL : k = L / h := rfl
  have hkpos : 0 < k := div_pos hLp (by linarith)
  set K := 1 / k
  have hK : K = h / L := by simp only [K, hkL]; field_simp
  have hK1 : 1 ≤ K := by rw [hK, le_div_iff₀ hLp]; linarith
  have hK2 : K ≤ 924 := by rw [hK, div_le_iff₀ hLp]; linarith
  have hKk : K * k = 1 := by simp only [K]; field_simp
  -- `|R| K ≤ 1.45 W`: the size of the cancelling terms.
  have hRK : |rate| * K ≤ 29 / 20 * W := by
    rw [hK, mul_div_assoc', div_le_iff₀ hLp]
    have : W ≤ 29 / 20 * W * L := by
      have : (1 : ℝ) ≤ 29 / 20 * L := by linarith
      calc W = W * 1 := (mul_one W).symm
        _ ≤ W * (29 / 20 * L) := mul_le_mul_of_nonneg_left this hW0
        _ = 29 / 20 * W * L := by ring
    linarith
  have hRK0 : 0 ≤ |rate| * K := by positivity
  -- The rounded `k`, relative error `2^-49`.
  set x1 := ln2 / h
  have hx1 : |x1 - k| ≤ 1 / 2 ^ 54 * (1 / h) := by
    rw [hkL, ← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < h), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hln (by positivity)
  have hx1b : |x1| ≤ 1 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < h), div_le_one (by linarith)]
    have := abs_le.mp hln; rw [abs_le]; constructor <;> linarith
  set kc := rnd x1
  have r1 := er x1 (hx1b.trans (by norm_num))
  have hkck : |kc - k| ≤ k / 2 ^ 49 := by
    have hkh : k = L * (1 / h) := by rw [hkL]; ring
    have h1h : 0 < 1 / h := by positivity
    have hkmin : 1 / 2 ^ 10 ≤ k := by rw [hkL, le_div_iff₀ (by linarith)]; nlinarith
    have hsmall : 1 / 2 ^ 54 * (1 / h) ≤ k / 2 ^ 53 := by
      rw [hkh, show L * (1 / h) / 2 ^ 53 = L / 2 ^ 53 * (1 / h) by ring]
      exact mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith)
        h1h.le
    have hxk : |x1| ≤ k + k / 2 ^ 53 := by
      have := abs_sub_abs_le_abs_sub x1 k; rw [abs_of_pos hkpos] at this; linarith
    have := abs_sub_le kc x1 k
    have : |x1| / 2 ^ 53 ≤ (k + k / 2 ^ 53) / 2 ^ 53 :=
      div_le_div_of_nonneg_right hxk (by norm_num)
    have : (1 : ℝ) / 2 ^ 60 ≤ k / 2 ^ 50 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have : (k + k / 2 ^ 53) / 2 ^ 53 + k / 2 ^ 50 + k / 2 ^ 53 ≤ k / 2 ^ 49 := by
      rw [show (k + k / 2 ^ 53) / 2 ^ 53 + k / 2 ^ 50 + k / 2 ^ 53 =
        k * (1 / 2 ^ 53 + 1 / 2 ^ 106 + 1 / 2 ^ 50 + 1 / 2 ^ 53) by ring,
        show k / 2 ^ 49 = k * (1 / 2 ^ 49) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hkpos.le
    linarith
  have hkc0 : k / 2 ≤ kc := by
    have := (abs_le.mp hkck).1
    have : k / 2 ^ 49 ≤ k / 2 := div_le_div_of_nonneg_left hkpos.le (by norm_num) (by norm_num)
    linarith
  have hkcp : 0 < kc := by linarith
  -- `1 / kc` is within `K / 2^48` of `K`.
  have hinvd : |1 / kc - K| ≤ K / 2 ^ 48 := by
    rw [show 1 / kc - K = (k - kc) / (kc * k) by simp only [K]; field_simp,
      abs_div, abs_of_pos (mul_pos hkcp hkpos), abs_sub_comm, div_le_iff₀ (mul_pos hkcp hkpos)]
    calc |kc - k| ≤ k / 2 ^ 49 := hkck
      _ ≤ K / 2 ^ 48 * (kc * k) := by
        rw [show K / 2 ^ 48 * (kc * k) = kc * (K * k) / 2 ^ 48 by ring, hKk, mul_one]
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  have hinvb : |1 / kc| ≤ 2 * K := by
    have := abs_sub_abs_le_abs_sub (1 / kc) K
    rw [abs_of_pos (by linarith : (0 : ℝ) < K)] at this
    have : K / 2 ^ 48 ≤ K := div_le_self (by linarith) (by norm_num)
    linarith
  have r2 := er (1 / kc) (hinvb.trans (by linarith [show (2 : ℝ) * 924 ≤ 2 ^ 60 by norm_num]))
  set inv := rnd (1 / kc)
  have hinv : |inv - K| ≤ K / 2 ^ 47 := by
    have := abs_sub_le inv (1 / kc) K
    have : |1 / kc| / 2 ^ 53 ≤ 2 * K / 2 ^ 53 := div_le_div_of_nonneg_right hinvb (by norm_num)
    have : (1 : ℝ) / 2 ^ 60 ≤ K / 2 ^ 60 := div_le_div_of_nonneg_right hK1 (by norm_num)
    have : K / 2 ^ 48 + 2 * K / 2 ^ 53 + K / 2 ^ 60 ≤ K / 2 ^ 47 := by
      rw [show K / 2 ^ 48 + 2 * K / 2 ^ 53 + K / 2 ^ 60 = K * (1 / 2 ^ 48 + 2 / 2 ^ 53 + 1 / 2 ^ 60)
        by ring, show K / 2 ^ 47 = K * (1 / 2 ^ 47) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by linarith)
    linarith
  have hinvb' : |inv| ≤ 2 * K := by
    have := abs_sub_abs_le_abs_sub inv K
    rw [abs_of_pos (by linarith : (0 : ℝ) < K)] at this
    have : K / 2 ^ 47 ≤ K := div_le_self (by linarith) (by norm_num)
    linarith
  -- `t - inv`.
  have hd1b : |t - inv| ≤ t + 2 * K := by
    have := abs_le.mp hinvb'; rw [abs_le]; constructor <;> linarith
  have r3 := er (t - inv) (hd1b.trans (by
    have : (2 : ℝ) ^ 40 + 2 * 924 ≤ 2 ^ 60 := by norm_num
    linarith))
  set d1 := rnd (t - inv)
  have hd1 : |d1 - (t - K)| ≤ K / 2 ^ 47 + (t + 2 * K) / 2 ^ 53 + 1 / 2 ^ 60 := by
    have := abs_sub_le d1 (t - inv) (t - K)
    rw [show t - inv - (t - K) = -(inv - K) by ring, abs_neg] at this
    have : |t - inv| / 2 ^ 53 ≤ (t + 2 * K) / 2 ^ 53 := div_le_div_of_nonneg_right hd1b (by norm_num)
    linarith
  -- `R · d1`.
  have hRd1 : |rate * d1 - rate * (t - K)| ≤
      |rate| * K / 2 ^ 47 + (|rate| * t + 2 * (|rate| * K)) / 2 ^ 53 + |rate| / 2 ^ 60 := by
    rw [← mul_sub, abs_mul]
    calc |rate| * |d1 - (t - K)| ≤ |rate| * (K / 2 ^ 47 + (t + 2 * K) / 2 ^ 53 + 1 / 2 ^ 60) :=
          mul_le_mul_of_nonneg_left hd1 hRa
      _ = _ := by ring
  have hRtK : |rate * (t - K)| ≤ |rate| * t + |rate| * K := by
    rw [abs_mul]
    have : |t - K| ≤ t + K := by rw [abs_le]; constructor <;> linarith
    calc |rate| * |t - K| ≤ |rate| * (t + K) := mul_le_mul_of_nonneg_left this hRa
      _ = _ := by ring
  have hm0 : |rate * d1| ≤ 32 + 4 * W := by
    have := abs_sub_abs_le_abs_sub (rate * d1) (rate * (t - K))
    have : |rate| * K / 2 ^ 47 ≤ 29 / 20 * W / 2 ^ 47 := div_le_div_of_nonneg_right hRK (by norm_num)
    have : (|rate| * t + 2 * (|rate| * K)) / 2 ^ 53 ≤ (16 + 29 / 10 * W) / 2 ^ 53 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have : |rate| / 2 ^ 60 ≤ W / 2 ^ 60 := div_le_div_of_nonneg_right hR (by norm_num)
    linarith
  have r4 := er (rate * d1) (hm0.trans (by
    have : (32 : ℝ) + 4 * 2 ^ 20 ≤ 2 ^ 60 := by norm_num
    linarith))
  set m1 := rnd (rate * d1)
  have hm1 : |m1 - rate * (t - K)| ≤ |rate| * K / 2 ^ 47 +
      (|rate| * t + 2 * (|rate| * K)) / 2 ^ 53 + |rate| / 2 ^ 60 + (32 + 4 * W) / 2 ^ 53 + 1 / 2 ^ 60 := by
    have := abs_sub_le m1 (rate * d1) (rate * (t - K))
    have : |rate * d1| / 2 ^ 53 ≤ (32 + 4 * W) / 2 ^ 53 := div_le_div_of_nonneg_right hm0 (by norm_num)
    linarith
  have hm1b : |m1| ≤ 17 + 2 * W := by
    have := abs_sub_abs_le_abs_sub m1 (rate * (t - K))
    have : |rate| * K / 2 ^ 47 + (|rate| * t + 2 * (|rate| * K)) / 2 ^ 53 + |rate| / 2 ^ 60 +
        (32 + 4 * W) / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 + W / 2 := by
      have : |rate| * K / 2 ^ 47 ≤ 29 / 20 * W / 2 ^ 47 := div_le_div_of_nonneg_right hRK (by norm_num)
      have : (|rate| * t + 2 * (|rate| * K)) / 2 ^ 53 ≤ (16 + 2 * (29 / 20 * W)) / 2 ^ 53 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      have : |rate| / 2 ^ 60 ≤ W / 2 ^ 60 := div_le_div_of_nonneg_right hR (by norm_num)
      have : 29 / 20 * W / 2 ^ 47 + (16 + 2 * (29 / 20 * W)) / 2 ^ 53 + W / 2 ^ 60 +
          (32 + 4 * W) / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 + W / 2 := by
        rw [show 29 / 20 * W / 2 ^ 47 + (16 + 2 * (29 / 20 * W)) / 2 ^ 53 + W / 2 ^ 60 +
          (32 + 4 * W) / 2 ^ 53 + 1 / 2 ^ 60 = W * (29 / 20 / 2 ^ 47 + 29 / 10 / 2 ^ 53 +
            1 / 2 ^ 60 + 4 / 2 ^ 53) + (48 / 2 ^ 53 + 1 / 2 ^ 60) by ring]
        have : W * (29 / 20 / 2 ^ 47 + 29 / 10 / 2 ^ 53 + 1 / 2 ^ 60 + 4 / 2 ^ 53) ≤ W * (1 / 2) :=
          mul_le_mul_of_nonneg_left (by norm_num) hW0
        have : (48 : ℝ) / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 := by norm_num
        linarith
      linarith
    linarith
  -- `A + m1`.
  have hs1b : |start + m1| ≤ 33 + 2 * W := by
    have := abs_add_le start m1
    have : |start| ≤ 16 := by rw [abs_le]; constructor <;> linarith
    linarith
  have r5 := er (start + m1) (hs1b.trans (by
    have : (33 : ℝ) + 2 * 2 ^ 20 ≤ 2 ^ 60 := by norm_num
    linarith))
  set s1 := rnd (start + m1)
  -- `A - P`, `R / kc`, and their difference.
  have ha1b : |start - initial| ≤ 16 := hAP
  have r6 := er (start - initial) (ha1b.trans (by norm_num))
  set a1 := rnd (start - initial)
  have hrkc : |rate / kc - rate * K| ≤ |rate| * K / 2 ^ 48 := by
    rw [show rate / kc - rate * K = rate * (1 / kc - K) by ring, abs_mul]
    calc |rate| * |1 / kc - K| ≤ |rate| * (K / 2 ^ 48) := mul_le_mul_of_nonneg_left hinvd hRa
      _ = _ := by ring
  have hrkb : |rate / kc| ≤ 3 * W := by
    have := abs_sub_abs_le_abs_sub (rate / kc) (rate * K)
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < K)] at this
    have : |rate| * K / 2 ^ 48 ≤ |rate| * K := div_le_self hRK0 (by norm_num)
    linarith
  have r7 := er (rate / kc) (hrkb.trans (by
    have : (3 : ℝ) * 2 ^ 20 ≤ 2 ^ 60 := by norm_num
    linarith))
  set rk := rnd (rate / kc)
  have hrk : |rk - rate * K| ≤ |rate| * K / 2 ^ 48 + 3 * W / 2 ^ 53 + 1 / 2 ^ 60 := by
    have := abs_sub_le rk (rate / kc) (rate * K)
    have : |rate / kc| / 2 ^ 53 ≤ 3 * W / 2 ^ 53 := div_le_div_of_nonneg_right hrkb (by norm_num)
    linarith
  set B := start - initial - rate * K
  have hB : |B| ≤ 16 + 29 / 20 * W := by
    have := abs_sub start initial
    have : |B| ≤ |start - initial| + |rate * K| := abs_sub _ _
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < K)] at this
    linarith
  have hb0 : |a1 - rk| ≤ 18 + 4 * W := by
    have := abs_sub a1 rk
    have : |a1| ≤ 17 := by
      have := abs_sub_abs_le_abs_sub a1 (start - initial)
      have : (16 : ℝ) / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 := by norm_num
      have : |start - initial| / 2 ^ 53 ≤ 16 / 2 ^ 53 := div_le_div_of_nonneg_right ha1b (by norm_num)
      linarith
    have : |rk| ≤ 1 + 3 * W := by
      have := abs_sub_abs_le_abs_sub rk (rate * K)
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < K)] at this
      have : |rate| * K / 2 ^ 48 + 3 * W / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 + W := by
        have : |rate| * K / 2 ^ 48 ≤ |rate| * K := div_le_self hRK0 (by norm_num)
        have : 3 * W / 2 ^ 53 ≤ W := by rw [div_le_iff₀ (by norm_num)]; nlinarith
        have : (1 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
        linarith
      linarith
    linarith
  have r8 := er (a1 - rk) (hb0.trans (by
    have : (18 : ℝ) + 4 * 2 ^ 20 ≤ 2 ^ 60 := by norm_num
    linarith))
  set b1 := rnd (a1 - rk)
  have hb1 : |b1 - B| ≤ |rate| * K / 2 ^ 48 + (34 + 7 * W) / 2 ^ 53 + 3 / 2 ^ 60 := by
    have hid : b1 - B = (b1 - (a1 - rk)) + (a1 - (start - initial)) - (rk - rate * K) := by
      simp only [B]; ring
    rw [hid]
    have := abs_sub ((b1 - (a1 - rk)) + (a1 - (start - initial))) (rk - rate * K)
    have := abs_add_le (b1 - (a1 - rk)) (a1 - (start - initial))
    have : |a1 - rk| / 2 ^ 53 ≤ (18 + 4 * W) / 2 ^ 53 := div_le_div_of_nonneg_right hb0 (by norm_num)
    have : |start - initial| / 2 ^ 53 ≤ 16 / 2 ^ 53 := div_le_div_of_nonneg_right ha1b (by norm_num)
    have : (18 + 4 * W) / 2 ^ 53 + 16 / 2 ^ 53 + 3 * W / 2 ^ 53 = (34 + 7 * W) / 2 ^ 53 := by ring
    linarith
  -- The real decay, the computed decay, and the product.
  set E := Real.exp (-k * t)
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he' : |decay - E| ≤ δe := he
  have hdec : |decay| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub decay E
    rw [abs_of_pos hE0] at this
    have : δe ≤ 1 := hδ.trans (by norm_num)
    linarith
  have hb1b : |b1| ≤ 17 + 2 * W := by
    have := abs_sub_abs_le_abs_sub b1 B
    have : |rate| * K / 2 ^ 48 + (34 + 7 * W) / 2 ^ 53 + 3 / 2 ^ 60 ≤ 1 + W / 2 := by
      have : |rate| * K / 2 ^ 48 ≤ 29 / 20 * W / 2 ^ 48 := div_le_div_of_nonneg_right hRK (by norm_num)
      have : 29 / 20 * W / 2 ^ 48 + (34 + 7 * W) / 2 ^ 53 + 3 / 2 ^ 60 ≤ 1 + W / 2 := by
        rw [show 29 / 20 * W / 2 ^ 48 + (34 + 7 * W) / 2 ^ 53 + 3 / 2 ^ 60 =
          W * (29 / 20 / 2 ^ 48 + 7 / 2 ^ 53) + (34 / 2 ^ 53 + 3 / 2 ^ 60) by ring]
        have : W * (29 / 20 / 2 ^ 48 + 7 / 2 ^ 53) ≤ W * (1 / 2) :=
          mul_le_mul_of_nonneg_left (by norm_num) hW0
        have : (34 : ℝ) / 2 ^ 53 + 3 / 2 ^ 60 ≤ 1 := by norm_num
        linarith
      linarith
    linarith
  have hpb : |b1 * decay| ≤ 34 + 4 * W := by
    rw [abs_mul]
    calc |b1| * |decay| ≤ (17 + 2 * W) * 2 := mul_le_mul hb1b hdec (abs_nonneg _) (by linarith)
      _ = 34 + 4 * W := by ring
  have r9 := er (b1 * decay) (hpb.trans (by
    have : (34 : ℝ) + 4 * 2 ^ 20 ≤ 2 ^ 60 := by norm_num
    linarith))
  set pr := rnd (b1 * decay)
  have hpr : |pr - B * E| ≤ (34 + 4 * W) / 2 ^ 53 + 1 / 2 ^ 60 + 2 * |b1 - B| + |B| * δe := by
    have hid : pr - B * E = (pr - b1 * decay) + (b1 - B) * decay + B * (decay - E) := by ring
    rw [hid]
    have := abs_add_le ((pr - b1 * decay) + (b1 - B) * decay) (B * (decay - E))
    have := abs_add_le (pr - b1 * decay) ((b1 - B) * decay)
    have : |(b1 - B) * decay| ≤ |b1 - B| * 2 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdec (abs_nonneg _)
    have : |B * (decay - E)| ≤ |B| * δe := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left he' (abs_nonneg _)
    have : |b1 * decay| / 2 ^ 53 ≤ (34 + 4 * W) / 2 ^ 53 := div_le_div_of_nonneg_right hpb (by norm_num)
    linarith
  -- The final subtraction.
  have hpb' : |pr| ≤ 35 + 4 * W := by
    have := abs_sub_abs_le_abs_sub pr (b1 * decay)
    have : (34 + 4 * W) / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 := by
      have : (34 + 4 * W) / 2 ^ 53 ≤ (34 + 4 * 2 ^ 20) / 2 ^ 53 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      have : (34 + 4 * 2 ^ 20 : ℝ) / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 := by norm_num
      linarith
    have : |b1 * decay| / 2 ^ 53 ≤ (34 + 4 * W) / 2 ^ 53 := div_le_div_of_nonneg_right hpb (by norm_num)
    linarith
  have hs1b' : |s1| ≤ 34 + 2 * W := by
    have := abs_sub_abs_le_abs_sub s1 (start + m1)
    have : (33 + 2 * W) / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 := by
      have : (33 + 2 * W) / 2 ^ 53 ≤ (33 + 2 * 2 ^ 20) / 2 ^ 53 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      have : (33 + 2 * 2 ^ 20 : ℝ) / 2 ^ 53 + 1 / 2 ^ 60 ≤ 1 := by norm_num
      linarith
    have : |start + m1| / 2 ^ 53 ≤ (33 + 2 * W) / 2 ^ 53 := div_le_div_of_nonneg_right hs1b (by norm_num)
    linarith
  have hfb : |s1 - pr| ≤ 69 + 6 * W := (abs_sub _ _).trans (by linarith)
  have r10 := er (s1 - pr) (hfb.trans (by
    have : (69 : ℝ) + 6 * 2 ^ 20 ≤ 2 ^ 60 := by norm_num
    linarith))
  -- Assemble.
  have hreal : schreiner initial start rate k t = (start + rate * (t - K)) - B * E := by
    simp only [schreiner, B, E, K]; ring
  refine ⟨(hr (s1 - pr) (hfb.trans (by
    have : (69 : ℝ) + 6 * 2 ^ 20 ≤ 2 ^ 60 := by norm_num
    linarith))).1, ?_⟩
  show |rnd (s1 - pr) - schreiner initial start rate k t| ≤ _
  rw [hreal]
  have hid : rnd (s1 - pr) - ((start + rate * (t - K)) - B * E) =
      (rnd (s1 - pr) - (s1 - pr)) + (s1 - (start + m1)) + (m1 - rate * (t - K)) - (pr - B * E) := by
    ring
  rw [hid]
  have t1 := abs_sub ((rnd (s1 - pr) - (s1 - pr)) + (s1 - (start + m1)) + (m1 - rate * (t - K)))
    (pr - B * E)
  have t2 := abs_add_le ((rnd (s1 - pr) - (s1 - pr)) + (s1 - (start + m1))) (m1 - rate * (t - K))
  have t3 := abs_add_le (rnd (s1 - pr) - (s1 - pr)) (s1 - (start + m1))
  have q10 : |s1 - pr| / 2 ^ 53 ≤ (69 + 6 * W) / 2 ^ 53 := div_le_div_of_nonneg_right hfb (by norm_num)
  have q5 : |start + m1| / 2 ^ 53 ≤ (33 + 2 * W) / 2 ^ 53 := div_le_div_of_nonneg_right hs1b (by norm_num)
  have qK47 : |rate| * K / 2 ^ 47 ≤ 29 / 20 * W / 2 ^ 47 := div_le_div_of_nonneg_right hRK (by norm_num)
  have qK48 : |rate| * K / 2 ^ 48 ≤ 29 / 20 * W / 2 ^ 48 := div_le_div_of_nonneg_right hRK (by norm_num)
  have qt : (|rate| * t + 2 * (|rate| * K)) / 2 ^ 53 ≤ (16 + 29 / 10 * W) / 2 ^ 53 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have qR : |rate| / 2 ^ 60 ≤ W / 2 ^ 60 := div_le_div_of_nonneg_right hR (by norm_num)
  have qB : |B| * δe ≤ (16 + 29 / 20 * W) * δe := mul_le_mul_of_nonneg_right hB hδ0
  -- The rounding terms, collected: at most `W · 213/2^53 + 290/2^53`, inside `(W + 16)/2^45`.
  have hsum : (69 + 6 * W) / 2 ^ 53 + 1 / 2 ^ 60 + ((33 + 2 * W) / 2 ^ 53 + 1 / 2 ^ 60) +
      (29 / 20 * W / 2 ^ 47 + (16 + 29 / 10 * W) / 2 ^ 53 + W / 2 ^ 60 + (32 + 4 * W) / 2 ^ 53 +
        1 / 2 ^ 60) +
      ((34 + 4 * W) / 2 ^ 53 + 1 / 2 ^ 60 +
        2 * (29 / 20 * W / 2 ^ 48 + (34 + 7 * W) / 2 ^ 53 + 3 / 2 ^ 60)) ≤ (W + 16) / 2 ^ 45 := by
    rw [show (69 + 6 * W) / 2 ^ 53 + 1 / 2 ^ 60 + ((33 + 2 * W) / 2 ^ 53 + 1 / 2 ^ 60) +
      (29 / 20 * W / 2 ^ 47 + (16 + 29 / 10 * W) / 2 ^ 53 + W / 2 ^ 60 + (32 + 4 * W) / 2 ^ 53 +
        1 / 2 ^ 60) +
      ((34 + 4 * W) / 2 ^ 53 + 1 / 2 ^ 60 +
        2 * (29 / 20 * W / 2 ^ 48 + (34 + 7 * W) / 2 ^ 53 + 3 / 2 ^ 60)) =
      W * (6 / 2 ^ 53 + 2 / 2 ^ 53 + 29 / 20 / 2 ^ 47 + 29 / 10 / 2 ^ 53 + 1 / 2 ^ 60 + 4 / 2 ^ 53 +
        4 / 2 ^ 53 + 29 / 10 / 2 ^ 48 + 14 / 2 ^ 53) +
      (69 / 2 ^ 53 + 33 / 2 ^ 53 + 16 / 2 ^ 53 + 32 / 2 ^ 53 + 34 / 2 ^ 53 + 68 / 2 ^ 53 +
        10 / 2 ^ 60) by ring,
      show (W + 16) / 2 ^ 45 = W * (1 / 2 ^ 45) + 16 / 2 ^ 45 by ring]
    have : W * (6 / 2 ^ 53 + 2 / 2 ^ 53 + 29 / 20 / 2 ^ 47 + 29 / 10 / 2 ^ 53 + 1 / 2 ^ 60 +
        4 / 2 ^ 53 + 4 / 2 ^ 53 + 29 / 10 / 2 ^ 48 + 14 / 2 ^ 53) ≤ W * (1 / 2 ^ 45) :=
      mul_le_mul_of_nonneg_left (by norm_num) hW0
    have : (69 : ℝ) / 2 ^ 53 + 33 / 2 ^ 53 + 16 / 2 ^ 53 + 32 / 2 ^ 53 + 34 / 2 ^ 53 + 68 / 2 ^ 53 +
        10 / 2 ^ 60 ≤ 16 / 2 ^ 45 := by norm_num
    linarith
  have hδW : (16 + 29 / 20 * W) * δe ≤ (16 + 2 * W) * δe :=
    mul_le_mul_of_nonneg_right (by linarith) hδ0
  linarith

/-- The rounded Schreiner kernel is within `(16 + 2W) δe + (W + 16) / 2^45` bar
of the real Schreiner solution (`fpSchreiner_error_and_value`). -/
theorem fpSchreiner_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (ln2 initial start rate t h decay W δe : ℝ)
    (hln : |ln2 - Real.log 2| ≤ 1 / 2 ^ 54)
    (hP0 : 0 ≤ initial) (hP1 : initial ≤ 16) (hA0 : 0 ≤ start) (hA1 : start ≤ 16)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (ht : 0 ≤ t) (ht1 : t ≤ 2 ^ 40) (hRt : |rate| * t ≤ 16)
    (hW : |rate| * h ≤ W) (hW1 : W ≤ 2 ^ 20)
    (he : |decay - Real.exp (-(decayRate h) * t)| ≤ δe) (hδ : δe ≤ 1 / 2 ^ 40) :
    |fpSchreiner rnd ln2 initial start rate t h decay -
      schreiner initial start rate (decayRate h) t| ≤
      (16 + 2 * W) * δe + (W + 16) / 2 ^ 45 :=
  (fpSchreiner_error_and_value rnd hr ln2 initial start rate t h decay W δe hln (by linarith) hA1
    (by rw [abs_le]; constructor <;> linarith)
    hh0 hh1 ht ht1 hRt hW hW1 he hδ).2

-- 2^-1074 is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- libm's exp2 of the rounded `-t/h` is within `2^-46` of the real decay
`e^(-kt)`, for any finite segment. -/
theorem binary64_decay_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (t h argument decay : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ h)
    (hdiv : Binary64Nearest (-t / h) argument) (hexp : Exp2Output rnd argument decay) :
    |decay - Real.exp (-(decayRate h) * t)| ≤ 1 / 2 ^ 46 := by
  have hr31 : RoundsNearestOn rnd 31 := fun x hx => hr x (hx.trans (by norm_num))
  have hq0 := haldane_argument_nonpos t h ht0 (by linarith)
  have hx : argument ≤ 0 := binary64_nearest_nonpositive _ _ hq0 hdiv
  have hacc := exp2Output_accuracy rnd hr31 argument decay hdiv.1 hx hexp
  have hsharp := division_decay_sharp (-t / h) argument hq0
    (binary64_haldane_division_error t h argument ht0 ht1 hh hdiv)
  rw [decayRate_exponent]
  have := abs_sub_le decay (Real.exp (argument * Real.log 2)) (Real.exp ((-t / h) * Real.log 2))
  have hε : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 2 ^ 60 := by
    calc (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 2 ^ 60 := by norm_num
  have : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 60 + (4 / 2 ^ 53 + 1 / 2 ^ 60) ≤ 1 / 2 ^ 46 := by norm_num
  linarith

/-- Rust's `LN_2` is libm's `exp2P1`, within `2^-54` of `ln 2`. -/
theorem exp2P1_near_log_two : |exp2P1 - Real.log 2| ≤ 1 / 2 ^ 54 := by
  have h := exp2_coefficient_1_error
  norm_num at h ⊢
  linarith

-- binary64Max is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- One rounded transit across a ramp with `|R| h ≤ W` is within
`(W + 16) / 2^44` bar of the real Schreiner solution, for any finite segment. -/
theorem binary64_schreiner_update_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (initial start rate t h argument decay W : ℝ)
    (hP0 : 0 ≤ initial) (hP1 : initial ≤ 16) (hA0 : 0 ≤ start) (hA1 : start ≤ 16)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (ht : 0 ≤ t) (ht1 : t ≤ 2 ^ 40) (hRt : |rate| * t ≤ 16)
    (hW : |rate| * h ≤ W) (hW1 : W ≤ 2 ^ 20)
    (hdiv : Binary64Nearest (-t / h) argument) (hexp : Exp2Output rnd argument decay) :
    |fpSchreiner rnd exp2P1 initial start rate t h decay -
      schreiner initial start rate (decayRate h) t| ≤ (W + 16) / 2 ^ 44 := by
  have htmax : t ≤ binary64Max := by
    refine ht1.trans ?_
    unfold binary64Max
    have h1 : (2 : ℝ) ^ (40 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (40 : ℤ) = 2 ^ 40 := by norm_num
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
  have hd := binary64_decay_error rnd hr t h argument decay ht htmax hh0 hdiv hexp
  have h := fpSchreiner_error rnd hr exp2P1 initial start rate t h decay W (1 / 2 ^ 46)
    exp2P1_near_log_two hP0 hP1 hA0 hA1 hh0 hh1 ht ht1 hRt hW hW1 hd (by norm_num)
  have hW0 : 0 ≤ W := le_trans (by nlinarith [abs_nonneg rate]) hW
  have e1 : (16 + 2 * W) * (1 / 2 ^ 46) = 16 / 2 ^ 46 + W * (2 / 2 ^ 46) := by ring
  have e2 : (W + 16) / 2 ^ 45 = W * (1 / 2 ^ 45) + 16 / 2 ^ 45 := by ring
  have e3 : (W + 16) / 2 ^ 44 = W * (1 / 2 ^ 44) + 16 / 2 ^ 44 := by ring
  have e4 : W * (2 / 2 ^ 46) + W * (1 / 2 ^ 45) = W * (1 / 2 ^ 44) := by ring
  have e5 : (16 : ℝ) / 2 ^ 46 + 16 / 2 ^ 45 ≤ 16 / 2 ^ 44 := by norm_num
  linarith

/-! ### Transits in a dive -/

/-- A real transit never amplifies a difference in its starting tension or
starting inspired pressure, and a difference in its rate costs at most `t`
times it. -/
theorem schreiner_close (x y A B R R' k t : ℝ) (hk : 0 < k) (ht : 0 ≤ t) :
    |schreiner x A R k t - schreiner y B R' k t| ≤ max |x - y| |A - B| + t * |R - R'| := by
  have hform : ∀ P S Q : ℝ, schreiner P S Q k t =
      S * (1 - Real.exp (-k * t)) + P * Real.exp (-k * t) +
        Q * (t - (1 - Real.exp (-k * t)) / k) := by
    intro P S Q; unfold schreiner; ring
  obtain ⟨hE0, hE1⟩ := decay_range k t hk.le ht
  set E := Real.exp (-k * t)
  -- The rate's coefficient `t - (1 - E)/k` lies in `[0, t]`.
  have hc0 : (1 - E) / k ≤ t := by
    rw [div_le_iff₀ hk]
    have := Real.add_one_le_exp (-k * t)
    linarith
  have hc1 : 0 ≤ (1 - E) / k := div_nonneg (by linarith) hk.le
  rw [hform, hform, show A * (1 - E) + x * E + R * (t - (1 - E) / k) -
      (B * (1 - E) + y * E + R' * (t - (1 - E) / k)) =
      E * (x - y) + (1 - E) * (A - B) + (t - (1 - E) / k) * (R - R') by ring]
  have h1 : |E * (x - y)| ≤ E * max |x - y| |A - B| := by
    rw [abs_mul, abs_of_pos hE0]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hE0.le
  have h2 : |(1 - E) * (A - B)| ≤ (1 - E) * max |x - y| |A - B| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have h3 : |(t - (1 - E) / k) * (R - R')| ≤ t * |R - R'| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have := abs_add_le (E * (x - y) + (1 - E) * (A - B)) ((t - (1 - E) / k) * (R - R'))
  have := abs_add_le (E * (x - y)) ((1 - E) * (A - B))
  nlinarith

/-- After `n` segments of any kind, the computed tension is within
`εA + Σ ε j` of the real one, when each segment moves a difference by at most
the larger of it and `εA`, plus its own `ε j`. -/
theorem tension_error_accumulates_steps (C R ε : ℕ → ℝ) (εA : ℝ) (N : ℕ) (hεA : 0 ≤ εA)
    (hε : ∀ j < N, 0 ≤ ε j) (h0 : C 0 = R 0)
    (hstep : ∀ j < N, |C (j + 1) - R (j + 1)| ≤ max |C j - R j| εA + ε j) :
    ∀ n ≤ N, |C n - R n| ≤ εA + ∑ j ∈ Finset.range n, ε j := by
  intro n hn
  induction n with
  | zero => simp [h0, hεA]
  | succ n ih =>
    have hlt : n < N := by omega
    have he := ih (by omega)
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range n, ε j :=
      Finset.sum_nonneg (fun j hj => hε j (by have := Finset.mem_range.mp hj; omega))
    rw [Finset.sum_range_succ]
    have := hstep n hlt
    have : max |C n - R n| εA ≤ εA + ∑ j ∈ Finset.range n, ε j := max_le he (by linarith)
    linarith

-- binary64Max is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- The rounded ramp rate `fraction · (end - start) / t` is off by at most
`2^-40 / t`: the transit's pressure change is computed to within `2^-40` bar.
The water vapour subtracted from both ends cancels. Transits are at least
`2^-40` minutes long, so the quotient stays finite. -/
theorem fpRate_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour fc fr fromc fromr toc tor t : ℝ)
    (hfc : |fc - fr| ≤ 2 / 2 ^ 47) (hfr0 : 0 ≤ fr) (hfr1 : fr ≤ 1)
    (hfrom : |fromc - fromr| ≤ 2 / 2 ^ 47) (hto : |toc - tor| ≤ 2 / 2 ^ 47)
    (hfr' : 1 / 2 ≤ fromr ∧ fromr ≤ 16) (htr' : 1 / 2 ≤ tor ∧ tor ≤ 16)
    (hvap : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (ht0 : 1 / 2 ^ 40 ≤ t) (ht1 : t ≤ 2 ^ 40) :
    t * |rnd (rnd (fc * rnd (rnd (toc - vapour) - rnd (fromc - vapour))) / t) -
      fr * (tor - fromr) / t| ≤ 1 / 2 ^ 40 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
  have ha := abs_le.mp hfrom
  have hb := abs_le.mp hto
  have hs := e (fromc - vapour) (by rw [abs_le]; constructor <;> linarith)
  have he := e (toc - vapour) (by rw [abs_le]; constructor <;> linarith)
  set s := rnd (fromc - vapour)
  set en := rnd (toc - vapour)
  have hD := e (en - s) (by
    have := abs_le.mp hs; have := abs_le.mp he; rw [abs_le]; constructor <;> linarith)
  set D := rnd (en - s)
  have hDr : |D - (tor - fromr)| ≤ 7 / 2 ^ 47 := by
    have hid : D - (tor - fromr) = (D - (en - s)) + (en - (toc - vapour)) - (s - (fromc - vapour)) +
        (toc - tor) - (fromc - fromr) := by ring
    rw [hid]
    have := abs_sub ((D - (en - s)) + (en - (toc - vapour)) - (s - (fromc - vapour)) + (toc - tor))
      (fromc - fromr)
    have := abs_add_le ((D - (en - s)) + (en - (toc - vapour)) - (s - (fromc - vapour))) (toc - tor)
    have := abs_sub ((D - (en - s)) + (en - (toc - vapour))) (s - (fromc - vapour))
    have := abs_add_le (D - (en - s)) (en - (toc - vapour))
    linarith
  have hDb : |D| ≤ 16 := by
    have := abs_sub_abs_le_abs_sub D (tor - fromr)
    have : |tor - fromr| ≤ 31 / 2 := by rw [abs_le]; constructor <;> linarith
    have : (7 : ℝ) / 2 ^ 47 ≤ 1 / 2 := by norm_num
    linarith
  have hfc1 : |fc| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub fc fr; rw [abs_of_nonneg hfr0] at this
    have : (2 : ℝ) / 2 ^ 47 ≤ 1 := by norm_num
    linarith
  have hprod : |fc * D| ≤ 32 := by
    rw [abs_mul]; calc |fc| * |D| ≤ 2 * 16 := mul_le_mul hfc1 hDb (abs_nonneg _) (by norm_num)
      _ = 32 := by norm_num
  have hy := e (fc * D) (hprod.trans (by norm_num))
  set y := rnd (fc * D)
  have hyr : |y - fr * (tor - fromr)| ≤ 47 / 2 ^ 47 := by
    have hid : y - fr * (tor - fromr) = (y - fc * D) + fc * (D - (tor - fromr)) +
        (fc - fr) * (tor - fromr) := by ring
    rw [hid]
    have h1 : |fc * (D - (tor - fromr))| ≤ 2 * (7 / 2 ^ 47) := by
      rw [abs_mul]; exact mul_le_mul hfc1 hDr (abs_nonneg _) (by norm_num)
    have h2 : |(fc - fr) * (tor - fromr)| ≤ 2 / 2 ^ 47 * 16 := by
      rw [abs_mul]
      exact mul_le_mul hfc (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by positivity)
    have := abs_add_le ((y - fc * D) + fc * (D - (tor - fromr))) ((fc - fr) * (tor - fromr))
    have := abs_add_le (y - fc * D) (fc * (D - (tor - fromr)))
    linarith
  have hyb : |y| ≤ 33 := by
    have := abs_sub_abs_le_abs_sub y (fc * D)
    have : (1 : ℝ) / 2 ^ 47 ≤ 1 := by norm_num
    linarith
  -- The division, with relative error and the true subnormal floor.
  have hq : |y / t| ≤ binary64Max := by
    rw [abs_div, abs_of_pos htp, div_le_iff₀ htp]
    unfold binary64Max
    have h1 : (2 : ℝ) ^ (60 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (60 : ℤ) = 2 ^ 60 := by norm_num
    have h3 : (33 : ℝ) ≤ 2 ^ 60 * (1 / 2 ^ 40) := by norm_num
    have h4 : 2 ^ 60 * (1 / 2 ^ 40) ≤ (2 : ℝ) ^ 60 * t := mul_le_mul_of_nonneg_left ht0 (by norm_num)
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
  have hqd : |y / t| ≤ 2 ^ 60 := by
    rw [abs_div, abs_of_pos htp, div_le_iff₀ htp]
    have : (33 : ℝ) ≤ 2 ^ 60 * (1 / 2 ^ 40) := by norm_num
    have : 2 ^ 60 * (1 / 2 ^ 40) ≤ (2 : ℝ) ^ 60 * t := mul_le_mul_of_nonneg_left ht0 (by norm_num)
    linarith
  have hdiv := binary64_rounding_error (y / t) (rnd (y / t)) hq (hr _ hqd)
  have hfloor : t * ((2 : ℝ) ^ (-1074 : ℤ) / 2) ≤ 1 / 2 ^ 60 := by
    have : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
    have hq0 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := (zpow_pos (by norm_num) _).le
    calc t * ((2 : ℝ) ^ (-1074 : ℤ) / 2) ≤ 2 ^ 40 * (1 / 2 ^ 100 / 2) :=
          mul_le_mul ht1 (by linarith) (by positivity) (by positivity)
      _ ≤ 1 / 2 ^ 60 := by norm_num
  rw [show rnd (y / t) - fr * (tor - fromr) / t =
      (rnd (y / t) - y / t) + (y - fr * (tor - fromr)) / t by field_simp; ring]
  calc t * |(rnd (y / t) - y / t) + (y - fr * (tor - fromr)) / t|
      ≤ t * (|rnd (y / t) - y / t| + |(y - fr * (tor - fromr)) / t|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) htp.le
    _ = t * |rnd (y / t) - y / t| + |y - fr * (tor - fromr)| := by
        rw [abs_div, abs_of_pos htp]; field_simp
    _ ≤ t * (|y / t| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2) + 47 / 2 ^ 47 :=
        add_le_add (mul_le_mul_of_nonneg_left hdiv htp.le) hyr
    _ = |y| / 2 ^ 53 + t * ((2 : ℝ) ^ (-1074 : ℤ) / 2) + 47 / 2 ^ 47 := by
        rw [abs_div, abs_of_pos htp]; field_simp
    _ ≤ 33 / 2 ^ 53 + 1 / 2 ^ 60 + 47 / 2 ^ 47 := by
        have : |y| / 2 ^ 53 ≤ 33 / 2 ^ 53 := div_le_div_of_nonneg_right hyb (by norm_num)
        linarith
    _ ≤ 1 / 2 ^ 40 := by norm_num

/-- One constant-depth step: the computed tension moves a difference by at most
the larger of it and the inspired pressure's error, plus `1/(4·10^12)`. -/
theorem constant_step_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (C R Ac Ar t h argument decay : ℝ)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 15 / 2) (hA0 : 0 ≤ Ac) (hA1 : Ac ≤ 15 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ h)
    (hdiv : Binary64Nearest (-t / h) argument) (hexp : Exp2Output rnd argument decay)
    (hd1 : decay ≤ 1) :
    |binary64Interpolation rnd C Ac decay - haldane R Ar (decayRate h) t| ≤
      max |C - R| |Ac - Ar| + 1 / (4 * 10 ^ 12) := by
  have h1 := binary64_haldane_update_close rnd hr C Ac t h argument decay hC0 hC1 hA0 hA1 ht0 ht1 hh
    hdiv hexp hd1
  have h2 := haldane_close C R Ac Ar (decayRate h) t (decayRate_positive h (by linarith)).le ht0
  have := abs_sub_le (binary64Interpolation rnd C Ac decay) (haldane C Ac (decayRate h) t)
    (haldane R Ar (decayRate h) t)
  linarith

/-- One transit: the computed tension moves a difference by at most the larger
of it and the starting inspired pressure's error, plus the kernel's rounding
and the rate's error times the duration. -/
theorem transit_step_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (C R Ac Ar Rc Rr t h argument decay W ρ : ℝ)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 16) (hA0 : 0 ≤ Ac) (hA1 : Ac ≤ 16)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (ht : 0 ≤ t) (ht1 : t ≤ 2 ^ 40) (hRt : |Rc| * t ≤ 16)
    (hW : |Rc| * h ≤ W) (hW1 : W ≤ 2 ^ 20) (hρ : t * |Rc - Rr| ≤ ρ)
    (hdiv : Binary64Nearest (-t / h) argument) (hexp : Exp2Output rnd argument decay) :
    |fpSchreiner rnd exp2P1 C Ac Rc t h decay - schreiner R Ar Rr (decayRate h) t| ≤
      max |C - R| |Ac - Ar| + ((W + 16) / 2 ^ 44 + ρ) := by
  have h1 := binary64_schreiner_update_close rnd hr C Ac Rc t h argument decay W hC0 hC1 hA0 hA1
    hh0 hh1 ht ht1 hRt hW hW1 hdiv hexp
  have h2 := schreiner_close C R Ac Ar Rc Rr (decayRate h) t (decayRate_positive h (by linarith)) ht
  have := abs_sub_le (fpSchreiner rnd exp2P1 C Ac Rc t h decay) (schreiner C Ac Rc (decayRate h) t)
    (schreiner R Ar Rr (decayRate h) t)
  linarith

/-- A dive of constant-depth segments and transits, then a ceiling, all in
binary64. Each segment is described by how far it can move the difference
between computed and real tensions: `constant_step_close` gives
`1/(4·10^12)` for a constant-depth segment and `transit_step_close` gives
`(W + 16)/2^44 + ρ` for a transit. With the per-segment budgets summing to at
most `δ - 2^-41`, at the ceiling the model reports for compartment `i`, and at
every deeper pressure up to 16 bar, the real model on the real tensions falls
short of its allowance by at most `2^-30 + 140 δ` bar. -/
theorem fpDive_ceiling_steps (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (low high surface aN aHe bN bHe δ : ℝ) (N : ℕ) (nC hC nR hR εN εH : ℕ → ℝ)
    (hl0 : 0 ≤ low) (hlh : low ≤ high) (hh1 : high ≤ 1)
    (haN : 1 / 5 ≤ aN ∧ aN ≤ 9 / 5) (haHe : 1 / 5 ≤ aHe ∧ aHe ≤ 9 / 5)
    (hbN : 21 / 50 ≤ bN ∧ bN ≤ 49 / 50) (hbHe : 21 / 50 ≤ bHe ∧ bHe ≤ 49 / 50)
    (hda : |aHe - aN| ≤ 1 / 2) (hdb : |bHe - bN| ≤ 1 / 10)
    (hs : Binary64Value surface) (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 16)
    -- Each segment's budget, from `constant_step_close` or `transit_step_close`.
    (h0N : nC 0 = nR 0) (h0H : hC 0 = hR 0)
    (hεN : ∀ j < N, 0 ≤ εN j) (hεH : ∀ j < N, 0 ≤ εH j)
    (hstepN : ∀ j < N, |nC (j + 1) - nR (j + 1)| ≤ max |nC j - nR j| (1 / 2 ^ 41) + εN j)
    (hstepH : ∀ j < N, |hC (j + 1) - hR (j + 1)| ≤ max |hC j - hR j| (1 / 2 ^ 41) + εH j)
    (hδN : 1 / 2 ^ 41 + ∑ j ∈ Finset.range N, εN j ≤ δ)
    (hδH : 1 / 2 ^ 41 + ∑ j ∈ Finset.range N, εH j ≤ δ) (hδ1 : δ ≤ 1 / 2 ^ 20)
    -- The final state: computed tensions are binary64 values in range, and the
    -- compartment has breathed air.
    (hvN : Binary64Value (nC N)) (hvH : Binary64Value (hC N))
    (hCN : 0 ≤ nC N ∧ nC N ≤ 15 / 2) (hCH : 0 ≤ hC N ∧ hC N ≤ 15 / 2)
    (hnR : 0 ≤ nR N) (hhR : 0 ≤ hR N) (hτ : 1 / 4 ≤ nR N + hR N)
    -- The reference, refreshed in f64 from the computed state of all compartments.
    {m : ℕ} (i : Fin m) (Tm am bm : Fin m → ℝ) (owes : Bool) (previous : Option ℝ)
    (hTi : Tm i = rnd (nC N + hC N)) (hai : am i = fpBlend rnd (nC N) (hC N) aN aHe)
    (hbi : bm i = fpBlend rnd (nC N) (hC N) bN bHe)
    (hTm : ∀ j, 0 ≤ Tm j ∧ Tm j ≤ 16) (ham : ∀ j, 0 ≤ am j ∧ am j ≤ 2)
    (hbm : ∀ j, 2 / 5 ≤ bm j ∧ bm j ≤ 1)
    (hfirst : Binary64Value (effectiveReference surface
        (fpRefreshReference rnd low surface Tm am bm owes previous)) ∧
      0 ≤ effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous) ∧
      effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous) ≤ 16) :
    let first := effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous)
    let c := fpCompartmentCeiling rnd low high first surface (fpBlend rnd (nC N) (hC N) aN aHe)
      (fpBlend rnd (nC N) (hC N) bN bHe) (rnd (nC N + hC N))
    ∀ p, c ≤ p → p ≤ 16 →
      nR N + hR N - (1 / 2 ^ 30 + 140 * δ) ≤
        slidingAllowed low high first surface (blendedCoefficient (nR N) (hR N) aN aHe)
          (blendedCoefficient (nR N) (hR N) bN bHe) p := by
  intro first c p hcp hp16
  obtain ⟨hfv, hf0, hf1⟩ := hfirst
  have heN := tension_error_accumulates_steps nC nR εN (1 / 2 ^ 41) N (by positivity) hεN h0N
    hstepN N le_rfl
  have heH := tension_error_accumulates_steps hC hR εH (1 / 2 ^ 41) N (by positivity) hεH h0H
    hstepH N le_rfl
  have href : surface < first → rnd (nC N + hC N) - 1 / 2 ^ 31 ≤
      allowedTension (fpBlend rnd (nC N) (hC N) aN aHe) (fpBlend rnd (nC N) (hC N) bN bHe) low first := by
    intro hsf
    cases hrr : fpRefreshReference rnd low surface Tm am bm owes previous with
    | none =>
      simp only [first, effectiveReference, hrr, Option.getD_none] at hsf
      exact absurd hsf (lt_irrefl _)
    | some r =>
      simp only [first, effectiveReference, hrr, Option.getD_some] at hsf ⊢
      have := fpRefreshReference_covers rnd hr low surface Tm am bm owes previous hl0
        (hlh.trans hh1) hTm ham hbm r hrr hsf i
      rwa [hTi, hai, hbi] at this
  have hδ0 : 0 ≤ δ := le_trans (by
    have : (0 : ℝ) ≤ ∑ j ∈ Finset.range N, εN j :=
      Finset.sum_nonneg (fun j hj => hεN j (Finset.mem_range.mp hj))
    positivity) hδN
  exact fpCeiling_safe_of_close rnd hr low high first surface aN aHe bN bHe (nR N) (hR N)
    (nC N) (hC N) δ hl0 hlh hh1 haN haHe hbN hbHe hda hdb hfv hs hs0 hs1 hf0 hf1 hnR hhR hτ hvN hvH
    hCN.1 (by linarith [hCN.2]) hCH.1 (by linarith [hCH.2]) hδ0 hδ1 (heN.trans hδN)
    (heH.trans hδH) href p hcp hp16

/-- For a ramp of at most 3 bar a minute and the slowest published half-time
(`W ≤ 3 · 640`), with the rate rounded as `fpRate_error` bounds, a transit's
budget is at most `1/(8·10^9)` bar. -/
theorem transit_budget (W : ℝ) (hW : W ≤ 3 * 640) :
    (W + 16) / 2 ^ 44 + 1 / 2 ^ 40 ≤ 1 / (8 * 10 ^ 9) := by
  have : (W + 16) / 2 ^ 44 ≤ (3 * 640 + 16) / 2 ^ 44 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have : ((3 : ℝ) * 640 + 16) / 2 ^ 44 + 1 / 2 ^ 40 ≤ 1 / (8 * 10 ^ 9) := by norm_num
  linarith

end DecoSpec
