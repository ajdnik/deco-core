import DecoSpec.FixedUptake

/-! The power kernel of `src/fixed.rs`, `exp2`.

The power is split into a whole number rounded up and what that overshoots by,
which is an uptake. The result is a count of `2^-32`: within half a step, and one
part in `2^60`, of the real power up to `2^31` (`exp2Fx_error`). Past `2^32` the
code saturates; no caller here comes near it. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- `2^above * 2^(-below)` in steps of `2^-32`, for `above` up to 31: the code's
shift, with its rounding. -/
def powerFx (above : ℤ) (below : ℕ) : ℕ :=
  let scaled := 2 ^ 63 - uptakeWithin below / 2
  if above = 31 then scaled else (scaled / 2 ^ (30 - above).toNat + 1) / 2

/-- `exp2`, for a `power` that is a count of `2^-56`. -/
def exp2Fx (power : ℤ) : ℕ :=
  let floor := power / 2 ^ 56
  let part := (power % 2 ^ 56).toNat * 2 ^ 8
  let above := if part = 0 then floor else floor + 1
  let below := if part = 0 then 0 else 2 ^ 64 - part
  if above ≤ 31 then powerFx above below
  else if above = 32 ∧ below ≠ 0 then 2 * (2 ^ 63 - uptakeWithin below / 2)
  else 2 ^ 64 - 1

/-- A shift by one bit less, then a rounded halving, is a rounded shift. -/
theorem halve_rounded (s n : ℕ) :
    |(((s / 2 ^ n + 1) / 2 : ℕ) : ℝ) - s / 2 ^ (n + 1)| ≤ 1 / 2 := by
  have h := natDiv_real s (2 ^ n) (by positivity)
  generalize s / 2 ^ n = q at h ⊢
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  have h1 : 2 * ((q + 1) / 2) ≤ q + 1 := by omega
  have h2 : q ≤ 2 * ((q + 1) / 2) := by omega
  have h1' : 2 * (((q + 1) / 2 : ℕ) : ℝ) ≤ q + 1 := by exact_mod_cast h1
  have h2' : (q : ℝ) ≤ 2 * (((q + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [show (s : ℝ) / 2 ^ (n + 1) = s / 2 ^ n / 2 by rw [pow_succ, div_div]]
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem powerFx_error (above : ℤ) (below : ℕ) (ha : above ≤ 31) (hb : below < 2 ^ 64) :
    |(powerFx above below : ℝ) / 2 ^ 32 -
      Real.exp ((above - below / 2 ^ 64) * Real.log 2)| ≤
        1 / 2 ^ 33 + Real.exp ((above - below / 2 ^ 64) * Real.log 2) / 2 ^ 60 := by
  obtain ⟨hu, he⟩ := uptakeWithin_error below hb
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 31 - above)
  -- The real power, with the whole part as a shift.
  have hx : Real.exp ((above - (below : ℝ) / 2 ^ 64) * Real.log 2) =
      Real.exp (-((below : ℝ) / 2 ^ 64 * Real.log 2)) * (2 ^ 31 / 2 ^ n) := by
    have h1 : (above : ℝ) = 31 - n := by
      have h := (Int.cast_inj (α := ℝ)).mpr hn
      push_cast at h; linarith
    rw [h1, show (31 - (n : ℝ) - below / 2 ^ 64) * Real.log 2 =
      -((below : ℝ) / 2 ^ 64 * Real.log 2) + ((31 : ℕ) * Real.log 2 - n * Real.log 2) by
        push_cast; ring, Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num)]
  rw [hx]
  set x := Real.exp (-((below : ℝ) / 2 ^ 64 * Real.log 2))
  have hxl : 1 / 2 ≤ x := by
    have hb1 : (below : ℝ) / 2 ^ 64 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h := (Nat.cast_le (α := ℝ)).mpr hb.le; cast_powers at h; exact h
    calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ x := Real.exp_le_exp.mpr (by nlinarith)
  have hw : (0 : ℝ) < 2 ^ 31 / 2 ^ n := by positivity
  set w := (2 : ℝ) ^ 31 / 2 ^ n with hwdef
  -- What is shifted.
  have hs : |((2 ^ 63 - uptakeWithin below / 2 : ℕ) : ℝ) / 2 ^ 63 - x| ≤ 7 / 2 ^ 64 := by
    have h1 : 2 * (uptakeWithin below / 2) ≤ uptakeWithin below := by omega
    have h2 : uptakeWithin below ≤ 2 * (uptakeWithin below / 2) + 1 := by omega
    have h1' := (Nat.cast_le (α := ℝ)).mpr h1
    have h2' := (Nat.cast_le (α := ℝ)).mpr h2
    rw [Nat.cast_sub (by omega)]
    generalize uptakeWithin below / 2 = v at h1' h2' ⊢
    cast_powers at h1' h2' ⊢
    set u := (uptakeWithin below : ℝ)
    have e1 : |(u - 2 * v) / 2 ^ 64| ≤ 1 / 2 ^ 64 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]; constructor <;> linarith
    rw [show ((2 : ℝ) ^ 63 - v) / 2 ^ 63 - x = (u - 2 * v) / 2 ^ 64 - (u / 2 ^ 64 - (1 - x)) by
      ring]
    refine ((abs_sub _ _).trans (add_le_add e1 he)).trans (le_of_eq (by ring))
  -- The shift itself.
  have hr : |(powerFx above below : ℝ) -
      ((2 ^ 63 - uptakeWithin below / 2 : ℕ) : ℝ) / 2 ^ n| ≤ 1 / 2 := by
    unfold powerFx
    simp only
    generalize 2 ^ 63 - uptakeWithin below / 2 = s
    split_ifs with h
    · have : n = 0 := by omega
      subst this; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [show (30 - above).toNat = k by omega]
      exact halve_rounded s k
  set r := (powerFx above below : ℝ)
  set s := ((2 ^ 63 - uptakeWithin below / 2 : ℕ) : ℝ)
  have h1 : |(r - s / 2 ^ n) / 2 ^ 32| ≤ 1 / 2 / 2 ^ 32 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 32)]
    exact div_le_div_of_nonneg_right hr (by positivity)
  have h2 : |(s / 2 ^ 63 - x) * w| ≤ 7 / 2 ^ 64 * w := by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_right hs hw.le
  have h3 : 7 / 2 ^ 64 * w ≤ x * w / 2 ^ 60 := by
    rw [show 7 / 2 ^ 64 * w = 7 / 16 * w / 2 ^ 60 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hw.le
  rw [show r / 2 ^ 32 - x * w = (r - s / 2 ^ n) / 2 ^ 32 + (s / 2 ^ 63 - x) * w by
    rw [hwdef]; field_simp; ring]
  refine (abs_add_le _ _).trans ((add_le_add h1 (h2.trans h3)).trans (le_of_eq ?_))
  norm_num

/-- For every power up to 31 the computed value is within half a step of `2^-32`,
and one part in `2^60`, of the real one. -/
theorem exp2Fx_error (power : ℤ) (hp : power ≤ 31 * 2 ^ 56) :
    |(exp2Fx power : ℝ) / 2 ^ 32 - Real.exp (power / 2 ^ 56 * Real.log 2)| ≤
      1 / 2 ^ 33 + Real.exp (power / 2 ^ 56 * Real.log 2) / 2 ^ 60 := by
  have hdm := Int.mul_ediv_add_emod power (2 ^ 56)
  have hm0 := Int.emod_nonneg power (by norm_num : (2 ^ 56 : ℤ) ≠ 0)
  have hm1 := Int.emod_lt_of_pos power (by norm_num : (0 : ℤ) < 2 ^ 56)
  unfold exp2Fx
  simp only
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hm0
  rw [hm] at hdm hm1 ⊢
  generalize power / 2 ^ 56 = f at hdm ⊢
  rw [Int.toNat_natCast]
  have hpR : (power : ℝ) / 2 ^ 56 = f + m / 2 ^ 56 := by
    rw [← hdm]; push_cast; ring
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp only [zero_mul, ite_true]
    rw [ite_eq_left (by omega)]
    have h := powerFx_error f 0 (by omega) (by positivity)
    rw [hpR]
    simpa using h
  · have hne : m * 2 ^ 8 ≠ 0 := by positivity
    simp only [ite_eq_right hne]
    have hfl : f + 1 ≤ 31 := by omega
    rw [ite_eq_left hfl]
    have h := powerFx_error (f + 1) (2 ^ 64 - m * 2 ^ 8) hfl (by omega)
    have hb : ((2 ^ 64 - m * 2 ^ 8 : ℕ) : ℝ) / 2 ^ 64 = 1 - m / 2 ^ 56 := by
      rw [Nat.cast_sub (by omega)]; cast_powers
      rw [show (2 : ℝ) ^ 64 = 2 ^ 56 * 2 ^ 8 by norm_num]; field_simp
    rw [hb, Int.cast_add, Int.cast_one,
      show (f : ℝ) + 1 - (1 - m / 2 ^ 56) = f + m / 2 ^ 56 by ring, ← hpR] at h
    exact h

/-- Exponentials of nearby numbers. -/
theorem exp_close (a b d : ℝ) (hd : d ≤ 1 / 8) (h : |a - b| ≤ d) :
    |Real.exp a - Real.exp b| ≤ Real.exp b * (8 / 7 * d) := by
  have h' := abs_le.mp h
  have hb := Real.exp_pos b
  have hd0 : 0 ≤ d := (abs_nonneg _).trans h
  have e1 : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; congr 1; ring
  have l1 := Real.add_one_le_exp (a - b)
  have l2 : Real.exp (a - b) ≤ 1 + 8 / 7 * d := by
    have h2 := Real.add_one_le_exp (-d)
    have h3 : Real.exp (a - b) ≤ Real.exp d := Real.exp_le_exp.mpr h'.2
    have h4 : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos d
    have h6 : Real.exp d * (1 - d) ≤ 1 := by
      calc _ ≤ Real.exp d * Real.exp (-d) := mul_le_mul_of_nonneg_left (by linarith) h5.le
        _ = 1 := h4
    have h7 : Real.exp d ≤ 8 / 7 := by nlinarith
    nlinarith
  rw [e1, show Real.exp b * Real.exp (a - b) - Real.exp b =
    Real.exp b * (Real.exp (a - b) - 1) by ring, abs_mul, abs_of_pos hb]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  rw [abs_le]; constructor <;> linarith [h'.1]

end DecoSpec
