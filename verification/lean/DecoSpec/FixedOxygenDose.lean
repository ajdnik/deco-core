import DecoSpec.FixedExp
import DecoSpec.FixedLog
import DecoSpec.Oxygen

/-! Oxygen tolerance units in fixed point: `otu_dose` in `src/oxygen.rs`.

The dose is `minutes * ((p - 0.5) / 0.5) ^ 0.83`, with the power taken as
`2^(0.83 log2 x)`. The computed rate is within `2^-30` units a minute of the real
one up to 17 bar, even when the pressure it is given is itself `2^-38` bar off;
the dose adds its own rounding, `2^-40` units. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- The rate in units a minute, as a count of `2^-32`. The excess pressure is a
count of `2^-40` bar and the kernel reads it as one of `2^-32`; dividing by half a
bar doubles it. Together that takes seven off the logarithm. -/
def otuRateFx (excess : ℕ) : ℕ := exp2Fx (scaleFx (log2Fx excess - 7 * 2 ^ 56) otuExponentFx)

/-- `otu_dose`, for a duration in milliseconds. -/
def otuDoseFx (excess t : ℕ) : ℕ :=
  min (divideWide (t * (otuRateFx excess * 2 ^ 8)) 60000) (2 ^ 63 - 1)

/-- The real rate in units a minute, at a pressure over the half bar floor. -/
noncomputable def otuRate (excess : ℝ) : ℝ := (excess / (1 / 2)) ^ (83 / 100 : ℝ)

theorem otuRate_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ otuRate x := by unfold otuRate; positivity

/-- Up to 32 bar over the floor the rate is below 64 units a minute. -/
theorem otuRate_le (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 32) : otuRate x ≤ 64 := by
  unfold otuRate
  calc (x / (1 / 2)) ^ (83 / 100 : ℝ) ≤ (64 : ℝ) ^ (83 / 100 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ ≤ (64 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 64 := Real.rpow_one _

/-- A power below one of a sum is at most the sum of the powers. -/
theorem rpow_subadd (a b s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (a + b) ^ s ≤ a ^ s + b ^ s := by
  rcases ha.eq_or_lt with h | ha'
  · subst h; rw [zero_add, Real.zero_rpow hs0.ne', zero_add]
  rcases hb.eq_or_lt with h | hb'
  · subst h; rw [add_zero, Real.zero_rpow hs0.ne', add_zero]
  have hc : 0 < a + b := by linarith
  have key : ∀ x, 0 < x → x ≤ a + b → x / (a + b) * (a + b) ^ s ≤ x ^ s := by
    intro x hx hxc
    have h1 : (x / (a + b)) ^ (1 : ℝ) ≤ (x / (a + b)) ^ s :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hx hc) ((div_le_one hc).mpr hxc) hs1
    rw [Real.rpow_one] at h1
    calc _ ≤ (x / (a + b)) ^ s * (a + b) ^ s :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc.le _)
      _ = x ^ s := by rw [Real.div_rpow hx.le hc.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hc s).ne']
  have h1 := key a ha' (by linarith)
  have h2 := key b hb' (by linarith)
  calc (a + b) ^ s = a / (a + b) * (a + b) ^ s + b / (a + b) * (a + b) ^ s := by
        rw [← add_mul, ← add_div, div_self hc.ne', one_mul]
    _ ≤ _ := add_le_add h1 h2

/-- How far the rate moves with the pressure: at a difference of `2^-38` bar, by
at most `5/8` of `2^-30` units a minute, wherever it is. -/
theorem otuRate_close (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x - y| ≤ 1 / 2 ^ 38) :
    |otuRate x - otuRate y| ≤ 5 / 8 / 2 ^ 30 := by
  have hstep : ((1 : ℝ) / 2 ^ 37) ^ (83 / 100 : ℝ) ≤ 5 / 8 / 2 ^ 30 := by
    refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (83 / 100 : ℝ) * ((100 : ℕ) : ℝ) = ((83 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have one : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a - b ≤ 1 / 2 ^ 38 →
      otuRate a - otuRate b ≤ 5 / 8 / 2 ^ 30 := by
    intro a b ha hb hab
    unfold otuRate
    have h1 : (a / (1 / 2)) ^ (83 / 100 : ℝ) ≤ (b / (1 / 2) + 1 / 2 ^ 37) ^ (83 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have : (1 : ℝ) / 2 ^ 37 = 2 * (1 / 2 ^ 38) := by norm_num
      rw [this]; linarith
    have h2 := rpow_subadd (b / (1 / 2)) (1 / 2 ^ 37) (83 / 100) (by positivity) (by positivity)
      (by norm_num) (by norm_num)
    linarith
  have h' := abs_le.mp h
  rw [abs_le]
  constructor
  · linarith [one y x hy hx (by linarith)]
  · exact one x y hx hy h'.2

/-- The computed rate, against the real one at the pressure the code has. -/
theorem otuRateFx_error (e : ℕ) (he0 : 0 < e) (he : e ≤ 2 ^ 45) :
    |(otuRateFx e : ℝ) / 2 ^ 32 - otuRate (e / 2 ^ 40)| ≤ 11 / 20 / 2 ^ 32 := by
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he0
  have heR' : (e : ℝ) ≤ 2 ^ 45 := by
    have h := (Nat.cast_le (α := ℝ)).mpr he; cast_powers at h; exact h
  have he' : (0 : ℝ) < e := by linarith
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl := log2Fx_error e he0 (by omega)
  -- The real logarithm of the ratio.
  have hr0 : (0 : ℝ) < e / 2 ^ 40 / (1 / 2) := by positivity
  have hr : Real.log (e / 2 ^ 32) / Real.log 2 =
      Real.log (e / 2 ^ 40 / (1 / 2)) / Real.log 2 + 7 := by
    rw [show (e : ℝ) / 2 ^ 32 = e / 2 ^ 40 / (1 / 2) * 2 ^ 7 by ring,
      Real.log_mul hr0.ne' (by positivity), Real.log_pow, add_div]
    congr 1
    field_simp
    norm_num
  rw [hr] at hl
  have hlo : -39 ≤ Real.log (e / 2 ^ 40 / (1 / 2)) / Real.log 2 := by
    rw [le_div_iff₀ hL0]
    have h1 : Real.log (1 / 2 ^ 39) ≤ Real.log (e / 2 ^ 40 / (1 / 2)) :=
      Real.log_le_log (by positivity) (by
        rw [show (e : ℝ) / 2 ^ 40 / (1 / 2) = e / 2 ^ 39 by ring]
        exact div_le_div_of_nonneg_right heR (by positivity))
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1; linarith
  have hhi : Real.log (e / 2 ^ 40 / (1 / 2)) / Real.log 2 ≤ 6 := by
    rw [div_le_iff₀ hL0]
    have h1 : Real.log (e / 2 ^ 40 / (1 / 2)) ≤ Real.log (2 ^ 6) :=
      Real.log_le_log hr0 (by
        rw [show (e : ℝ) / 2 ^ 40 / (1 / 2) = e / 2 ^ 39 by ring, div_le_iff₀ (by positivity)]
        exact heR'.trans (by norm_num))
    rw [Real.log_pow] at h1
    push_cast at h1; linarith
  have hrate : otuRate (e / 2 ^ 40) =
      Real.exp (83 / 100 * (Real.log (e / 2 ^ 40 / (1 / 2)) / Real.log 2) * Real.log 2) := by
    unfold otuRate
    rw [Real.rpow_def_of_pos hr0]; congr 1; field_simp
  have hle := otuRate_le (e / 2 ^ 40) (by positivity) (by
    rw [div_le_iff₀ (by positivity)]; exact heR'.trans (by norm_num))
  rw [hrate] at hle ⊢
  set ℓ := Real.log (e / 2 ^ 40 / (1 / 2)) / Real.log 2
  -- The exponent.
  have hsc := scaleFx_error (log2Fx e - 7 * 2 ^ 56) otuExponentFx
  have hf := otuExponentFx_error
  unfold otuRateFx
  rw [Int.cast_sub, show ((7 * 2 ^ 56 : ℤ) : ℝ) = 7 * 2 ^ 56 by norm_num] at hsc
  set p := scaleFx (log2Fx e - 7 * 2 ^ 56) otuExponentFx
  set L := (log2Fx e : ℝ)
  set g := (otuExponentFx : ℝ) / 2 ^ 64
  have hL : |L / 2 ^ 56 - 7 - ℓ| ≤ 17 / 2 ^ 60 := by
    rw [show L / 2 ^ 56 - 7 - ℓ = L / 2 ^ 56 - (ℓ + 7) by ring]; exact hl
  have hLb : |L / 2 ^ 56 - 7| ≤ 40 := by
    have h := abs_le.mp hL
    have : (17 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hpow : |(p : ℝ) / 2 ^ 56 - 83 / 100 * ℓ| ≤ 2 / 2 ^ 56 := by
    have a1 : |((p : ℝ) - (L - 7 * 2 ^ 56) * g) / 2 ^ 56| ≤ 1 / 2 / 2 ^ 56 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
      exact div_le_div_of_nonneg_right hsc (by positivity)
    have a2 : |(L / 2 ^ 56 - 7) * (g - 83 / 100)| ≤ 40 * (1 / 2 ^ 64) := by
      rw [abs_mul]; exact mul_le_mul hLb hf (abs_nonneg _) (by norm_num)
    have a3 : |83 / 100 * (L / 2 ^ 56 - 7 - ℓ)| ≤ 83 / 100 * (17 / 2 ^ 60) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 83 / 100)]
      exact mul_le_mul_of_nonneg_left hL (by norm_num)
    rw [show (p : ℝ) / 2 ^ 56 - 83 / 100 * ℓ = (p - (L - 7 * 2 ^ 56) * g) / 2 ^ 56 +
      (L / 2 ^ 56 - 7) * (g - 83 / 100) + 83 / 100 * (L / 2 ^ 56 - 7 - ℓ) by field_simp; ring]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)).trans ?_
    norm_num
  have hp31 : p ≤ 31 * 2 ^ 56 := by
    have h := (abs_le.mp hpow).2
    have h2 : (p : ℝ) / 2 ^ 56 ≤ 31 := by
      have : (2 : ℝ) / 2 ^ 56 ≤ 1 := by norm_num
      linarith
    rw [div_le_iff₀ (by positivity)] at h2
    exact_mod_cast h2
  have hx := exp2Fx_error p hp31
  have hL1 : Real.log 2 ≤ 7 / 10 := log_two_certified_bounds.2.trans (by norm_num)
  have hc := exp_close ((p : ℝ) / 2 ^ 56 * Real.log 2) (83 / 100 * ℓ * Real.log 2)
    (2 / 2 ^ 56 * (7 / 10)) (by norm_num) (by
      rw [← sub_mul, abs_mul, abs_of_pos hL0]
      exact mul_le_mul hpow hL1 hL0.le (by positivity))
  set E := Real.exp (83 / 100 * ℓ * Real.log 2)
  set E' := Real.exp ((p : ℝ) / 2 ^ 56 * Real.log 2)
  have hc' : |E' - E| ≤ 64 * (8 / 7 * (2 / 2 ^ 56 * (7 / 10))) :=
    hc.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have hE' : E' / 2 ^ 60 ≤ 65 / 2 ^ 60 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := (abs_le.mp hc').2
    have : (64 : ℝ) * (8 / 7 * (2 / 2 ^ 56 * (7 / 10))) ≤ 1 := by norm_num
    linarith
  rw [show (exp2Fx p : ℝ) / 2 ^ 32 - E = (exp2Fx p / 2 ^ 32 - E') + (E' - E) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (hx.trans (add_le_add le_rfl hE')) hc').trans ?_)
  norm_num

/-- The dose over `t` milliseconds at a stored pressure `excess` over the floor,
against the real dose at a real pressure `x` within `2^-38` bar of it. The last
two hypotheses keep the dose inside the clock's range. -/
theorem otuDoseFx_error (e t : ℕ) (x : ℝ) (he0 : 0 < e) (he : e ≤ 2 ^ 45) (hx : 0 ≤ x)
    (hex : |(e : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 38) (hfit : (t : ℝ) / 60000 * otuRate x ≤ 2 ^ 22)
    (hfit' : (t : ℝ) / 60000 / 2 ^ 30 ≤ 1) :
    |(otuDoseFx e t : ℝ) / 2 ^ 40 - t / 60000 * otuRate x| ≤
      1 / 2 ^ 40 + (t : ℝ) / 60000 / 2 ^ 30 := by
  have h1 := otuRateFx_error e he0 he
  have h2 := otuRate_close (e / 2 ^ 40) x (by positivity) hx hex
  set m := (t : ℝ) / 60000 with hm
  have hm0 : 0 ≤ m := by positivity
  have h3 : |(otuRateFx e : ℝ) / 2 ^ 32 - otuRate x| ≤ 1 / 2 ^ 30 := by
    refine (abs_sub_le _ (otuRate (e / 2 ^ 40)) _).trans ((add_le_add h1 h2).trans ?_)
    norm_num
  set r := otuRateFx e
  set R := otuRate x
  have h4 : |m * ((r : ℝ) / 2 ^ 32 - R)| ≤ m / 2 ^ 30 := by
    rw [abs_mul, abs_of_nonneg hm0, div_eq_mul_one_div m]
    exact mul_le_mul_of_nonneg_left h3 hm0
  have hN : ((t * (r * 2 ^ 8) : ℕ) : ℝ) / 60000 = m * (r / 2 ^ 32) * 2 ^ 40 := by
    rw [hm]; cast_powers; ring
  -- Nothing saturates.
  have hlt : t * (r * 2 ^ 8) < 60000 * 2 ^ 63 := by
    have h5 : m * ((r : ℝ) / 2 ^ 32) ≤ 2 ^ 22 + 1 := by
      have := (abs_le.mp h4).2
      rw [mul_sub] at this; linarith
    have h6 : ((t * (r * 2 ^ 8) : ℕ) : ℝ) / 60000 < 2 ^ 63 := by
      rw [hN]
      calc _ ≤ ((2 : ℝ) ^ 22 + 1) * 2 ^ 40 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ < 2 ^ 63 := by norm_num
    rw [div_lt_iff₀ (by norm_num)] at h6
    have h7 : ((t * (r * 2 ^ 8) : ℕ) : ℝ) < ((2 ^ 63 * 60000 : ℕ) : ℝ) := by
      rw [Nat.cast_mul (2 ^ 63)]; cast_powers; cast_powers at h6; exact h6
    have := Nat.cast_lt.mp h7
    rwa [mul_comm (2 ^ 63)] at this
  have hd : otuDoseFx e t = t * (r * 2 ^ 8) / 60000 := by
    unfold otuDoseFx divideWide
    change min (if 60000 ≤ t * (r * 2 ^ 8) / 2 ^ 64 then _ else t * (r * 2 ^ 8) / 60000) _ = _
    rw [ite_eq_right (by omega), min_eq_left (by omega)]
  have hq := natDiv_real (t * (r * 2 ^ 8)) 60000 (by norm_num)
  rw [hd]
  generalize t * (r * 2 ^ 8) / 60000 = q at hq ⊢
  rw [show ((60000 : ℕ) : ℝ) = 60000 by norm_num, hN] at hq
  have h5 : |((q : ℝ) - m * (r / 2 ^ 32) * 2 ^ 40) / 2 ^ 40| ≤ 1 / 2 ^ 40 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
  rw [show (q : ℝ) / 2 ^ 40 - m * R = (q - m * (r / 2 ^ 32) * 2 ^ 40) / 2 ^ 40 +
    m * (r / 2 ^ 32 - R) by ring]
  exact (abs_add_le _ _).trans (add_le_add h5 h4)

end DecoSpec
