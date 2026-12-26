import DecoSpec.FixedArithmetic

/-! Ambient and inspired pressure in fixed point.

`water_pressure` and `Environment::ambient_at` in `src/environment.rs`, and
`inspired` in `src/tissue.rs`. A depth is a count of micrometres, a pressure a
count of `2^-40` bar, a gas fraction a count of `2^-31`. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- `Bar::WATER_VAPOUR`: 0.0627 bar to the nearest step. -/
def vapourFx : ℤ := 68939379062

theorem vapourFx_error : |(vapourFx : ℝ) - 627 / 10000 * 2 ^ 40| ≤ 9 / 20 := by
  unfold vapourFx; rw [abs_le]; constructor <;> norm_num

/-- `water_pressure`: the quotient with one more bit, then rounded. -/
def waterPressureFx (depth : ℤ) (mpb : ℕ) : ℤ :=
  depth.sign * ((divideWide (depth.natAbs * 2 ^ 41) mpb + 1) / 2 : ℕ)

/-- `Environment::ambient_at`. -/
def ambientFx (surface : ℤ) (mpb : ℕ) (depth : ℤ) : ℤ := surface + waterPressureFx depth mpb

/-- The ambient pressure is within half a step of the real one. -/
theorem ambientFx_error (surface depth : ℤ) (mpb : ℕ) (hd : 0 ≤ depth)
    (hfit : depth ≤ 2 ^ 20 * mpb) (hm : 0 < mpb) :
    |(ambientFx surface mpb depth : ℝ) / 2 ^ 40 - (surface / 2 ^ 40 + depth / mpb)| ≤
      1 / 2 ^ 41 := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hd
  have hq : waterPressureFx d mpb = ((d * 2 ^ 41 / mpb + 1) / 2 : ℕ) := by
    unfold waterPressureFx divideWide
    have hfit' : d ≤ 2 ^ 20 * mpb := by exact_mod_cast hfit
    have hlt : d * 2 ^ 41 < mpb * 2 ^ 64 := by
      calc d * 2 ^ 41 ≤ 2 ^ 20 * mpb * 2 ^ 41 := Nat.mul_le_mul_right _ hfit'
        _ = mpb * 2 ^ 61 := by ring
        _ < mpb * 2 ^ 64 := Nat.mul_lt_mul_of_pos_left (by norm_num) hm
    rw [Int.natAbs_natCast,
      ite_eq_right (not_le.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hlt))]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp
    · rw [Int.sign_eq_one_of_pos (by exact_mod_cast h0), one_mul]
  have h := natDiv_real (d * 2 ^ 41) mpb hm
  unfold ambientFx
  rw [hq]
  generalize d * 2 ^ 41 / mpb = q at h ⊢
  cast_powers at h
  have h1 : 2 * ((q + 1) / 2) ≤ q + 1 := by omega
  have h2 : q ≤ 2 * ((q + 1) / 2) := by omega
  have h1' : 2 * (((q + 1) / 2 : ℕ) : ℝ) ≤ q + 1 := by exact_mod_cast h1
  have h2' : (q : ℝ) ≤ 2 * (((q + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
  generalize (q + 1) / 2 = r at h1' h2'
  rw [show (d : ℝ) * 2 ^ 41 / mpb = 2 * (d / mpb * 2 ^ 40) by ring] at h
  rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast,
    show ((surface : ℝ) + r) / 2 ^ 40 - (surface / 2 ^ 40 + d / mpb) =
      (r - d / mpb * 2 ^ 40) / 2 ^ 40 by ring, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 40),
    show (1 : ℝ) / 2 ^ 41 = 1 / 2 / 2 ^ 40 by norm_num]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

/-- `inspired`, for one gas: its share of the ambient pressure less water vapour. -/
def inspiredFx (ambient : ℤ) (share : ℕ) : ℤ := portionFx (ambient - vapourFx) share

/-- The inspired pressure is within one step of the real one at the same ambient
pressure. -/
theorem inspiredFx_error (ambient : ℤ) (share : ℕ) (hs : share ≤ 2 ^ 31) :
    |(inspiredFx ambient share : ℝ) / 2 ^ 40 -
      share / 2 ^ 31 * (ambient / 2 ^ 40 - 627 / 10000)| ≤ 1 / 2 ^ 40 := by
  have h1 := portionFx_error (ambient - vapourFx) share
  have hv := vapourFx_error
  have hs' : (share : ℝ) / 2 ^ 31 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h := (Nat.cast_le (α := ℝ)).mpr hs; cast_powers at h; exact h
  have hs0 : (0 : ℝ) ≤ share / 2 ^ 31 := by positivity
  unfold inspiredFx
  set F := (portionFx (ambient - vapourFx) share : ℝ)
  set f := (share : ℝ) / 2 ^ 31
  rw [Int.cast_sub] at h1
  rw [show F / 2 ^ 40 - f * ((ambient : ℝ) / 2 ^ 40 - 627 / 10000) =
      ((F - (ambient - vapourFx) * f) - f * (vapourFx - 627 / 10000 * 2 ^ 40)) / 2 ^ 40 by ring,
    abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 40)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
  rw [abs_mul, abs_of_nonneg hs0]
  have := mul_le_mul hs' hv (abs_nonneg _) (by norm_num)
  linarith

/-- An inspired pressure is no larger than the pressure it is a share of. -/
theorem inspiredFx_abs (ambient : ℤ) (share : ℕ) (hs : share ≤ 2 ^ 31) :
    |(inspiredFx ambient share : ℝ)| ≤ |((ambient - vapourFx : ℤ) : ℝ)| + 1 := by
  have h1 := portionFx_error (ambient - vapourFx) share
  have hs' : (share : ℝ) / 2 ^ 31 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h := (Nat.cast_le (α := ℝ)).mpr hs; cast_powers at h; exact h
  unfold inspiredFx
  set v := ((ambient - vapourFx : ℤ) : ℝ)
  have h2 : |v * (share / 2 ^ 31)| ≤ |v| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ share / 2 ^ 31)]
    exact mul_le_of_le_one_right (abs_nonneg _) hs'
  have h3 := abs_sub_abs_le_abs_sub (portionFx (ambient - vapourFx) share : ℝ) (v * (share / 2 ^ 31))
  linarith

/-- With a whole under `2^32` a share is exact but for rounding down. -/
theorem shareFx_error_small (part whole : ℕ) (hw : 0 < whole) (hw1 : whole < 2 ^ 32)
    (hp : part ≤ whole) : |(shareFx part whole : ℝ) / 2 ^ 64 - part / whole| ≤ 1 / 2 ^ 64 := by
  have hwR : (0 : ℝ) < whole := by exact_mod_cast hw
  unfold shareFx
  split_ifs with h
  · have : part = whole := le_antisymm hp h
    subst this
    rw [div_self (ne_of_gt hwR), show ((2 ^ 64 - 1 : ℕ) : ℝ) = 2 ^ 64 - 1 by norm_num]
    norm_num
  · push Not at h
    rw [divideMixed_small _ _ hw1 (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos 64))]
    have h2 := natDiv_real (part * 2 ^ 64) whole hw
    generalize part * 2 ^ 64 / whole = q at h2 ⊢
    cast_powers at h2
    rw [show (part : ℝ) * 2 ^ 64 / whole = part / whole * 2 ^ 64 by ring] at h2
    generalize (part : ℝ) / whole = x at h2 ⊢
    rw [show (q : ℝ) / 2 ^ 64 - x = (q - x * 2 ^ 64) / 2 ^ 64 by field_simp, abs_div,
      abs_of_pos (by positivity : (0:ℝ) < 2 ^ 64)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2]

/-- Scaling keeps the order of fractions, in the direction of the value's sign. -/
theorem scaleFx_mono (value : ℤ) (f g : ℕ) (h : f ≤ g) :
    (0 ≤ value → scaleFx value f ≤ scaleFx value g) ∧
      (value ≤ 0 → scaleFx value g ≤ scaleFx value f) := by
  have hm : (value.natAbs * f + 2 ^ 63) / 2 ^ 64 ≤ (value.natAbs * g + 2 ^ 63) / 2 ^ 64 :=
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  unfold scaleFx
  generalize (value.natAbs * f + 2 ^ 63) / 2 ^ 64 = a at hm ⊢
  generalize (value.natAbs * g + 2 ^ 63) / 2 ^ 64 = b at hm ⊢
  rcases lt_trichotomy value 0 with hv | hv | hv
  · rw [Int.sign_eq_neg_one_of_neg hv]; constructor <;> intro _ <;> omega
  · subst hv; simp
  · rw [Int.sign_eq_one_of_pos hv]; constructor <;> intro _ <;> omega

/-- The largest fraction leaves a value of ordinary size alone. -/
theorem scaleFx_whole (value : ℤ) (hv : value.natAbs < 2 ^ 62) :
    scaleFx value (2 ^ 64 - 1) = value := by
  have : (value.natAbs * (2 ^ 64 - 1) + 2 ^ 63) / 2 ^ 64 = value.natAbs := by omega
  unfold scaleFx
  rw [this]
  exact Int.sign_mul_natAbs value

end DecoSpec
