import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The integer operations of `src/fixed.rs`.

Each definition is the operation the Rust code performs, over unbounded
integers. A `u64` "fraction" `f` stands for `f / 2^64`. The theorems say what
each operation computes: exactly where it is exact, and otherwise how far the
result is from the real one. Where the code builds a wide product or quotient
from 32-bit halves, a theorem shows the halves add up to it and that no partial
result leaves 64 bits. -/
namespace DecoSpec

/-- `push_cast` for expressions with powers such as `2 ^ 64`, which it would
otherwise multiply out. -/
macro "cast_powers" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    -Nat.reducePow, -Nat.reduceAdd, -Nat.reduceMul] $[$loc]?)

/-! ### Products -/

/-- `mul_wide`: the four partial products add up to `a * b`, and no partial sum
passes 64 bits. The low word is `(cross << 32) | (low & 0xffffffff)`. -/
theorem mul_wide_exact (a b : ℕ) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let low := a % 2 ^ 32 * (b % 2 ^ 32)
    let mid := a / 2 ^ 32 * (b % 2 ^ 32) + low / 2 ^ 32
    let cross := a % 2 ^ 32 * (b / 2 ^ 32) + mid % 2 ^ 32
    let high := a / 2 ^ 32 * (b / 2 ^ 32) + mid / 2 ^ 32 + cross / 2 ^ 32
    high * 2 ^ 64 + (cross % 2 ^ 32 * 2 ^ 32 + low % 2 ^ 32) = a * b ∧
      low < 2 ^ 64 ∧ mid < 2 ^ 64 ∧ cross < 2 ^ 64 ∧ high < 2 ^ 64 := by
  intro low mid cross high
  have hab : a * b = a / 2 ^ 32 * (b / 2 ^ 32) * 2 ^ 64 + a / 2 ^ 32 * (b % 2 ^ 32) * 2 ^ 32 +
      a % 2 ^ 32 * (b / 2 ^ 32) * 2 ^ 32 + a % 2 ^ 32 * (b % 2 ^ 32) := by
    conv_lhs => rw [← Nat.div_add_mod a (2 ^ 32), ← Nat.div_add_mod b (2 ^ 32)]
    ring
  have bound : ∀ x y : ℕ, x ≤ 2 ^ 32 - 1 → y ≤ 2 ^ 32 - 1 → x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    fun x y hx hy => Nat.mul_le_mul hx hy
  have h00 := bound (a % 2 ^ 32) (b % 2 ^ 32) (by omega) (by omega)
  have h10 := bound (a / 2 ^ 32) (b % 2 ^ 32) (by omega) (by omega)
  have h01 := bound (a % 2 ^ 32) (b / 2 ^ 32) (by omega) (by omega)
  have h11 := bound (a / 2 ^ 32) (b / 2 ^ 32) (by omega) (by omega)
  simp only [low, mid, cross, high]
  rw [hab]
  generalize a % 2 ^ 32 * (b % 2 ^ 32) = p00 at *
  generalize a / 2 ^ 32 * (b % 2 ^ 32) = p10 at *
  generalize a % 2 ^ 32 * (b / 2 ^ 32) = p01 at *
  generalize a / 2 ^ 32 * (b / 2 ^ 32) = p11 at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `mul_fraction`: the high word of the product. -/
def mulFraction (a b : ℕ) : ℕ := a * b / 2 ^ 64

/-- Rounding a natural quotient down loses less than one. -/
theorem natDiv_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b - 1 < ((a / b : ℕ) : ℝ) ∧ ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  refine ⟨?_, Nat.cast_div_le⟩
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hb']
  have h : a < (a / b + 1) * b := by
    have := Nat.div_add_mod a b
    have := Nat.mod_lt a hb
    rw [add_mul, one_mul, mul_comm (a / b)]; omega
  exact_mod_cast h

theorem mulFraction_real (a b : ℕ) :
    (a : ℝ) * b / 2 ^ 64 - 1 < (mulFraction a b : ℝ) ∧
      (mulFraction a b : ℝ) ≤ (a : ℝ) * b / 2 ^ 64 := by
  have h := natDiv_real (a * b) (2 ^ 64) (by positivity)
  cast_powers at h
  exact h

/-- A product with a fraction does not exceed the other factor. -/
theorem mulFraction_le (a b : ℕ) (hb : b < 2 ^ 64) : mulFraction a b ≤ a := by
  unfold mulFraction
  exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hb.le)

theorem mulFraction_comm (a b : ℕ) : mulFraction a b = mulFraction b a := by
  unfold mulFraction; rw [mul_comm]

/-- `scale`: a signed value times a fraction, to nearest with ties away from
zero. -/
def scaleFx (value : ℤ) (fraction : ℕ) : ℤ :=
  value.sign * ((value.natAbs * fraction + 2 ^ 63) / 2 ^ 64 : ℕ)

/-- The code rounds by adding the top bit of the low word to the high word. -/
theorem scale_rounding_bit (x : ℕ) :
    x / 2 ^ 64 + x % 2 ^ 64 / 2 ^ 63 = (x + 2 ^ 63) / 2 ^ 64 := by omega

/-- `scale` is within half a step of the real product. -/
theorem scaleFx_error (value : ℤ) (fraction : ℕ) :
    |(scaleFx value fraction : ℝ) - value * (fraction / 2 ^ 64)| ≤ 1 / 2 := by
  have h := natDiv_real (value.natAbs * fraction + 2 ^ 63) (2 ^ 64) (Nat.two_pow_pos 64)
  unfold scaleFx
  generalize (value.natAbs * fraction + 2 ^ 63) / 2 ^ 64 = q at h ⊢
  cast_powers at h
  rw [show ((value.natAbs : ℝ) * fraction + 2 ^ 63) / 2 ^ 64 =
    (value.natAbs : ℝ) * (fraction / 2 ^ 64) + 1 / 2 by ring] at h
  have hsign : (value : ℝ) = (value.sign : ℝ) * (value.natAbs : ℝ) := by
    have := Int.sign_mul_natAbs value
    rw [← Int.cast_natCast, ← Int.cast_mul, this]
  have hround : |(q : ℝ) - (value.natAbs : ℝ) * (fraction / 2 ^ 64)| ≤ 1 / 2 := by
    generalize (value.natAbs : ℝ) * (fraction / 2 ^ 64) = x at h ⊢
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  rw [Int.cast_mul, Int.cast_natCast, hsign, mul_assoc, ← mul_sub, abs_mul]
  have hs1 : |(value.sign : ℝ)| ≤ 1 := by
    rcases lt_trichotomy value 0 with hv | hv | hv
    · rw [Int.sign_eq_neg_one_of_neg hv]; norm_num
    · subst hv; norm_num
    · rw [Int.sign_eq_one_of_pos hv]; norm_num
  calc _ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul hs1 hround (abs_nonneg _) (by norm_num)
    _ = 1 / 2 := one_mul _

theorem scaleFx_zero (fraction : ℕ) : scaleFx 0 fraction = 0 := by simp [scaleFx]

/-- `scale` never passes the value it scales, nor changes its sign. Kani proves
the same of the compiled function (`scale_contract`). -/
theorem scaleFx_range (value : ℤ) (fraction : ℕ) (hf : fraction < 2 ^ 64) :
    (0 ≤ value → 0 ≤ scaleFx value fraction ∧ scaleFx value fraction ≤ value) ∧
      (value ≤ 0 → value ≤ scaleFx value fraction ∧ scaleFx value fraction ≤ 0) := by
  have hm : (value.natAbs * fraction + 2 ^ 63) / 2 ^ 64 ≤ value.natAbs := by
    have h1 : value.natAbs * fraction ≤ value.natAbs * (2 ^ 64 - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  unfold scaleFx
  generalize (value.natAbs * fraction + 2 ^ 63) / 2 ^ 64 = q at hm
  rcases lt_trichotomy value 0 with hv | hv | hv
  · rw [Int.sign_eq_neg_one_of_neg hv]; constructor <;> intro _ <;> constructor <;> omega
  · subst hv; simp
  · rw [Int.sign_eq_one_of_pos hv]; constructor <;> intro _ <;> constructor <;> omega

/-! ### Quotients -/

/-- `divide_wide`: a 128-bit number over a 32-bit one, or the largest `u64` when
the quotient does not fit. -/
def divideWide (n d : ℕ) : ℕ := if d ≤ n / 2 ^ 64 then 2 ^ 64 - 1 else n / d

/-- The code's two steps of long division, on 32-bit digits, give the whole
quotient, and each digit fits. -/
theorem divide_wide_exact (high low d : ℕ) (hlow : low < 2 ^ 64) (hd : high < d) :
    let first := high * 2 ^ 32 + low / 2 ^ 32
    let second := first % d * 2 ^ 32 + low % 2 ^ 32
    first / d * 2 ^ 32 + second / d = (high * 2 ^ 64 + low) / d ∧
      first / d < 2 ^ 32 ∧ second / d < 2 ^ 32 := by
  intro first second
  have hdp : 0 < d := by omega
  have h1 := Nat.div_add_mod first d
  have h2 := Nat.div_add_mod second d
  have hm1 := Nat.mod_lt first hdp
  have hm2 := Nat.mod_lt second hdp
  refine ⟨?_, ?_, ?_⟩
  · symm
    apply Nat.div_eq_of_lt_le
    · have : (first / d * 2 ^ 32 + second / d) * d =
          d * (first / d) * 2 ^ 32 + d * (second / d) := by ring
      rw [this]; simp only [first, second] at *; omega
    · have : (first / d * 2 ^ 32 + second / d + 1) * d =
          d * (first / d) * 2 ^ 32 + d * (second / d) + d := by ring
      rw [this]; simp only [first, second] at *; omega
  · rw [Nat.div_lt_iff_lt_mul hdp]; simp only [first]; omega
  · rw [Nat.div_lt_iff_lt_mul hdp]; simp only [second]; omega

/-- How far `divide_mixed` shifts a divisor to bring it under `2^32`. -/
def mixedShift (d : ℕ) : ℕ := Nat.size d - 32

/-- `divide_mixed`: `n / d` for a 128-bit `n`, after dropping the same number of
low bits from both. -/
def divideMixed (n d : ℕ) : ℕ := divideWide (n / 2 ^ mixedShift d) (d / 2 ^ mixedShift d)

/-- The shifted divisor fits 32 bits, and keeps 31 of them if anything was
dropped. -/
theorem mixedShift_spec (d : ℕ) :
    d / 2 ^ mixedShift d < 2 ^ 32 ∧ (mixedShift d ≠ 0 → 2 ^ 31 * 2 ^ mixedShift d ≤ d) ∧
      (d < 2 ^ 32 → mixedShift d = 0) := by
  unfold mixedShift
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact (Nat.lt_size_self d).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [← pow_add]
    exact Nat.lt_size.mp (by omega)
  · have := Nat.size_le.mpr h; omega

/-- Below `2^32` nothing is dropped and the quotient is exact, rounded down. -/
theorem divideMixed_small (n d : ℕ) (hd : d < 2 ^ 32) (hn : n < d * 2 ^ 64) :
    divideMixed n d = n / d := by
  unfold divideMixed divideWide
  rw [(mixedShift_spec d).2.2 hd, pow_zero, Nat.div_one, Nat.div_one, ite_eq_right]
  exact not_le.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hn)

/-- In general the quotient is at most two steps low, and high by at most one
part in `2^30`. -/
theorem divideMixed_error (n d : ℕ) (hd : 0 < d) (hn : n < d * 2 ^ 64) :
    (n : ℝ) / d - 2 ^ 34 ≤ divideMixed n d ∧
      (divideMixed n d : ℝ) ≤ (n : ℝ) / d + (n : ℝ) / d / 2 ^ 30 ∧
      (n / 2 ^ mixedShift d / 2 ^ 64 < d / 2 ^ mixedShift d →
        (n : ℝ) / d - 2 ≤ divideMixed n d) := by
  obtain ⟨-, hbig, -⟩ := mixedShift_spec d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hQ0 : (0 : ℝ) ≤ (n : ℝ) / d := by positivity
  have hnR : (n : ℝ) / d ≤ 2 ^ 64 := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hn
    cast_powers at h
    rw [div_le_iff₀ hdR, mul_comm]
    exact h.le
  unfold divideMixed divideWide
  by_cases hs : mixedShift d = 0
  · rw [hs, pow_zero, Nat.div_one, Nat.div_one,
      ite_eq_right (not_le.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hn))]
    have h := natDiv_real n d hd
    refine ⟨by linarith [h.1], by linarith [h.2, div_nonneg hQ0 (by positivity : (0:ℝ) ≤ 2 ^ 30)],
      fun _ => by linarith [h.1]⟩
  · have hb := hbig hs
    set s := mixedShift d
    have hp : 0 < 2 ^ s := by positivity
    have hpR : (0 : ℝ) < 2 ^ s := by positivity
    have hd' : 2 ^ 31 ≤ d / 2 ^ s := (Nat.le_div_iff_mul_le hp).mpr hb
    have hd'R : (2 : ℝ) ^ 31 ≤ ((d / 2 ^ s : ℕ) : ℝ) := by exact_mod_cast hd'
    have h1 := natDiv_real n (2 ^ s) hp
    have h2 := natDiv_real d (2 ^ s) hp
    cast_powers at h1 h2
    set n' := ((n / 2 ^ s : ℕ) : ℝ)
    set d' := ((d / 2 ^ s : ℕ) : ℝ)
    have hd'0 : 0 < d' := lt_of_lt_of_le (by positivity) hd'R
    set Q := (n : ℝ) / d
    have hnQ : (n : ℝ) / 2 ^ s = Q * (d / 2 ^ s) := by simp only [Q]; field_simp
    -- The quotient of the shifted numbers, before rounding down.
    have hup : n' / d' ≤ Q + Q / 2 ^ 30 := by
      rw [div_le_iff₀ hd'0]
      have : (d : ℝ) / 2 ^ s ≤ d' * (1 + 1 / 2 ^ 30) := by
        have : (2 : ℝ) ^ 31 / 2 ^ 30 ≤ d' / 2 ^ 30 := div_le_div_of_nonneg_right hd'R (by positivity)
        have h22 : (2 : ℝ) ^ 31 / 2 ^ 30 = 2 := by norm_num
        rw [mul_add, mul_one, mul_one_div]; linarith [h2.1]
      calc n' ≤ Q * (d / 2 ^ s) := by rw [← hnQ]; exact h1.2
        _ ≤ Q * (d' * (1 + 1 / 2 ^ 30)) := mul_le_mul_of_nonneg_left this hQ0
        _ = (Q + Q / 2 ^ 30) * d' := by ring
    have hlo : Q - 1 ≤ n' / d' := by
      rw [le_div_iff₀ hd'0]
      have h3 : Q * d' ≤ Q * (d / 2 ^ s) := mul_le_mul_of_nonneg_left h2.2 hQ0
      have : (1 : ℝ) ≤ d' := le_trans (by norm_num) hd'R
      nlinarith [h1.1]
    split_ifs with hsat
    · -- Saturated: the shifted numbers agree in their top bits.
      have hsatR : d' * 2 ^ 64 ≤ n' := by
        have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 64)).mp hsat
        simp only [n', d']; exact_mod_cast this
      have hge : (2 : ℝ) ^ 64 ≤ n' / d' := by rw [le_div_iff₀ hd'0]; linarith
      rw [Nat.cast_sub Nat.one_le_two_pow]
      cast_powers
      exact ⟨by linarith, by linarith, fun h => absurd hsat (not_le.mpr h)⟩
    · have h3 := natDiv_real (n / 2 ^ s) (d / 2 ^ s) (by omega)
      refine ⟨by linarith [h3.1], h3.2.trans hup, fun _ => by linarith [h3.1]⟩

/-- `share`: `part / whole` as a fraction, or the largest one when it is not
below one. -/
def shareFx (part whole : ℕ) : ℕ :=
  if whole ≤ part then 2 ^ 64 - 1 else divideMixed (part * 2 ^ 64) whole

theorem shareFx_lt (part whole : ℕ) : shareFx part whole < 2 ^ 64 := by
  unfold shareFx divideMixed divideWide
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h2
    set n := part * 2 ^ 64 / 2 ^ mixedShift whole
    have hdp : 0 < whole / 2 ^ mixedShift whole := lt_of_le_of_lt (Nat.zero_le _) h2
    rw [Nat.div_lt_iff_lt_mul hdp]
    have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 64)).mp h2
    rwa [mul_comm]

/-- `share` is within `2^-30` of the real quotient. -/
theorem shareFx_error (part whole : ℕ) (hw : 0 < whole) (hp : part ≤ whole) :
    |(shareFx part whole : ℝ) / 2 ^ 64 - part / whole| ≤ 1 / 2 ^ 30 := by
  have hwR : (0 : ℝ) < whole := by exact_mod_cast hw
  unfold shareFx
  split_ifs with h
  · have : part = whole := le_antisymm hp h
    subst this
    rw [div_self (ne_of_gt hwR)]
    have h64 : ((2 ^ 64 - 1 : ℕ) : ℝ) = 2 ^ 64 - 1 := by norm_num
    rw [h64]
    norm_num
  · push Not at h
    obtain ⟨h1, h2, -⟩ := divideMixed_error (part * 2 ^ 64) whole hw
      (Nat.mul_lt_mul_of_pos_right h (by positivity))
    cast_powers at h1 h2
    set r := (divideMixed (part * 2 ^ 64) whole : ℝ)
    have hq : (part : ℝ) / whole ≤ 1 := by
      rw [div_le_one hwR]; exact_mod_cast hp
    have hid : (part : ℝ) * 2 ^ 64 / whole = part / whole * 2 ^ 64 := by ring
    rw [hid] at h1 h2
    set q := (part : ℝ) / whole
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have : (-(1 / 2 ^ 30) + q) * 2 ^ 64 = q * 2 ^ 64 - 2 ^ 34 := by ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have : (1 / 2 ^ 30 + q) * 2 ^ 64 = q * 2 ^ 64 + 1 * 2 ^ 64 / 2 ^ 30 := by ring
      rw [this]
      refine h2.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity)))
      exact mul_le_mul_of_nonneg_right hq (by positivity)

/-- For a fixed whole, a larger part never gives a smaller share. -/
theorem shareFx_mono (part part' whole : ℕ) (h : part ≤ part') :
    shareFx part whole ≤ shareFx part' whole := by
  by_cases h' : whole ≤ part'
  · have : shareFx part' whole = 2 ^ 64 - 1 := by simp [shareFx, h']
    have := shareFx_lt part whole
    omega
  · have h0 : ¬whole ≤ part := by omega
    unfold shareFx
    rw [ite_eq_right h', ite_eq_right h0]
    unfold divideMixed divideWide
    set s := 2 ^ mixedShift whole
    have h1 : part * 2 ^ 64 / s ≤ part' * 2 ^ 64 / s :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
    have hle : part * 2 ^ 64 / s / 2 ^ 64 ≤ part' * 2 ^ 64 / s / 2 ^ 64 := Nat.div_le_div_right h1
    have hlt := shareFx_lt part whole
    unfold shareFx divideMixed divideWide at hlt
    rw [ite_eq_right h0] at hlt
    split_ifs with h3 h4 h4
    · exact le_rfl
    · exact absurd (h3.trans hle) h4
    · rw [ite_eq_right h3] at hlt; exact Nat.le_sub_one_of_lt hlt
    · exact Nat.div_le_div_right h1

/-- `portion`: a value times a `Fraction`, which has 31 fractional bits; the
whole is exact. -/
def portionFx (value : ℤ) (share : ℕ) : ℤ :=
  if share = 2 ^ 31 then value else scaleFx value (share * 2 ^ 33)

theorem portionFx_error (value : ℤ) (share : ℕ) :
    |(portionFx value share : ℝ) - value * (share / 2 ^ 31)| ≤ 1 / 2 := by
  unfold portionFx
  split_ifs with h
  · rw [h]; norm_num
  · have := scaleFx_error value (share * 2 ^ 33)
    cast_powers at this
    rwa [show (share : ℝ) * 2 ^ 33 / 2 ^ 64 = share / 2 ^ 31 by ring] at this

theorem portionFx_nonneg (value : ℤ) (share : ℕ) (hv : 0 ≤ value) (hs : share ≤ 2 ^ 31) :
    0 ≤ portionFx value share := by
  unfold portionFx
  split_ifs with h
  · exact hv
  · exact ((scaleFx_range value _ (by omega)).1 hv).1

/-- `divide_by_share`: a nonnegative value over a `Fraction`, rounded down. -/
def divideByShare (value : ℤ) (share : ℕ) : ℕ := divideWide (value.toNat * 2 ^ 31) share

theorem divideByShare_error (value share : ℕ) (hs : 0 < share)
    (hfit : value * 2 ^ 31 < share * 2 ^ 64) :
    (value : ℝ) / (share / 2 ^ 31) - 1 < divideByShare value share ∧
      (divideByShare value share : ℝ) ≤ (value : ℝ) / (share / 2 ^ 31) := by
  unfold divideByShare divideWide
  rw [Int.toNat_natCast,
    ite_eq_right (not_le.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hfit))]
  have h := natDiv_real (value * 2 ^ 31) share hs
  cast_powers at h
  rwa [show (value : ℝ) * 2 ^ 31 / share = value / (share / 2 ^ 31) by
    rw [div_div_eq_mul_div]] at h

/-- `to_share`: a 64-bit fraction rounded to 31 bits. -/
def toShare (fraction : ℕ) : ℕ := (fraction / 2 ^ 32 + 1) / 2

theorem toShare_error (fraction : ℕ) :
    |(toShare fraction : ℝ) / 2 ^ 31 - fraction / 2 ^ 64| ≤ 1 / 2 ^ 32 := by
  have h1 : 2 ^ 33 * toShare fraction ≤ fraction + 2 ^ 32 := by unfold toShare; omega
  have h2 : fraction ≤ 2 ^ 33 * toShare fraction + 2 ^ 32 := by unfold toShare; omega
  have h1' : (2 : ℝ) ^ 33 * toShare fraction ≤ fraction + 2 ^ 32 := by exact_mod_cast h1
  have h2' : (fraction : ℝ) ≤ 2 ^ 33 * toShare fraction + 2 ^ 32 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

theorem toShare_le (fraction : ℕ) (h : fraction < 2 ^ 64) : toShare fraction ≤ 2 ^ 31 := by
  unfold toShare; omega

end DecoSpec
