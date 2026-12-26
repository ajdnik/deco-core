import DecoModel.Extraction
import DecoSpec.FixedArithmetic

/-! The multiplication kernels of `src/fixed.rs`, linked to `DecoSpec`.

Each theorem says that the translated function returns, without a panic, for
every input, and that the result is the `DecoSpec` definition's. `step` uses
them in the proofs of the functions that call these. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

theorem u64_size : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem uscalar_size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]

/-- `mul_wide` masks with `LOW_HALF` to take the low 32 bits. -/
theorem and_low_half (x : Std.U64) :
    (x &&& deco_core.fixed.LOW_HALF).val = x.val % 2 ^ 32 := by
  rw [UScalar.val_and, show deco_core.fixed.LOW_HALF.val = 2 ^ 32 - 1 by
    simp [deco_core.fixed.LOW_HALF], Nat.and_two_pow_sub_one_eq_mod]

/-! `i64` wrapping, for results that fit. -/

theorem bmod_small (q : ℕ) (h : q < 2 ^ 63) : Int.bmod (q : ℤ) (2 ^ 64) = q := by
  rw [Int.bmod_def]; split <;> omega

/-- Converting to `i64` and negating, with wrapping, is exact up to `2^63`. -/
theorem bmod_neg (q : ℕ) (h : q ≤ 2 ^ 63) :
    Int.bmod (0 - Int.bmod (q : ℤ) (2 ^ 64)) (2 ^ 64) = -(q : ℤ) := by
  rw [Int.bmod_def (q : ℤ), Int.bmod_def]; split <;> split <;> omega

/-- `mul_wide`: the high and low words of the exact product. -/
@[step]
theorem mul_wide_spec (a b : Std.U64) :
    deco_core.fixed.mul_wide a b ⦃ high low =>
      high.val = a.val * b.val / 2 ^ 64 ∧ low.val = a.val * b.val % 2 ^ 64 ⦄ := by
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  unfold deco_core.fixed.mul_wide
  simp only [core.num.U64.wrapping_mul, core.num.U64.wrapping_add,
    rust_primitives.arithmetic.wrapping_mul_u64, rust_primitives.arithmetic.wrapping_add_u64]
  step*
  obtain ⟨hsum, hlow, hmid, hcross, hhigh⟩ := DecoSpec.mul_wide_exact a.val b.val ha hb
  have hor : i10.val = i8.val + i9.val := by
    have h9 : i9.val < 2 ^ 32 := by
      rw [i9_post, and_low_half]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
    have h8 : i8.val = i8.val / 2 ^ 32 * 2 ^ 32 := by
      rw [i8_post, Nat.shiftLeft_eq, u64_size]; omega
    rw [i10_post, UScalar.val_or, h8, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h9]
  rw [hor]
  simp only [and_low_half, U64.wrapping_mul_val_eq, U64.wrapping_add_val_eq,
    uscalar_size, u64_size,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq] at *
  rw [a0_post, b0_post] at i1_post i9_post
  rw [a1_post, b0_post] at i3_post i5_post
  rw [a0_post, b1_post] at i7_post i8_post
  rw [a1_post, b1_post]
  generalize a.val % 2 ^ 32 * (b.val % 2 ^ 32) = p00 at *
  generalize a.val / 2 ^ 32 * (b.val % 2 ^ 32) = p10 at *
  generalize a.val % 2 ^ 32 * (b.val / 2 ^ 32) = p01 at *
  generalize a.val / 2 ^ 32 * (b.val / 2 ^ 32) = p11 at *
  generalize a.val * b.val = product at *
  clear * - hsum hlow hmid hcross hhigh i1_post i3_post i5_post i7_post i8_post i9_post
  have e1 : i1.val = p00 / 2 ^ 32 := by omega
  have e3 : i3.val = (p10 + p00 / 2 ^ 32) % 2 ^ 32 := by omega
  have e5 : i5.val = (p10 + p00 / 2 ^ 32) / 2 ^ 32 := by omega
  rw [e3] at i7_post i8_post
  rw [e5]
  generalize p10 + p00 / 2 ^ 32 = mid at *
  constructor <;> omega

/-- `mul_fraction` is `DecoSpec.mulFraction`. -/
@[step]
theorem mul_fraction_spec (a b : Std.U64) :
    deco_core.fixed.mul_fraction a b ⦃ r => r.val = DecoSpec.mulFraction a.val b.val ⦄ := by
  unfold deco_core.fixed.mul_fraction DecoSpec.mulFraction
  step*

/-- `i64::unsigned_abs`, as hax models it, is the absolute value, also at
`i64::MIN`. -/
@[step]
theorem unsigned_abs_spec (x : Std.I64) :
    core.num.I64.unsigned_abs x ⦃ r => r.val = x.val.natAbs ⦄ := by
  have hx : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by constructor <;> scalar_tac
  unfold core.num.I64.unsigned_abs
  step*
  · simp only [i2_post, IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq] at *
    scalar_tac
  · simp only [i2_post, IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq] at *
    have : x.val < 0 := by scalar_tac
    omega
  · simp only [IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq]
    have : 0 ≤ x.val := by scalar_tac
    omega

/-- `scale` is `DecoSpec.scaleFx`, also at `i64::MIN`. -/
@[step]
theorem scale_spec (value : Std.I64) (fraction : Std.U64) :
    deco_core.fixed.scale value fraction ⦃ r =>
      r.val = DecoSpec.scaleFx value.val fraction.val ⦄ := by
  have hv : -2 ^ 63 ≤ value.val ∧ value.val < 2 ^ 63 := by constructor <;> scalar_tac
  have hf : fraction.val < 2 ^ 64 := by scalar_tac
  unfold deco_core.fixed.scale DecoSpec.scaleFx
  simp only [core.num.U64.wrapping_add, core.num.I64.wrapping_neg,
    rust_primitives.arithmetic.wrapping_add_u64, rust_primitives.arithmetic.wrapping_sub_i64]
  step*
  all_goals
    -- The rounded product: the high word plus the top bit of the low one.
    have hround := DecoSpec.scale_rounding_bit (value.val.natAbs * fraction.val)
    have hle : (value.val.natAbs * fraction.val + 2 ^ 63) / 2 ^ 64 ≤ value.val.natAbs := by
      have := Nat.mul_le_mul_left value.val.natAbs (Nat.le_sub_one_of_lt hf)
      omega
    rw [i_post] at high_post high_post1
    rw [high_post1, Nat.shiftRight_eq_div_pow] at i1_post
    rw [← high_post, ← i1_post] at hround
    rw [← hround] at hle ⊢
    have hm : magnitude.val = Int.bmod (high.val + i1.val : ℕ) (2 ^ 64) := by
      rw [magnitude_post, UScalar.hcast_val_eq, U64.wrapping_add_val_eq, uscalar_size,
        Nat.mod_eq_of_lt (by omega)]
      simp only [IScalarTy.I64_numBits_eq]
    clear hround
    generalize high.val + i1.val = q at hm hle ⊢
  · have hneg : value.val < 0 := by scalar_tac
    have h0 : (0#i64 : Std.I64).val = 0 := by simp
    rw [I64.wrapping_sub_val_eq, hm, h0, bmod_neg q (by omega),
      Int.sign_eq_neg_one_of_neg hneg]
    omega
  · have hpos : 0 ≤ value.val := by scalar_tac
    rw [hm, bmod_small q (by omega)]
    rcases hpos.eq_or_lt with h | h
    · rw [← h, Int.sign_zero]; omega
    · rw [Int.sign_eq_one_of_pos h, one_mul]

end DecoLink
