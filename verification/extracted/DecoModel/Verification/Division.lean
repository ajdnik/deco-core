import DecoModel.Verification.Library

/-! The division kernels of `src/fixed.rs`, linked to `DecoSpec`.

`divide_wide` checks two `debug_assert`s; that it returns shows they hold. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-- `divide_wide` is `DecoSpec.divideWide` of the two words together, also for a
divisor of zero. -/
@[step]
theorem divide_wide_spec (high low : Std.U64) (d : Std.U32) :
    deco_core.fixed.divide_wide high low d ⦃ r =>
      r.val = DecoSpec.divideWide (high.val * 2 ^ 64 + low.val) d.val ⦄ := by
  have hlow : low.val < 2 ^ 64 := by scalar_tac
  have hd32 : d.val < 2 ^ 32 := by scalar_tac
  have hword : (high.val * 2 ^ 64 + low.val) / 2 ^ 64 = high.val := by omega
  unfold deco_core.fixed.divide_wide DecoSpec.divideWide
  rw [hword]
  step*
  · have : d.val ≤ high.val := by scalar_tac
    rw [ite_eq_left this]; simp [core.num.U64.MAX, U64.rMax]
  all_goals
    have hd : high.val < d.val := by scalar_tac
    rw [Nat.shiftLeft_eq, u64_size] at i_post i2_post
    rw [Nat.shiftRight_eq_div_pow] at i1_post
    have hfirst : first.val = high.val * 2 ^ 32 + low.val / 2 ^ 32 := by
      rw [first_post, or_eq_add i i1 32 (by omega) (by omega)]; omega
    rw [← rest_post, hfirst, divisor1_post] at o_post1
    have hrest : rest.val < 2 ^ 32 := by
      have := Nat.mod_lt (high.val * 2 ^ 32 + low.val / 2 ^ 32) (by omega : 0 < d.val)
      omega
    rw [and_low_half] at i3_post
    have hsecond : second.val = rest.val * 2 ^ 32 + low.val % 2 ^ 32 := by
      rw [second_post, or_eq_add i2 i3 32 (by omega) (by omega)]; omega
    rw [← upper_post, hfirst, divisor1_post] at o1_post1
    rw [← lower_post, hsecond, o_post1, divisor1_post] at o2_post1
    obtain ⟨hq, hu, hl⟩ := DecoSpec.divide_wide_exact high.val low.val d.val hlow hd
    rw [← o1_post1] at hu hq
    rw [← o2_post1] at hl hq
  · rw [not_not, UScalar.le_equiv, low_half_val]; omega
  · rw [not_not, UScalar.le_equiv, low_half_val]; omega
  · rw [Nat.shiftLeft_eq, u64_size] at i4_post
    rw [ite_eq_right (by omega), ← hq, or_eq_add i4 lower 32 (by omega) hl]; omega

/-- Shifting a two-word number right, word by word. -/
theorem shift_words (w f s : ℕ) (hs : s ≤ 64) :
    w / 2 ^ s * 2 ^ 64 + (w % 2 ^ s * 2 ^ (64 - s) + f / 2 ^ s) = (w * 2 ^ 64 + f) / 2 ^ s := by
  have h64 : (2 : ℕ) ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← pow_add]; congr 1; omega
  have hw := Nat.div_add_mod w (2 ^ s)
  have : w * 2 ^ 64 + f =
      2 ^ s * (w / 2 ^ s * 2 ^ 64 + w % 2 ^ s * 2 ^ (64 - s)) + f := by
    conv_lhs => rw [← hw]
    rw [h64]; ring
  rw [this, Nat.mul_add_div (by positivity)]; ring

/-- `divide_mixed` is `DecoSpec.divideMixed` of the two words together, also for
a divisor of zero. -/
@[step]
theorem divide_mixed_spec (whole fraction divisor : Std.U64) :
    deco_core.fixed.divide_mixed whole fraction divisor ⦃ r =>
      r.val = DecoSpec.divideMixed (whole.val * 2 ^ 64 + fraction.val) divisor.val ⦄ := by
  have hf : fraction.val < 2 ^ 64 := by scalar_tac
  have hsize : Nat.size divisor.val ≤ 64 := Nat.size_le.mpr (by scalar_tac)
  obtain ⟨hfits, -, -⟩ := DecoSpec.mixedShift_spec divisor.val
  unfold deco_core.fixed.divide_mixed DecoSpec.divideMixed
  step*
  have hs : shift.val = DecoSpec.mixedShift divisor.val := by
    unfold DecoSpec.mixedShift; omega
  have hs32 : shift.val ≤ 32 := by omega
  rw [← hs] at hfits ⊢
  have hwords := shift_words whole.val fraction.val shift.val (by omega)
  -- The bits of the high word that move into the low one.
  have hcarried : (if shift = 0#u32 then ok 0#u64 else do
      let i1 ← core.num.U32.wrapping_sub core.num.U64.BITS shift
      core.num.U64.wrapping_shl whole i1) ⦃ c =>
        c.val = whole.val % 2 ^ shift.val * 2 ^ (64 - shift.val) ⦄ := by
    split
    · rename_i h0
      simp [h0, Nat.mod_one]
    · have : shift.val ≠ 0 := by scalar_tac
      step as ⟨i1, i1_post⟩
      step as ⟨c, hc⟩
      rw [hc, i1_post, show UScalarTy.U64.numBits = 64 from rfl, show (2 : ℕ) ^ 64 = 2 ^ shift.val * 2 ^ (64 - shift.val) by
        rw [← pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
  step with hcarried as ⟨carried, hc⟩
  rw [← Nat.shiftRight_eq_div_pow] at hfits
  step*
  rw [Nat.shiftRight_eq_div_pow] at whole1_post i1_post i2_post
  have hlow : i1.val < 2 ^ (64 - shift.val) := by
    rw [i1_post, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show 64 - shift.val + shift.val = 64 by omega]
    exact hf
  have hfraction : fraction1.val = carried.val + i1.val := by
    rw [fraction1_post, UScalar.val_or, Nat.lor_comm, ← UScalar.val_or]
    exact or_eq_add carried i1 (64 - shift.val) (by rw [hc]; exact Nat.dvd_mul_left _ _) hlow
  rw [r_post, i3_post, r_post1, i2_post, hfraction, hc, i1_post, whole1_post, hwords]

/-- `share` is `DecoSpec.shareFx`. -/
@[step]
theorem share_spec (part whole : Std.U64) :
    deco_core.fixed.share part whole ⦃ r => r.val = DecoSpec.shareFx part.val whole.val ⦄ := by
  unfold deco_core.fixed.share DecoSpec.shareFx
  step*
  · have : whole.val ≤ part.val := by scalar_tac
    rw [ite_eq_left this]; simp [core.num.U64.MAX, U64.rMax]

/-- `portion` is `DecoSpec.portionFx`, for a `Fraction` of at most one, which is
what its constructors make. -/
@[step]
theorem portion_spec (value : Std.I64) (share : deco_core.units.Fraction) (h : share.val ≤ 2 ^ 31) :
    deco_core.fixed.portion value share ⦃ r => r.val = DecoSpec.portionFx value.val share.val ⦄ := by
  unfold deco_core.fixed.portion deco_core.units.Fraction.ONE deco_core.units.Fraction.to_bits
    deco_core.units.Fraction.Insts.CoreCmpPartialEqFraction.eq DecoSpec.portionFx
  have hu : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  step*

/-- `to_share` is `DecoSpec.toShare`. -/
@[step]
theorem to_share_spec (fraction : Std.U64) :
  deco_core.fixed.to_share fraction ⦃ r => r.val = DecoSpec.toShare fraction.val ⦄ := by
  unfold deco_core.fixed.to_share deco_core.units.Fraction.from_bits deco_core.units.Fraction.ONE
  simp only [core.num.U64.wrapping_add, rust_primitives.arithmetic.wrapping_add_u64]
  have hf : fraction.val < 2 ^ 64 := by scalar_tac
  step*
  have h32 : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
  rw [i2_post, r_post1, steps_post, U64.wrapping_add_val_eq, i_post, uscalar_size]
  simp only [Nat.shiftRight_eq_div_pow]
  unfold DecoSpec.toShare
  simp
  omega

/-- `divide_by_share` is `DecoSpec.divideByShare`, held at `i64::MAX`. -/
@[step]
theorem divide_by_share_spec (value : Std.I64) (share : deco_core.units.Fraction) :
    deco_core.fixed.divide_by_share value share ⦃ r =>
      r.val = min (DecoSpec.divideByShare value.val share.val : ℤ) (2 ^ 63 - 1) ⦄ := by
  have hv : -2 ^ 63 ≤ value.val ∧ value.val < 2 ^ 63 := by constructor <;> scalar_tac
  unfold deco_core.fixed.divide_by_share deco_core.units.Fraction.to_bits DecoSpec.divideByShare
  step as ⟨positive, hpositive⟩
  step as ⟨magnitude, hmagnitude⟩
  step as ⟨high, hhigh⟩
  step as ⟨low, hlow⟩
  step as ⟨quotient, hquotient⟩
  step as ⟨converted, hconverted⟩
  have hwords : high.val * 2 ^ 64 + low.val = value.val.toNat * 2 ^ 31 := by
    rw [Nat.shiftRight_eq_div_pow] at hhigh
    rw [Nat.shiftLeft_eq, u64_size] at hlow
    clear hconverted
    omega
  rw [hwords] at hquotient
  rw [← hquotient]
  unfold core.result.Result.unwrap_or
  rcases hconverted with ⟨hfit, v, hv, hval⟩ | ⟨hbig, herr⟩
  · rw [hv]; simp only [WP.spec_ok]; rw [hval]; omega
  · rw [herr]; simp only [WP.spec_ok]
    have : core.num.I64.MAX.val = 2 ^ 63 - 1 := by simp [core.num.I64.MAX, I64.rMax]
    rw [this]; omega

end DecoLink
