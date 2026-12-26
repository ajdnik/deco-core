import DecoModel.Verification.Kernels

/-! The Rust library functions the kernels call, as hax models them: what each
returns, for the inputs the kernels give it. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

theorem low_half_val : deco_core.fixed.LOW_HALF.val = 2 ^ 32 - 1 := by
  simp [deco_core.fixed.LOW_HALF]

/-- Putting two halves together with `|` adds them. -/
theorem or_eq_add (x y : Std.U64) (k : ℕ) (hx : 2 ^ k ∣ x.val) (hy : y.val < 2 ^ k) :
    (x ||| y).val = x.val + y.val := by
  obtain ⟨m, hm⟩ := hx
  rw [UScalar.val_or, hm, mul_comm, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hy]

theorem size_eq_log (n : ℕ) (hn : n ≠ 0) : Nat.size n = Nat.log 2 n + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)
  · exact Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn)

@[step]
theorem u64_from_u32_spec (x : Std.U32) :
    core.U64.Insts.CoreConvertFromU32.from x ⦃ r => r.val = x.val ⦄ := by
  unfold core.U64.Insts.CoreConvertFromU32.from
  simp [UScalar.cast_val_eq]; scalar_tac

@[step]
theorem u32_try_from_u64_spec (x : Std.U64) (h : x.val < 2 ^ 32) :
    core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
      ∃ v : Std.U32, r = .Ok v ∧ v.val = x.val ⦄ := by
  have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
  have hmin : core.num.U32.MIN.val = 0 := by simp [core.num.U32.MIN]
  unfold core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  step*

@[step]
theorem checked_div_spec (x y : Std.U64) (hy : 0 < y.val) :
    core.num.U64.checked_div x y ⦃ r => ∃ q : Std.U64, r = .Some q ∧ q.val = x.val / y.val ⦄ := by
  unfold core.num.U64.checked_div
  have : ¬ y = 0#u64 := by scalar_tac
  simp only [this, ite_false]
  step*

@[step]
theorem checked_rem_spec (x y : Std.U64) (hy : 0 < y.val) :
    core.num.U64.checked_rem x y ⦃ r => ∃ q : Std.U64, r = .Some q ∧ q.val = x.val % y.val ⦄ := by
  unfold core.num.U64.checked_rem
  have : ¬ y = 0#u64 := by scalar_tac
  simp only [this, ite_false]
  step*

@[step]
theorem option_unwrap_or_spec {T : Type} (o : core.option.Option T) (v d : T) (h : o = .Some v) :
    core.option.Option.unwrap_or o d ⦃ r => r = v ⦄ := by
  subst h; simp [core.option.Option.unwrap_or]

@[step]
theorem result_unwrap_or_spec {T E : Type} (o : core.result.Result T E) (v d : T)
    (h : o = .Ok v) : core.result.Result.unwrap_or o d ⦃ r => r = v ⦄ := by
  subst h; simp [core.result.Result.unwrap_or]

@[step]
theorem leading_zeros_spec (x : Std.U64) :
    core.num.U64.leading_zeros x ⦃ r => r.val = 64 - Nat.size x.val ⦄ := by
  unfold core.num.U64.leading_zeros rust_primitives.arithmetic.leading_zeros_u64
  have hsize : Nat.size x.val ≤ 64 := Nat.size_le.mpr (by scalar_tac)
  have hz : BitVec.leadingZeros x.bv = 64 - Nat.size x.val := by
    unfold BitVec.leadingZeros
    have hx : x.bv.toNat = x.val := rfl
    split
    · rename_i h
      rw [← hx, h]; simp
    · rename_i h
      have h0 : x.val ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by rw [hx, h']; rfl))
      rw [size_eq_log _ h0, hx]; omega
  simp only [WP.spec_ok, Aeneas.Std.core.num.U64.leading_zeros, hz, UScalar.val]
  exact Nat.mod_eq_of_lt (by simp; omega)

@[step]
theorem u32_saturating_sub_spec (x y : Std.U32) :
    core.num.U32.saturating_sub x y ⦃ r => r.val = x.val - y.val ⦄ := by
  unfold core.num.U32.saturating_sub rust_primitives.arithmetic.saturating_sub_u32
  simp only [WP.spec_ok]
  have hx : x.val < 2 ^ 32 := by scalar_tac
  simp only [UScalar.saturating_sub]
  change (BitVec.ofNat 32 (max 0 (x.val - y.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

@[step]
theorem u32_wrapping_sub_spec (x y : Std.U32) (h : y.val ≤ x.val) :
    core.num.U32.wrapping_sub x y ⦃ r => r.val = x.val - y.val ⦄ := by
  unfold core.num.U32.wrapping_sub rust_primitives.arithmetic.wrapping_sub_u32
  have : x.val < 2 ^ 32 := by scalar_tac
  simp only [WP.spec_ok, U32.wrapping_sub_val_eq]
  have h32 : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
  rw [h32]; omega

/-- `Ord::max` on `i64`, modelled in `Assumptions/FunsExternal.lean`. -/
@[step]
theorem i64_max_spec (x y : Std.I64) :
    core.I64.Insts.CoreCmpOrd.max x y ⦃ r => r.val = max x.val y.val ⦄ := by
  unfold core.cmp.Ord.max core.cmp.Ord.max.default core.I64.Insts.CoreCmpOrd
  simp only [core.mkIOrd]
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h.le]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, h.le]

@[step]
theorem i64_try_from_u64_spec (x : Std.U64) :
    core.I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
      (x.val < 2 ^ 63 ∧ ∃ v : Std.I64, r = .Ok v ∧ v.val = x.val) ∨
        (2 ^ 63 ≤ x.val ∧ r = .Err ()) ⦄ := by
  have hmax : (IScalar.hcast .U64 core.num.I64.MAX).val = 2 ^ 63 - 1 := by
    rw [IScalar.hcast_val_eq]; simp [core.num.I64.MAX, I64.rMax]
  unfold core.I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  step*
  left
  rename_i h
  rw [gt_iff_lt, UScalar.lt_equiv, i_post, hmax] at h
  refine ⟨by omega, _, rfl, ?_⟩
  rw [i1_post, UScalar.hcast_val_eq]
  exact bmod_small x.val (by omega)

/-- Modelled in `Assumptions/FunsExternal.lean`. -/
@[step]
theorem wrapping_shl_spec (x : Std.U64) (s : Std.U32) (h : s.val < 64) :
    core.num.U64.wrapping_shl x s ⦃ r => r.val = x.val * 2 ^ s.val % 2 ^ 64 ⦄ := by
  unfold core.num.U64.wrapping_shl
  step*

end DecoLink
