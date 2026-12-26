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

@[step]
theorem u64_wrapping_sub_spec (x y : Std.U64) (h : y.val ≤ x.val) :
    core.num.U64.wrapping_sub x y ⦃ r => r.val = x.val - y.val ⦄ := by
  unfold core.num.U64.wrapping_sub rust_primitives.arithmetic.wrapping_sub_u64
  have : x.val < 2 ^ 64 := by scalar_tac
  simp only [WP.spec_ok, U64.wrapping_sub_val_eq]
  rw [uscalar_size]; omega

/-- Looking up an entry of a constant table. -/
@[step]
theorem table_get_spec {n : Std.Usize} (table : Array Std.U64 n) (i : Std.Usize) (h : i.val < n.val) :
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT Std.U64)
      (Array.to_slice table) i ⦃ r =>
        ∃ v, r = .Some v ∧ v.val = (table.val.map (·.val)).getD i.val 0 ⦄ := by
  have hlen : (Array.to_slice table).length = n.val := by simp
  unfold core.slice.Slice.get
  simp only
  unfold core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get
    rust_primitives.slice.slice_length rust_primitives.slice.slice_index
  step*
  refine ⟨_, rfl, ?_⟩
  have hl : i.val < table.val.length := by simpa using h
  rw [t_post1]
  simp [List.getD, List.getElem?_eq_getElem hl]

@[step]
theorem usize_try_from_u64_spec (x : Std.U64) (h : x.val < 2 ^ 32) :
    core.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
      ∃ v : Std.Usize, r = .Ok v ∧ v.val = x.val ⦄ := by
  have hbits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
    simpa using System.Platform.numBits_eq
  have hmax : 2 ^ 32 - 1 ≤ (UScalar.cast .U64 core.num.Usize.MAX).val := by
    rw [UScalar.cast_val_eq]
    simp only [core.num.Usize.MAX]
    rcases System.Platform.numBits_eq with h' | h' <;> simp [Usize.max, Usize.numBits, h']
  unfold core.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  step*
  refine ⟨_, rfl, ?_⟩
  rw [i3_post, UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases hbits with h' | h' <;> rw [h'] <;> omega

@[step]
theorem backward_one_spec (e : Std.Usize) (h : 1 ≤ e.val) :
    core.Usize.Insts.CoreIterRangeStep.backward_checked e 1#usize ⦃ r =>
      ∃ i : Std.Usize, r = .Some i ∧ i.val = e.val - 1 ⦄ := by
  unfold core.Usize.Insts.CoreIterRangeStep.backward_checked
    core.convert.TryFromUTInfallible.Blanket.try_from
  simp only [core.convert.From.Blanket.from]
  unfold core.num.Usize.checked_sub core.num.Usize.overflowing_sub
    rust_primitives.arithmetic.overflowing_sub_usize
  step*
  have h0 : e.val ≠ 0 := by omega
  simp [uoverflowing_sub, h0]
  change (e.bv - 1#System.Platform.numBits).toNat = _
  have hone : (1#System.Platform.numBits).toNat = 1 := by
    rcases System.Platform.numBits_eq with h' | h' <;> simp [h']
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hone]; exact h), hone]
  rfl

/-- One step of `for i in (s..e).rev()`. -/
theorem rev_next (s e : Std.Usize) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator
        core.Usize.Insts.CoreIterRangeStep) { iter := { start := s, «end» := e } } ⦃ o it =>
      (e.val ≤ s.val ∧ o = .None) ∨
      (s.val < e.val ∧ ∃ i : Std.Usize, i.val = e.val - 1 ∧ o = .Some i ∧
        it = { iter := { start := s, «end» := i } }) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator]
  unfold core.IteratorRange.next_back
  simp only [core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd]
  rcases lt_or_ge s.val e.val with h | h
  · have hc : compare s.val e.val = .lt := compare_lt_iff_lt.mpr h
    obtain ⟨o, hb, i, ho, hi⟩ := WP.spec_imp_exists (backward_one_spec e (by omega))
    subst ho
    simp [hc, hb, h, hi]
  · have hc : compare s.val e.val ≠ .lt := fun h' => absurd (compare_lt_iff_lt.mp h') (by omega)
    split <;> simp_all

theorem u64_rmax : U64.rMax = 2 ^ 64 - 1 := by simp [U64.rMax]

theorem u64_max_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  simp [core.num.U64.MAX, U64.rMax]

@[step]
theorem u64_wrapping_add_spec (x y : Std.U64) (h : x.val + y.val < 2 ^ 64) :
    core.num.U64.wrapping_add x y ⦃ r => r.val = x.val + y.val ⦄ := by
  unfold core.num.U64.wrapping_add rust_primitives.arithmetic.wrapping_add_u64
  simp only [WP.spec_ok, U64.wrapping_add_val_eq]
  rw [uscalar_size]; exact Nat.mod_eq_of_lt h

@[step]
theorem u64_wrapping_neg_spec (x : Std.U64) :
    core.num.U64.wrapping_neg x ⦃ r => r.val = (2 ^ 64 - x.val) % 2 ^ 64 ⦄ := by
  unfold core.num.U64.wrapping_neg rust_primitives.arithmetic.wrapping_sub_u64
  simp only [WP.spec_ok, U64.wrapping_sub_val_eq]
  rw [uscalar_size]; simp

theorem u32_try_from_large_spec (x : Std.U64) (h : ¬ x.val < 2 ^ 32) :
    core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r => r = .Err () ⦄ := by
  have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
  unfold core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
  step*

@[step]
theorem u64_overflowing_add_spec (x y : Std.U64) :
    core.num.U64.overflowing_add x y ⦃ r carry =>
      r.val = (x.val + y.val) % 2 ^ 64 ∧ carry.toNat = (x.val + y.val) / 2 ^ 64 ⦄ := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  have hy : y.val < 2 ^ 64 := by scalar_tac
  unfold core.num.U64.overflowing_add rust_primitives.arithmetic.overflowing_add_u64
  have h := UScalar.overflowing_add_eq x y
  have hmax : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  dsimp only at h
  rw [hmax, uscalar_size] at h
  refine WP.spec_ok _ |>.mpr ?_
  change (UScalar.overflowing_add x y).1.val = _ ∧ (UScalar.overflowing_add x y).2.toNat = _
  split at h <;> obtain ⟨h1, h2⟩ := h <;> rw [h2]
  · rw [Bool.toNat_true]; omega
  · rw [Bool.toNat_false]; omega

@[step]
theorem u64_from_bool_spec (b : Bool) :
    core.U64.Insts.CoreConvertFromBool.from b ⦃ r => r.val = b.toNat ⦄ := by
  unfold core.U64.Insts.CoreConvertFromBool.from
  cases b <;> simp

/-! Reading a slice backwards. -/

/-- The values a reversed slice iterator has still to give, last one first. -/
def remaining (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U64)) : List ℕ :=
  List.map (fun x : Std.U64 => x.val) (show Slice Std.U64 from it.iter).val

/-- Bind after a finished step. Used where the slice iterator's type hides
that it is a slice, which stops the simplifier. -/
theorem spec_ok_bind {α β : Type} {x : α} {k : α → RustM β} {Q : β → Prop}
    (h : k x ⦃ Q ⦄) : (do let y ← ok x; k y) ⦃ Q ⦄ :=
  WP.spec_bind (WP.spec_ok x |>.mpr rfl) fun _ hy => hy ▸ h

theorem seq_len_spec {T : Type} (s : rust_primitives.sequence.Seq T) :
    rust_primitives.sequence.seq_len s ⦃ n => n.val = (show Slice T from s).val.length ⦄ := by
  change ok (Slice.len (show Slice T from s)) ⦃ n => n.val = (show Slice T from s).val.length ⦄
  simp

theorem seq_remove_last_spec (s : Slice Std.U64) (i : Std.Usize)
    (h : i.val + 1 = s.val.length) :
    rust_primitives.sequence.seq_remove s i ⦃ r =>
      s.val = (show Slice Std.U64 from r.2).val ++ [r.1] ⦄ := by
  delta rust_primitives.sequence.seq_remove
  simp only
  have hi : i.val < s.val.length := by omega
  have hd : s.val.drop (i.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
  rw [dite_eq_left hi]
  apply WP.spec_ok _ |>.mpr
  change s.val = (Slice.from _ _).val ++ [s.val.get ⟨i.val, hi⟩]
  rw [Slice.from_val, hd, List.append_nil, List.get_eq_getElem, List.take_append_getElem hi,
    List.take_of_length_le (by omega)]

/-- One step of `for x in slice.iter().rev()`. -/
theorem slice_rev_next (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U64)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Std.U64)
      it ⦃ r =>
      (remaining it = [] ∧ r.1 = .None) ∨
      (∃ x : Std.U64, remaining it = remaining r.2 ++ [x.val] ∧ r.1 = .Some x) ⦄ := by
  obtain ⟨s⟩ := it
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
  step with seq_len_spec as ⟨n, hn⟩
  by_cases h0 : n = 0#usize
  · simp only [h0, ite_true]
    have hnil : (show Slice Std.U64 from s).val = [] :=
      List.length_eq_zero_iff.mp (by rw [← hn, h0]; rfl)
    refine spec_ok_bind (WP.spec_ok _ |>.mpr ?_)
    exact .inl ⟨congrArg (List.map _) hnil, rfl⟩
  · have hpos : n.val ≠ 0 := by scalar_tac
    simp only [h0, ite_false]
    step as ⟨i, hi⟩
    refine WP.spec_bind (seq_remove_last_spec s i (by omega)) fun r hr => ?_
    refine spec_ok_bind (WP.spec_ok _ |>.mpr ?_)
    refine .inr ⟨r.1, ?_, rfl⟩
    exact (congrArg (List.map _) hr).trans (List.map_append ..)

/-! Signed arithmetic, checked shifts and conversions. -/

/-- `i64` wrapping leaves a result that fits alone. -/
theorem bmod_exact (z : ℤ) (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) : Int.bmod z (2 ^ 64) = z := by
  rw [Int.bmod_def]; split <;> omega

theorem i64_size : I64.size = 2 ^ 64 := by simp [I64.size, I64.numBits]

@[step]
theorem i64_wrapping_add_spec (x y : Std.I64) (h1 : -2 ^ 63 ≤ x.val + y.val)
    (h2 : x.val + y.val < 2 ^ 63) :
    core.num.I64.wrapping_add x y ⦃ r => r.val = x.val + y.val ⦄ := by
  unfold core.num.I64.wrapping_add rust_primitives.arithmetic.wrapping_add_i64
  simp only [WP.spec_ok, I64.wrapping_add_val_eq]
  exact bmod_exact _ h1 h2

@[step]
theorem i64_wrapping_sub_spec (x y : Std.I64) (h1 : -2 ^ 63 ≤ x.val - y.val)
    (h2 : x.val - y.val < 2 ^ 63) :
    core.num.I64.wrapping_sub x y ⦃ r => r.val = x.val - y.val ⦄ := by
  unfold core.num.I64.wrapping_sub rust_primitives.arithmetic.wrapping_sub_i64
  simp only [WP.spec_ok, I64.wrapping_sub_val_eq]
  exact bmod_exact _ h1 h2

@[step]
theorem i64_from_u32_spec (x : Std.U32) :
    core.I64.Insts.CoreConvertFromU32.from x ⦃ r => r.val = x.val ⦄ := by
  have : x.val < 2 ^ 32 := by scalar_tac
  unfold core.I64.Insts.CoreConvertFromU32.from
  simp only [WP.spec_ok, UScalar.hcast_val_eq]
  exact bmod_small x.val (by omega)

/-- Modelled in `Assumptions/FunsExternal.lean`. -/
@[step]
theorem checked_shl_spec (x : Std.U64) (s : Std.U32) :
    core.num.U64.checked_shl x s ⦃ r =>
      (s.val < 64 ∧ ∃ v : Std.U64, r = .Some v ∧ v.val = x.val * 2 ^ s.val % 2 ^ 64) ∨
        (64 ≤ s.val ∧ r = .None) ⦄ := by
  unfold core.num.U64.checked_shl
  by_cases h : s.val < 64
  · have h' : s < 64#u32 := by scalar_tac
    simp only [h', ite_true]
    step as ⟨r, hr⟩
    exact .inl ⟨h, r, rfl, by rw [hr, Nat.shiftLeft_eq, u64_size]⟩
  · have h' : ¬ s < 64#u32 := by scalar_tac
    simp only [h', ite_false, WP.spec_ok]
    exact .inr ⟨by omega, trivial⟩

/-- Modelled in `Assumptions/FunsExternal.lean`. -/
@[step]
theorem checked_shr_spec (x : Std.U64) (s : Std.U32) :
    core.num.U64.checked_shr x s ⦃ r =>
      (s.val < 64 ∧ ∃ v : Std.U64, r = .Some v ∧ v.val = x.val / 2 ^ s.val) ∨
        (64 ≤ s.val ∧ r = .None) ⦄ := by
  unfold core.num.U64.checked_shr
  by_cases h : s.val < 64
  · have h' : s < 64#u32 := by scalar_tac
    simp only [h', ite_true]
    step as ⟨r, hr⟩
    exact .inl ⟨h, r, rfl, by rw [hr, Nat.shiftRight_eq_div_pow]⟩
  · have h' : ¬ s < 64#u32 := by scalar_tac
    simp only [h', ite_false, WP.spec_ok]
    exact .inr ⟨by omega, trivial⟩

@[step]
theorem u32_try_from_i64_spec (x : Std.I64) :
    core.U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from x ⦃ r =>
      (0 ≤ x.val ∧ x.val < 2 ^ 32 ∧ ∃ v : Std.U32, r = .Ok v ∧ (v.val : ℤ) = x.val) ∨
        ((x.val < 0 ∨ 2 ^ 32 ≤ x.val) ∧ r = .Err ()) ⦄ := by
  have hx : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by constructor <;> scalar_tac
  unfold core.U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from
  by_cases h0 : x.val < 0
  · have h0' : x < 0#i64 := by scalar_tac
    simp only [h0', ite_true, WP.spec_ok]
    exact .inr ⟨.inl h0, trivial⟩
  · have h0' : ¬ x < 0#i64 := by scalar_tac
    simp only [h0', ite_false]
    step as ⟨wide, hwide⟩
    step as ⟨top, htop⟩
    have hwide' : wide.val = x.val.toNat := by
      rw [hwide, IScalar.hcast_val_eq, UScalarTy.U128_numBits_eq,
        Int.emod_eq_of_lt (by omega) (by omega)]
    have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
    have htop' : top.val = 2 ^ 32 - 1 := by
      rw [htop, UScalar.cast_val_eq, hmax, UScalarTy.U128_numBits_eq]; decide
    by_cases hbig : wide > top
    · simp only [hbig, ite_true, WP.spec_ok]
      rw [gt_iff_lt, UScalar.lt_equiv] at hbig
      exact .inr ⟨.inr (by omega), trivial⟩
    · simp only [hbig, ite_false]
      rw [gt_iff_lt, UScalar.lt_equiv] at hbig
      step as ⟨v, hv⟩
      refine .inl ⟨by omega, by omega, v, rfl, ?_⟩
      rw [hv, IScalar.hcast_val_eq, UScalarTy.U32_numBits_eq,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega

@[step]
theorem i64_try_from_usize_spec (x : Std.Usize) (h : x.val < 2 ^ 31) :
    core.I64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x ⦃ r =>
      ∃ v : Std.I64, r = .Ok v ∧ v.val = x.val ⦄ := by
  unfold core.I64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
  step as ⟨top, htop⟩
  have hle : 2 ^ 31 ≤ top.val := by
    rw [htop, IScalar.hcast_val_eq]
    have : core.num.I64.MAX.val = 2 ^ 63 - 1 := by simp [core.num.I64.MAX, I64.rMax]
    rw [this]
    rcases System.Platform.numBits_eq with h' | h' <;>
      simp only [UScalarTy.Usize_numBits_eq, h'] <;> decide
  have hgt : ¬ x > top := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
  simp only [hgt, ite_false]
  step as ⟨v, hv⟩
  refine ⟨v, rfl, ?_⟩
  rw [hv, UScalar.hcast_val_eq]
  exact bmod_small x.val (by omega)

@[step]
theorem backward_one_u32_spec (e : Std.U32) (h : 1 ≤ e.val) :
    core.U32.Insts.CoreIterRangeStep.backward_checked e 1#usize ⦃ r =>
      ∃ i : Std.U32, r = .Some i ∧ i.val = e.val - 1 ⦄ := by
  unfold core.U32.Insts.CoreIterRangeStep.backward_checked
  have hone : core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 1#usize ⦃ r =>
      r = .Ok 1#u32 ⦄ := by
    unfold core.U32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
    have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
    step as ⟨top, htop⟩
    have hgt : ¬ 1#usize > top := by
      rw [gt_iff_lt, UScalar.lt_equiv, htop, UScalar.cast_val_eq, hmax]
      rcases System.Platform.numBits_eq with h' | h' <;>
        simp only [UScalarTy.Usize_numBits_eq, h'] <;> simp
    simp only [hgt, ite_false]
    step as ⟨low, hlow⟩
    have hlt : ¬ 1#usize < low := by
      rw [UScalar.lt_equiv, hlow, UScalar.cast_val_eq]
      simp [core.num.U32.MIN]
    simp only [hlt, ite_false]
    step as ⟨v, hv⟩
    refine congrArg _ (UScalar.eq_of_val_eq ?_)
    rw [hv, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
    simp
  step with hone as ⟨r, hr⟩
  subst hr
  simp only
  unfold core.num.U32.checked_sub core.num.U32.overflowing_sub
    rust_primitives.arithmetic.overflowing_sub_u32
  have h0 : e.val ≠ 0 := by omega
  simp [uoverflowing_sub, h0]
  change (e.bv - 1#32).toNat = _
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]
  rfl

/-- One step of `for i in (s..e).rev()`, on `u32`. -/
theorem rev_next_u32 (s e : Std.U32) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator
        core.U32.Insts.CoreIterRangeStep) { iter := { start := s, «end» := e } } ⦃ o it =>
      (e.val ≤ s.val ∧ o = .None) ∨
      (s.val < e.val ∧ ∃ i : Std.U32, i.val = e.val - 1 ∧ o = .Some i ∧
        it = { iter := { start := s, «end» := i } }) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator]
  unfold core.IteratorRange.next_back
  simp only [core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd]
  rcases lt_or_ge s.val e.val with h | h
  · have hc : compare s.val e.val = .lt := compare_lt_iff_lt.mpr h
    obtain ⟨o, hb, i, ho, hi⟩ := WP.spec_imp_exists (backward_one_u32_spec e (by omega))
    subst ho
    simp [hc, hb, h, hi]
  · have hc : compare s.val e.val ≠ .lt := fun h' => absurd (compare_lt_iff_lt.mp h') (by omega)
    split <;> simp_all

theorem i64_saturating (z : ℤ) (h1 : -2 ^ 63 ≤ z) (h2 : z < 2 ^ 63) :
    (⟨BitVec.ofInt _ (max (IScalar.min .I64) (min (IScalar.max .I64) z))⟩ : Std.I64).val = z := by
  have hmin : IScalar.min .I64 = -2 ^ 63 := by simp [I64.min, I64.numBits]
  have hmax : IScalar.max .I64 = 2 ^ 63 - 1 := by simp [I64.max, I64.numBits]
  rw [hmin, hmax, min_eq_right (by omega), max_eq_right (by omega)]
  change (BitVec.ofInt 64 z).toInt = z
  rw [BitVec.toInt_ofInt]
  exact bmod_exact z h1 h2

@[step]
theorem i64_saturating_add_spec (x y : Std.I64) (h1 : -2 ^ 63 ≤ x.val + y.val)
    (h2 : x.val + y.val < 2 ^ 63) :
    core.num.I64.saturating_add x y ⦃ r => r.val = x.val + y.val ⦄ := by
  unfold core.num.I64.saturating_add rust_primitives.arithmetic.saturating_add_i64
  exact WP.spec_ok _ |>.mpr (i64_saturating _ h1 h2)

@[step]
theorem i64_saturating_sub_spec (x y : Std.I64) (h1 : -2 ^ 63 ≤ x.val - y.val)
    (h2 : x.val - y.val < 2 ^ 63) :
    core.num.I64.saturating_sub x y ⦃ r => r.val = x.val - y.val ⦄ := by
  unfold core.num.I64.saturating_sub rust_primitives.arithmetic.saturating_sub_i64
  exact WP.spec_ok _ |>.mpr (i64_saturating _ h1 h2)

@[step]
theorem i64_saturating_mul_spec (x y : Std.I64) (h1 : -2 ^ 63 ≤ x.val * y.val)
    (h2 : x.val * y.val < 2 ^ 63) :
    core.num.I64.saturating_mul x y ⦃ r => r.val = x.val * y.val ⦄ := by
  unfold core.num.I64.saturating_mul rust_primitives.arithmetic.saturating_mul_i64
  exact WP.spec_ok _ |>.mpr (i64_saturating _ h1 h2)

@[step]
theorem i64_wrapping_mul_spec (x y : Std.I64) (h1 : -2 ^ 63 ≤ x.val * y.val)
    (h2 : x.val * y.val < 2 ^ 63) :
    core.num.I64.wrapping_mul x y ⦃ r => r.val = x.val * y.val ⦄ := by
  unfold core.num.I64.wrapping_mul rust_primitives.arithmetic.wrapping_mul_i64
  simp only [WP.spec_ok, I64.wrapping_mul_val_eq]
  exact bmod_exact _ h1 h2

/-- Division of numbers that are not negative. -/
@[step]
theorem i64_checked_div_spec (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    core.num.I64.checked_div x y ⦃ r => ∃ q : Std.I64, r = .Some q ∧ q.val = x.val / y.val ⦄ := by
  unfold core.num.I64.checked_div
  have h0 : ¬ y = 0#i64 := by scalar_tac
  have hmin : ¬ x = core.num.I64.MIN := by
    intro h; rw [h] at hx; revert hx; simp [core.num.I64.MIN, I64.rMin]
  simp only [h0, hmin, ite_false]
  step as ⟨q, hq⟩
  refine ⟨q, rfl, ?_⟩
  rw [hq, Int.tdiv_eq_ediv_of_nonneg hx]

@[step]
theorem i64_checked_rem_spec (x y : Std.I64) (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    core.num.I64.checked_rem x y ⦃ r => ∃ q : Std.I64, r = .Some q ∧ q.val = x.val % y.val ⦄ := by
  unfold core.num.I64.checked_rem
  have h0 : ¬ y = 0#i64 := by scalar_tac
  have hmin : ¬ x = core.num.I64.MIN := by
    intro h; rw [h] at hx; revert hx; simp [core.num.I64.MIN, I64.rMin]
  simp only [h0, hmin, ite_false]
  step as ⟨q, hq⟩
  refine ⟨q, rfl, ?_⟩
  rw [hq, Int.tmod_eq_emod_of_nonneg hx]

open scoped Std.Do in
/-- One step of `for i in s..e`. -/
theorem range_next (s e : Std.Usize) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.Usize.Insts.CoreIterRangeStep { start := s, «end» := e } ⦃ o it =>
      (e.val ≤ s.val ∧ o = none) ∨
      (s.val < e.val ∧ ∃ n : Std.Usize, n.val = s.val + 1 ∧ o = some s ∧
        it = { start := n, «end» := e }) ⦄ := by
  have h := core.Usize.Insts.CoreIterRangeStep.next_spec
    (Q := Std.Do.PostCond.noThrow fun r => ⌜(e.val ≤ s.val ∧ r.1 = none) ∨
      (s.val < e.val ∧ ∃ n : Std.Usize, n.val = s.val + 1 ∧ r.1 = some s ∧
        r.2 = { start := n, «end» := e })⌝) { start := s, «end» := e }
    (fun hlt n hn => .inr ⟨hlt, n, hn, rfl, rfl⟩) (fun hge => .inl ⟨hge, rfl⟩)
  obtain ⟨r, hr, hp⟩ := triple_iff_exists_ok.1 h
  change core.IteratorRange.next _ _ ⦃ _ ⦄
  rw [hr]
  exact WP.spec_ok _ |>.mpr hp

@[step]
theorem u32_wrapping_mul_spec (x y : Std.U32) (h : x.val * y.val < 2 ^ 32) :
    core.num.U32.wrapping_mul x y ⦃ r => r.val = x.val * y.val ⦄ := by
  unfold core.num.U32.wrapping_mul rust_primitives.arithmetic.wrapping_mul_u32
  have h32 : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
  simp only [WP.spec_ok, U32.wrapping_mul_val_eq, h32]
  exact Nat.mod_eq_of_lt h

theorem usize_wrapping_add_spec (x y : Std.Usize) (h : x.val + y.val < 2 ^ 32) :
    core.num.Usize.wrapping_add x y ⦃ r => r.val = x.val + y.val ⦄ := by
  unfold core.num.Usize.wrapping_add rust_primitives.arithmetic.wrapping_add_usize
  have hsize : 2 ^ 32 ≤ UScalar.size .Usize := by
    rw [show UScalar.size .Usize = 2 ^ System.Platform.numBits by
      simp [Usize.size_def, Usize.numBits]]
    exact Nat.pow_le_pow_right (by norm_num)
      (by rcases System.Platform.numBits_eq with h' | h' <;> omega)
  simp only [WP.spec_ok, Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

open scoped Std.Do in
/-- `[x; 16]` returns. What it holds does not matter where every entry is
written later. -/
theorem repeat_returns {α : Type} (inst : core.clone.Clone α) (x : α)
    (h : ∀ y, inst.clone y = ok y) :
    core.array.repeat 16#usize inst x ⦃ _ => True ⦄ := by
  have h' := core.array.repeat_spec 16#usize inst
    (fun y => triple_iff_exists_ok.2 ⟨y, h y, rfl⟩) x
  obtain ⟨r, hr, -⟩ := triple_iff_exists_ok.1 h'
  rw [hr]; exact WP.spec_ok _ |>.mpr trivial

/-- One compartment's entry of a per-compartment array. -/
def entryAt {α : Type} (a : Array α 16#usize) (i : Fin 16) : α :=
  a.val[i.val]'(by have := a.property; have := i.isLt; simp at *)

theorem index_entry_spec {α : Type} (a : Array α 16#usize) (i : Std.Usize) (h : i.val < 16) :
    Array.index_usize a i ⦃ r => r = entryAt a ⟨i.val, h⟩ ⦄ := by
  have hl : a.val.length = 16 := by simp
  step as ⟨r, hlt, hr⟩
  exact hr

theorem update_entry_spec {α : Type} (a : Array α 16#usize) (i : Std.Usize) (x : α)
    (h : i.val < 16) :
    Array.update a i x ⦃ r =>
      ∀ j : Fin 16, entryAt r j = if j.val = i.val then x else entryAt a j ⦄ := by
  have hl : a.val.length = 16 := by simp
  step as ⟨r, hr⟩
  rename_i j
  unfold entryAt
  subst hr
  simp only [Array.set_val_eq, List.getElem_set]
  simp [eq_comm]

@[step]
theorem u32_saturating_add_spec (x y : Std.U32) :
    core.num.U32.saturating_add x y ⦃ r => r.val = min (x.val + y.val) (2 ^ 32 - 1) ⦄ := by
  unfold core.num.U32.saturating_add rust_primitives.arithmetic.saturating_add_u32
  have hmax : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  simp only [WP.spec_ok, UScalar.saturating_add, hmax]
  change (BitVec.ofNat 32 (min (2 ^ 32 - 1) (x.val + y.val))).toNat = _
  rw [BitVec.toNat_ofNat, min_comm]
  exact Nat.mod_eq_of_lt (by omega)

@[step]
theorem u32_wrapping_add_spec (x y : Std.U32) (h : x.val + y.val < 2 ^ 32) :
    core.num.U32.wrapping_add x y ⦃ r => r.val = x.val + y.val ⦄ := by
  unfold core.num.U32.wrapping_add rust_primitives.arithmetic.wrapping_add_u32
  have h32 : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
  simp only [WP.spec_ok, U32.wrapping_add_val_eq, h32]
  exact Nat.mod_eq_of_lt h

@[step]
theorem u64_wrapping_mul_spec (x y : Std.U64) (h : x.val * y.val < 2 ^ 64) :
    core.num.U64.wrapping_mul x y ⦃ r => r.val = x.val * y.val ⦄ := by
  unfold core.num.U64.wrapping_mul rust_primitives.arithmetic.wrapping_mul_u64
  simp only [WP.spec_ok, U64.wrapping_mul_val_eq, uscalar_size]
  exact Nat.mod_eq_of_lt h

@[step]
theorem u32_max_spec (x y : Std.U32) :
    core.U32.Insts.CoreCmpOrd.max x y ⦃ r => r.val = max x.val y.val ⦄ := by
  unfold core.cmp.Ord.max core.cmp.Ord.max.default core.U32.Insts.CoreCmpOrd
  simp only [core.mkUOrd]
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h.le]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, h.le]

@[step]
theorem u32_min_spec (x y : Std.U32) :
    core.U32.Insts.CoreCmpOrd.min x y ⦃ r => r.val = min x.val y.val ⦄ := by
  unfold core.cmp.Ord.min core.cmp.Ord.min.default core.U32.Insts.CoreCmpOrd
  simp only [core.mkUOrd]
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h.le]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, h.le]

@[step]
theorem i64_min_spec (x y : Std.I64) :
    core.I64.Insts.CoreCmpOrd.min x y ⦃ r => r.val = min x.val y.val ⦄ := by
  unfold core.cmp.Ord.min core.cmp.Ord.min.default core.I64.Insts.CoreCmpOrd
  simp only [core.mkIOrd]
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h.le]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, h.le]

@[step]
theorem u32_leading_zeros_spec (x : Std.U32) :
    core.num.U32.leading_zeros x ⦃ r => r.val = 32 - Nat.size x.val ⦄ := by
  unfold core.num.U32.leading_zeros rust_primitives.arithmetic.leading_zeros_u32
  have hsize : Nat.size x.val ≤ 32 := Nat.size_le.mpr (by scalar_tac)
  have hz : BitVec.leadingZeros x.bv = 32 - Nat.size x.val := by
    unfold BitVec.leadingZeros
    have hx : x.bv.toNat = x.val := rfl
    split
    · rename_i h
      rw [← hx, h]; simp
    · rename_i h
      have h0 : x.val ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by rw [hx, h']; rfl))
      rw [size_eq_log _ h0, hx]; omega
  simp only [WP.spec_ok, Aeneas.Std.core.num.U32.leading_zeros, hz, UScalar.val]
  exact Nat.mod_eq_of_lt (by simp; omega)

open scoped Std.Do in
/-- One step of `for _ in s..e` over `u32`. -/
theorem range_next_u32 (s e : Std.U32) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.U32.Insts.CoreIterRangeStep { start := s, «end» := e } ⦃ o it =>
      (e.val ≤ s.val ∧ o = none) ∨
      (s.val < e.val ∧ ∃ n : Std.U32, n.val = s.val + 1 ∧ o = some s ∧
        it = { start := n, «end» := e }) ⦄ := by
  have h := core.U32.Insts.CoreIterRangeStep.next_spec
    (Q := Std.Do.PostCond.noThrow fun r => ⌜(e.val ≤ s.val ∧ r.1 = none) ∨
      (s.val < e.val ∧ ∃ n : Std.U32, n.val = s.val + 1 ∧ r.1 = some s ∧
        r.2 = { start := n, «end» := e })⌝) { start := s, «end» := e }
    (fun hlt n hn => .inr ⟨hlt, n, hn, rfl, rfl⟩) (fun hge => .inl ⟨hge, rfl⟩)
  obtain ⟨r, hr, hp⟩ := triple_iff_exists_ok.1 h
  change core.IteratorRange.next _ _ ⦃ _ ⦄
  rw [hr]
  exact WP.spec_ok _ |>.mpr hp

theorem i64_clamped (z : ℤ) :
    (⟨BitVec.ofInt _ (max (IScalar.min .I64) (min (IScalar.max .I64) z))⟩ : Std.I64).val =
      max (-2 ^ 63) (min (2 ^ 63 - 1) z) := by
  have hmin : IScalar.min .I64 = -2 ^ 63 := by simp [I64.min, I64.numBits]
  have hmax : IScalar.max .I64 = 2 ^ 63 - 1 := by simp [I64.max, I64.numBits]
  rw [hmin, hmax]
  change (BitVec.ofInt 64 _).toInt = _
  rw [BitVec.toInt_ofInt]
  exact bmod_exact _ (by omega) (by omega)

/-- `saturating_add` of something that is not negative stops at the top. -/
theorem i64_saturating_add_top_spec (x y : Std.I64) (h : 0 ≤ y.val) :
    core.num.I64.saturating_add x y ⦃ r => r.val = min (x.val + y.val) (2 ^ 63 - 1) ⦄ := by
  have hx : -2 ^ 63 ≤ x.val := by scalar_tac
  unfold core.num.I64.saturating_add rust_primitives.arithmetic.saturating_add_i64
  refine WP.spec_ok _ |>.mpr ((i64_clamped _).trans ?_)
  omega

/-- `saturating_mul` of numbers that are not negative stops at the top. -/
theorem i64_saturating_mul_top_spec (x y : Std.I64) (h : 0 ≤ x.val * y.val) :
    core.num.I64.saturating_mul x y ⦃ r => r.val = min (x.val * y.val) (2 ^ 63 - 1) ⦄ := by
  unfold core.num.I64.saturating_mul rust_primitives.arithmetic.saturating_mul_i64
  refine WP.spec_ok _ |>.mpr ((i64_clamped _).trans ?_)
  omega

@[step]
theorem u64_saturating_mul_spec (x y : Std.U64) (h : x.val * y.val < 2 ^ 64) :
    core.num.U64.saturating_mul x y ⦃ r => r.val = x.val * y.val ⦄ := by
  unfold core.num.U64.saturating_mul rust_primitives.arithmetic.saturating_mul_u64
  have hmax : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  refine WP.spec_ok _ |>.mpr ?_
  change (BitVec.ofNat 64 (min (UScalar.max .U64) (x.val * y.val))).toNat = _
  rw [BitVec.toNat_ofNat, hmax, min_eq_right (by omega)]
  exact Nat.mod_eq_of_lt h

@[step]
theorem u64_saturating_add_spec (x y : Std.U64) (h : x.val + y.val < 2 ^ 64) :
    core.num.U64.saturating_add x y ⦃ r => r.val = x.val + y.val ⦄ := by
  unfold core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  have hmax : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  simp only [WP.spec_ok, UScalar.saturating_add, hmax]
  change (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat, min_eq_right (by omega)]
  exact Nat.mod_eq_of_lt h

@[step]
theorem usize_saturating_sub_one_spec (x : Std.Usize) :
    core.num.Usize.saturating_sub x 1#usize ⦃ r => r.val = x.val - 1 ⦄ := by
  unfold core.num.Usize.saturating_sub rust_primitives.arithmetic.saturating_sub_usize
  have hx : x.val < 2 ^ System.Platform.numBits := x.bv.isLt
  simp only [WP.spec_ok, UScalar.saturating_sub]
  change (BitVec.ofNat System.Platform.numBits _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.zero_max, Nat.mod_eq_of_lt (by simp; omega)]
  simp

@[step]
theorem slice_get_spec {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) s i ⦃ r =>
      r = s.val[i.val]? ⦄ := by
  simp only [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index]
  refine spec_ok_bind ?_
  by_cases h : i.val < s.val.length
  · have h' : i < Slice.len s := by rw [UScalar.lt_equiv]; simpa using h
    simp only [h', ite_true]
    step as ⟨v, hv1, hv⟩
    rw [hv, List.getElem?_eq_getElem h]
  · have h' : ¬ i < Slice.len s := by rw [UScalar.lt_equiv]; simpa using h
    simp only [h', ite_false, WP.spec_ok]
    exact (List.getElem?_eq_none (by omega)).symm

@[step]
theorem slice_first_spec {T : Type} (s : Slice T) (h : 0 < s.val.length) :
    core.slice.Slice.first s ⦃ r => r = s.val[0]? ⦄ := by
  unfold core.slice.Slice.first core.slice.Slice.is_empty core.slice.Slice.len
  simp only [rust_primitives.slice.slice_length, rust_primitives.slice.slice_index, bind_ok]
  have h0 : ¬ Slice.len s = 0#usize := by
    intro h'; have := congrArg UScalar.val h'; simp at this; simp [this] at h
  simp only [h0, decide_false, Bool.false_eq_true, ite_false]
  step as ⟨v, hv1, hv⟩
  rw [hv, List.getElem?_eq_getElem h]

@[step]
theorem slice_last_spec {T : Type} (s : Slice T) (h : 0 < s.val.length) :
    core.slice.Slice.last s ⦃ r => r = s.val[s.val.length - 1]? ⦄ := by
  unfold core.slice.Slice.last core.slice.Slice.is_empty core.slice.Slice.len
  simp only [rust_primitives.slice.slice_length, rust_primitives.slice.slice_index, bind_ok]
  have h0 : ¬ Slice.len s = 0#usize := by
    intro h'; have := congrArg UScalar.val h'; simp at this; simp [this] at h
  simp only [h0, decide_false, Bool.false_eq_true, ite_false]
  have hl : (Slice.len s).val = s.val.length := by simp
  step as ⟨i, hi⟩
  step as ⟨v, hv1, hv⟩
  rw [hv, List.getElem?_eq_getElem (by omega)]
  congr 2


theorem result_branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry_traitTry.branch (.Ok x : core.result.Result T E) =
      ok (.Continue x) := rfl

theorem result_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem result_from_residual {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual T
      (core.convert.From.Blanket E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

open scoped Std.Do in
/-- One step of `for i in s..e` over `i64`. -/
theorem range_next_i64 (s e : Std.I64) :
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
      core.I64.Insts.CoreIterRangeStep { start := s, «end» := e } ⦃ o it =>
      (e.val ≤ s.val ∧ o = none) ∨
      (s.val < e.val ∧ ∃ n : Std.I64, n.val = s.val + 1 ∧ o = some s ∧
        it = { start := n, «end» := e }) ⦄ := by
  have h := core.I64.Insts.CoreIterRangeStep.next_spec
    (Q := Std.Do.PostCond.noThrow fun r => ⌜(e.val ≤ s.val ∧ r.1 = none) ∨
      (s.val < e.val ∧ ∃ n : Std.I64, n.val = s.val + 1 ∧ r.1 = some s ∧
        r.2 = { start := n, «end» := e })⌝) { start := s, «end» := e }
    (fun hlt n hn => .inr ⟨hlt, n, hn, rfl, rfl⟩) (fun hge => .inl ⟨hge, rfl⟩)
  obtain ⟨r, hr, hp⟩ := triple_iff_exists_ok.1 h
  change core.IteratorRange.next _ _ ⦃ _ ⦄
  rw [hr]
  exact WP.spec_ok _ |>.mpr hp

/-- Division by a positive number drops the remainder toward zero. -/
theorem i64_checked_div_trunc_spec (x y : Std.I64) (hy : 0 < y.val) :
    core.num.I64.checked_div x y ⦃ r =>
      ∃ q : Std.I64, r = .Some q ∧ q.val = x.val.tdiv y.val ⦄ := by
  unfold core.num.I64.checked_div
  have h0 : ¬ y = 0#i64 := by scalar_tac
  have h1 : ¬ y = (-1)#i64 := by scalar_tac
  simp only [h0, h1, ite_false, ite_self]
  step as ⟨q, hq⟩
  exact ⟨q, rfl, hq⟩


theorem i64_max_val : core.num.I64.MAX.val = 2 ^ 63 - 1 := by simp [core.num.I64.MAX, I64.rMax]


theorem i64_saturating_abs_spec (x : Std.I64) (h : -2 ^ 63 < x.val) :
    core.num.I64.saturating_abs x ⦃ r => r.val = |x.val| ⦄ := by
  have hx : x.val < 2 ^ 63 := by scalar_tac
  unfold core.num.I64.saturating_abs
  by_cases h0 : x.val < 0
  · have h0' : x < 0#i64 := by scalar_tac
    simp only [h0', ite_true]
    step as ⟨r, hr⟩
    rw [hr, abs_of_neg h0]; ring
  · have h0' : ¬ x < 0#i64 := by scalar_tac
    simp only [h0', ite_false, WP.spec_ok]
    rw [abs_of_nonneg (by omega)]

theorem u32_clamp_spec (x lo hi : Std.U32) (h : lo.val ≤ hi.val) :
    core.U32.Insts.CoreCmpOrd.clamp x lo hi ⦃ r => r.val = min (max x.val lo.val) hi.val ⦄ := by
  unfold core.cmp.Ord.clamp
  have hc : core.U32.Insts.CoreCmpOrd.cmp lo hi ⦃ c => c ≠ .Greater ⦄ := by
    simp only [core.U32.Insts.CoreCmpOrd, core.mkUOrd, WP.spec_ok]
    rcases h.lt_or_eq with h | h
    · simp [compare_lt_iff_lt.mpr h]
    · simp [h]
  step with hc as ⟨c, hc'⟩
  cases c
  · step with u32_max_spec as ⟨y, hy⟩; step with u32_min_spec as ⟨r, hr⟩; rw [hr, hy]
  · step with u32_max_spec as ⟨y, hy⟩; step with u32_min_spec as ⟨r, hr⟩; rw [hr, hy]
  · exact absurd rfl hc'

theorem u32_le_eq (x y : Std.U32) :
    core.U32.Insts.CoreCmpPartialOrdU32.le x y = ok (decide (x.val ≤ y.val)) := by
  simp only [core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd]
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h.le]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, not_le.mpr h]

/-- What an array's `into_iter` has still to give. -/
def pending {T : Type} {N : Std.Usize} (it : core.array.iter.IntoIter T N) : List T :=
  (show Slice T from it).val

theorem into_iter_spec {T : Type} {N : Std.Usize} (a : Array T N) :
    core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter a ⦃ it =>
      pending it = a.val ⦄ := by
  unfold core.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    rust_primitives.sequence.seq_from_array
  refine spec_ok_bind (WP.spec_ok _ |>.mpr ?_)
  change (Array.to_slice a).val = a.val
  simp

theorem seq_remove_first_spec {T : Type} (s : Slice T) (x : T) (rest : List T)
    (h : s.val = x :: rest) :
    rust_primitives.sequence.seq_remove s 0#usize ⦃ r =>
      r.1 = x ∧ (show Slice T from r.2).val = rest ⦄ := by
  delta rust_primitives.sequence.seq_remove
  simp only
  have hi : (0#usize : Std.Usize).val < s.val.length := by rw [h]; simp
  rw [dite_eq_left hi]
  apply WP.spec_ok _ |>.mpr
  refine ⟨?_, ?_⟩
  · simp [h]
  · change (Slice.from _ _).val = rest
    rw [Slice.from_val]; simp [h]

/-- One step of `for x in array`. -/
theorem into_iter_next {T : Type} {N : Std.Usize} (it : core.array.iter.IntoIter T N) :
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next it ⦃ r =>
      (pending it = [] ∧ r.1 = none) ∨
        (∃ x, pending it = x :: pending r.2 ∧ r.1 = some x) ⦄ := by
  unfold core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  step with seq_len_spec as ⟨n, hn⟩
  cases hp : pending it with
  | nil =>
    have h0 : n = 0#usize := by
      apply UScalar.eq_of_val_eq; rw [hn]
      change (pending it).length = _
      rw [hp]; simp
    simp only [h0, ite_true, WP.spec_ok]
    exact .inl ⟨trivial, trivial⟩
  | cons x rest =>
    have h0 : ¬ n = 0#usize := by
      intro h
      have : (pending it).length = 0 := by rw [show (pending it).length = n.val from hn.symm, h]; simp
      rw [hp] at this; simp at this
    simp only [h0, ite_false]
    refine WP.spec_bind (seq_remove_first_spec (show Slice T from it) x rest hp) fun r hr => ?_
    apply WP.spec_ok _ |>.mpr
    exact .inr ⟨x, by rw [← hr.2]; rfl, by rw [hr.1]⟩

/-- What a slice's iterator has still to give. -/
def ahead {T : Type} (it : core.slice.iter.Iter T) : List T := (show Slice T from it).val

theorem slice_iter_spec {T : Type} (s : Slice T) :
    core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter s ⦃ it =>
      ahead it = s.val ⦄ := by
  have h : core.slice.Slice.iter s ⦃ it => ahead it = s.val ⦄ := by
    unfold core.slice.Slice.iter rust_primitives.sequence.seq_from_slice
    refine spec_ok_bind (WP.spec_ok _ |>.mpr ?_)
    rfl
  unfold core.SharedASlice.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
  step with h as ⟨it, hit⟩
  exact hit

/-- One step of `for x in slice`. -/
theorem slice_next {T : Type} (it : core.slice.iter.Iter T) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next it ⦃ o it' =>
      (ahead it = [] ∧ o = none) ∨ (∃ x, ahead it = x :: ahead it' ∧ o = some x) ⦄ := by
  unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next
  step with seq_len_spec as ⟨n, hn⟩
  cases hp : ahead it with
  | nil =>
    have h0 : n = 0#usize := by
      apply UScalar.eq_of_val_eq; rw [hn]
      change (ahead it).length = _
      rw [hp]; simp
    simp only [h0, ite_true, WP.spec_ok]
    exact .inl ⟨by trivial, by trivial⟩
  | cons x rest =>
    have h0 : ¬ n = 0#usize := by
      intro h
      have : (ahead it).length = 0 := by rw [show (ahead it).length = n.val from hn.symm, h]; simp
      rw [hp] at this; simp at this
    simp only [h0, ite_false]
    refine WP.spec_bind (seq_remove_first_spec (show Slice T from it) x rest hp) fun r hr => ?_
    apply WP.spec_ok _ |>.mpr
    exact .inr ⟨x, by rw [← hr.2]; rfl, by rw [hr.1]⟩

theorem usize_from_u8_spec (x : Std.U8) :
    core.Usize.Insts.CoreConvertFromU8.from x ⦃ r => r.val = x.val ⦄ := by
  unfold core.Usize.Insts.CoreConvertFromU8.from
  simp only [WP.spec_ok]
  simp

theorem usize_min_spec (x y : Std.Usize) :
    core.Usize.Insts.CoreCmpOrd.min x y ⦃ r => r.val = min x.val y.val ⦄ := by
  unfold core.cmp.Ord.min core.cmp.Ord.min.default core.Usize.Insts.CoreCmpOrd
  simp only [core.mkUOrd]
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h.le]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, h.le]

/-- The entries in use of a fixed array of three: the first `count`. -/
theorem in_use_spec {T : Type} (a : Array T 3#usize) (count : Std.Usize) (h : count.val ≤ 3) :
    (do
      let s ← core.array.Array.as_slice a
      let o ← core.slice.Slice.get
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T) s
          { «end» := count }
      core.option.Option.unwrap_or_default (core.Shared0Slice.Insts.CoreDefaultDefault T) o) ⦃ r =>
      r.val = a.val.take count.val ⦄ := by
  have hlen : a.val.length = 3 := by simp
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice, bind_ok,
    core.slice.Slice.get,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice]
  have hc : count ≤ Slice.len (Array.to_slice a) := by
    rw [UScalar.le_equiv]; simp [Array.to_slice, hlen]; exact h
  simp only [hc, ite_true]
  have hsub : Slice.subslice (Array.to_slice a) { start := 0#usize, «end» := count } ⦃ r =>
      r.val = a.val.take count.val ⦄ := by
    unfold Slice.subslice
    simp [hlen, h, Array.to_slice, List.slice]
  step with hsub as ⟨r, hr⟩
  unfold core.option.Option.unwrap_or_default
  exact (WP.spec_ok _).mpr hr

theorem option_branch_some {T : Type} (x : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x : core.option.Option T) =
      ok (.Continue x) := rfl

theorem option_branch_none {T : Type} :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (none : core.option.Option T) =
      ok (.Break none) := rfl

theorem option_from_residual {T : Type} :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T none =
      ok none := rfl

theorem inherent_iter_spec {T : Type} (s : Slice T) :
    core.slice.Slice.iter s ⦃ it => ahead it = s.val ⦄ := by
  unfold core.slice.Slice.iter rust_primitives.sequence.seq_from_slice
  refine spec_ok_bind (WP.spec_ok _ |>.mpr ?_)
  rfl

theorem u8_saturating_sub_spec (x y : Std.U8) :
    core.num.U8.saturating_sub x y ⦃ r => r.val = x.val - y.val ⦄ := by
  unfold core.num.U8.saturating_sub rust_primitives.arithmetic.saturating_sub_u8
  simp only [WP.spec_ok]
  have hx : x.val < 2 ^ 8 := by scalar_tac
  simp only [UScalar.saturating_sub]
  change (BitVec.ofNat 8 (max 0 (x.val - y.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

theorem slice_is_empty_spec {T : Type} (s : Slice T) :
    core.slice.Slice.is_empty s ⦃ b => b = decide (s.val = []) ⦄ := by
  unfold core.slice.Slice.is_empty core.slice.Slice.len rust_primitives.slice.slice_length
  simp only [bind_ok, WP.spec_ok, decide_eq_decide]
  constructor
  · intro h
    have : s.val.length = 0 := by
      have := congrArg (·.val) h
      simpa using this
    exact List.eq_nil_of_length_eq_zero this
  · intro h
    apply UScalar.eq_of_val_eq
    simp [h]

end DecoLink
