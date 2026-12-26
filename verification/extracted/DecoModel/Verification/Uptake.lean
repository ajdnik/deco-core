import DecoModel.Verification.Division
import DecoSpec.FixedUptake
import Mathlib.Tactic.IntervalCases

/-! `HalfTime::uptake` of `src/fixed.rs`, linked to `DecoSpec`. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### The tables -/

theorem inv_factorial_table :
    (deco_core.fixed_tables.INV_FACTORIAL.val.map (·.val)) = DecoSpec.invFactorial := by
  unfold deco_core.fixed_tables.INV_FACTORIAL DecoSpec.invFactorial
  simp [Array.make]

theorem node_uptake_table :
    (deco_core.fixed_tables.NODE_UPTAKE.val.map (·.val)) = DecoSpec.nodeUptake := by
  unfold deco_core.fixed_tables.NODE_UPTAKE DecoSpec.nodeUptake
  simp [Array.make]

theorem ln_2_constant : deco_core.fixed_tables.LN_2.val = DecoSpec.ln2Fx := by
  simp [deco_core.fixed_tables.LN_2, DecoSpec.ln2Fx]

/-! ### The series -/

theorem horner_drop (y n : ℕ) (h : n < 7) :
    DecoSpec.horner y ((DecoSpec.invFactorial.take 7).drop n) =
      DecoSpec.mulFraction y (DecoSpec.invFactorial.getD n 0 -
        DecoSpec.horner y ((DecoSpec.invFactorial.take 7).drop (n + 1))) := by
  interval_cases n <;> rfl

theorem horner_tail_le (y n : ℕ) (hy : y < 2 ^ 64) (h : n < 7) :
    DecoSpec.horner y ((DecoSpec.invFactorial.take 7).drop (n + 1)) ≤
      DecoSpec.invFactorial.getD n 0 := by
  apply DecoSpec.horner_le_head y hy
  have hs := DecoSpec.invFactorial_sorted.sublist
    ((List.drop_sublist n _).trans (List.take_sublist 7 _))
  interval_cases n <;> exact hs

theorem decay_series_loop_spec (y : Std.U64) :
    deco_core.fixed.decay_series_loop { iter := { start := 0#usize, «end» := 7#usize } } y 0#u64 ⦃ r =>
      r.val = DecoSpec.horner y.val (DecoSpec.invFactorial.take 7) ⦄ := by
  have hy : y.val < 2 ^ 64 := by scalar_tac
  unfold deco_core.fixed.decay_series_loop
  -- After the coefficients from `end` up, the tail is their Horner sum.
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 7 ∧
      x.2.val = DecoSpec.horner y.val ((DecoSpec.invFactorial.take 7).drop x.1.iter.end.val))
  · rintro ⟨⟨⟨s, e⟩⟩, tail⟩ ⟨hs, he, htail⟩
    simp only at hs he htail ⊢
    unfold deco_core.fixed.decay_series_loop.body
    step with rev_next as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, i, hi, ho, hit⟩
    · subst ho
      simp only [WP.spec_ok]
      rw [htail, show e.val = 0 by omega]; rfl
    · subst ho hit
      have hdrop := horner_drop y.val i.val (by omega)
      have hle := horner_tail_le y.val i.val hy (by omega)
      rw [show i.val + 1 = e.val by omega, ← htail] at hdrop hle
      simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
        core.option.OptionShared0T.copied]
      step*
      · change i.val < 11; omega
      · rw [inverse_post, o2_post1, inv_factorial_table]; exact hle
      · refine ⟨hs, by omega, ?_, by omega⟩
        rw [hdrop, tail1_post, i1_post, inverse_post, o2_post1, inv_factorial_table]
  · refine ⟨by simp, by simp, ?_⟩
    simp [DecoSpec.invFactorial, DecoSpec.horner]

/-- `decay_series` is `DecoSpec.decaySeries`. -/
@[step]
theorem decay_series_spec (y : Std.U64) :
    deco_core.fixed.decay_series y ⦃ r => r.val = DecoSpec.decaySeries y.val ⦄ := by
  have hy : y.val < 2 ^ 64 := by scalar_tac
  have hle := DecoSpec.mulFraction_le y.val _ (DecoSpec.horner_lt y.val hy 7)
  unfold deco_core.fixed.decay_series DecoSpec.decaySeries
  simp only [core.iter.traits.iterator.Iterator.rev.default, core.iter.adapters.rev.Rev.new]
  step with decay_series_loop_spec as ⟨tail, htail⟩
  step*

/-! ### Uptake -/

theorem mulFraction_lt (a b : ℕ) (ha : 0 < a) (hb : b < 2 ^ 64) :
    DecoSpec.mulFraction a b < a := by
  unfold DecoSpec.mulFraction
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hb ha)

theorem node_uptake_lt (n : ℕ) : DecoSpec.nodeUptake.getD n 0 < 2 ^ 64 := by
  by_cases h : n < 32
  · interval_cases n <;> decide
  · rw [List.getD_eq_default _ _ (by change 32 ≤ n; omega)]; decide

/-- `uptake` is `DecoSpec.uptakeFx`, and its debug assertion never fires. -/
theorem uptake_spec (whole part : Std.U64) :
    deco_core.fixed.uptake whole part ⦃ r => r.val = DecoSpec.uptakeFx whole.val part.val ⦄ := by
  have hpart : part.val < 2 ^ 64 := by scalar_tac
  have hbits : deco_core.fixed.NODE_BITS.val = 5 := by simp [deco_core.fixed.NODE_BITS]
  have h64 : core.num.U64.BITS.val = 64 := by simp [core.num.U64.BITS]
  unfold deco_core.fixed.uptake
  step as ⟨i, hi⟩
  step as ⟨index, hindex⟩
  step as ⟨mask, hmask⟩
  step as ⟨rest, hrest⟩
  replace hindex : index.val = part.val / 2 ^ 59 := by
    rw [hindex, Nat.shiftRight_eq_div_pow, show i.val = 59 by
      rw [hi, hbits]; rfl]
  replace hrest : rest.val = part.val % 2 ^ 59 := by
    rw [hrest, UScalar.val_and, show mask.val = 2 ^ 59 - 1 by
      rw [hmask, hbits]; simp [U64.rMax], Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨r, slot, hr, hslot⟩
  subst hr
  simp only [core.result.Result.ok, core.option.Option.and_then,
    core.option.OptionShared0T.copied,
    deco_core.fixed.uptake.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionShared0U64.call_once,
    core.array.Array.as_slice, rust_primitives.slice.array_as_slice]
  step with table_get_spec as ⟨o, node, ho, hnode⟩
  subst ho
  simp only [core.option.Option.unwrap_or]
  replace hnode : node.val = DecoSpec.nodeUptake.getD (part.val / 2 ^ 59) 0 := by
    rw [hnode, node_uptake_table, hslot, hindex]
  have hnode_lt : node.val < 2 ^ 64 := by scalar_tac
  step as ⟨y, hy⟩
  step as ⟨step, hstep⟩
  replace hstep : step.val =
      DecoSpec.decaySeries (DecoSpec.mulFraction (part.val % 2 ^ 59) DecoSpec.ln2Fx) := by
    rw [hstep, hy, hrest, ln_2_constant]
  have hstep_lt : step.val < 2 ^ 64 := by scalar_tac
  step as ⟨missing, hmissing⟩
  step as ⟨gain, hgain⟩
  -- A node plus its share of what is missing stays below one.
  have hsum : node.val + gain.val < 2 ^ 64 := by
    have := DecoSpec.mulFraction_le missing.val step.val hstep_lt
    rcases Nat.eq_zero_or_pos node.val with h0 | h0
    · rw [h0]; scalar_tac
    · have := mulFraction_lt (2 ^ 64 - node.val) step.val (by omega) hstep_lt
      rw [hmissing, Nat.mod_eq_of_lt (by omega)] at hgain
      omega
  step as ⟨sum, hsum'⟩
  have hwithin : (if node = 0#u64 then ok step else ok sum) ⦃ r =>
      r.val = DecoSpec.uptakeWithin part.val ∧ node.val ≤ r.val ⦄ := by
    unfold DecoSpec.uptakeWithin
    simp only [← hnode, ← hstep]
    by_cases h0 : node = 0#u64
    · subst h0; simp
    · have h0' : node.val ≠ 0 := by scalar_tac
      simp only [h0, h0', ite_false, WP.spec_ok]
      rw [hmissing, Nat.mod_eq_of_lt (by omega)] at hgain
      exact ⟨by rw [hsum', hgain], by omega⟩
  step with hwithin as ⟨within, hw, hge⟩
  clear hwithin
  step
  unfold DecoSpec.uptakeFx
  rw [← hw]
  clear * - within h64
  have hwithin : within.val < 2 ^ 64 := by scalar_tac
  have hmax := u64_max_val
  by_cases hsmall : whole.val < 2 ^ 32
  · step as ⟨r, n, hr, hn⟩
    subst hr
    simp only [← hn]
    split
    · simp only [WP.spec_ok]; exact (ite_eq_left rfl).symm
    · rename_i hne
      have hn0 : n.val ≠ 0 := fun h0 => hne (UScalar.eq_of_val_eq h0)
      simp only [hn0, ite_false]
      by_cases hlt : n.val < 64
      · have hlt' : n < core.num.U64.BITS := by rw [UScalar.lt_equiv, h64]; exact hlt
        simp only [hlt, hlt', ite_true]
        step as ⟨left, hleft⟩
        step as ⟨shifted, hshifted⟩
        rw [Nat.shiftRight_eq_div_pow] at hshifted
        have := Nat.div_le_self left.val (2 ^ n.val)
        step as ⟨r, hr⟩
        rw [hr, hshifted, hleft, u64_rmax]
      · have hlt' : ¬ n < core.num.U64.BITS := by rw [UScalar.lt_equiv, h64]; exact hlt
        simp only [hlt, hlt', ite_false, WP.spec_ok]
        exact hmax
  · step with u32_try_from_large_spec as ⟨r, hr⟩
    subst hr
    simp only [WP.spec_ok]
    rw [hmax, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- What `HalfTime::from_millis` establishes: a positive half-time and its
rounded reciprocal. -/
def HalfTimeValid (h : deco_core.fixed.HalfTime) : Prop :=
  0 < h.millis.val ∧ h.reciprocal.val = DecoSpec.reciprocal h.millis.val

@[step]
theorem from_millis_spec (millis : Std.U32) :
    deco_core.fixed.HalfTime.from_millis millis ⦃ h =>
      HalfTimeValid h ∧ h.millis.val = max 1 millis.val ⦄ := by
  have hpositive : (if millis = 0#u32 then ok 1#u32 else ok millis) ⦃ r =>
      r.val = max 1 millis.val ⦄ := by
    by_cases h0 : millis = 0#u32
    · subst h0; simp
    · have : millis.val ≠ 0 := by scalar_tac
      simp only [h0, ite_false, WP.spec_ok]; omega
  unfold deco_core.fixed.HalfTime.from_millis
  step with hpositive as ⟨m, hm⟩
  clear hpositive
  step as ⟨wide, hwide⟩
  replace hwide : wide.val = m.val := by
    rw [hwide, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_trans (by scalar_tac : m.val < 2 ^ 32) (by decide))
  step as ⟨o, q, ho, hq⟩
  subst ho
  simp only [WP.spec_ok]
  refine ⟨⟨show 0 < m.val by omega, ?_⟩, hm⟩
  rw [hq, hwide, u64_rmax]; rfl

/-- `HalfTime::uptake` is `DecoSpec.uptakeOf`, for every duration. -/
@[step]
theorem half_time_uptake_spec (h : deco_core.fixed.HalfTime) (t : Std.U64)
    (hvalid : HalfTimeValid h) :
    deco_core.fixed.HalfTime.uptake h t ⦃ r => r.val = DecoSpec.uptakeOf t.val h.millis.val ⦄ := by
  unfold deco_core.fixed.HalfTime.uptake deco_core.fixed.HalfTime.count DecoSpec.uptakeOf
  rw [← hvalid.2]
  step as ⟨whole, part, hwhole, hpart⟩
  step with uptake_spec as ⟨r, hr⟩
  rw [hr, hwhole, hpart]

end DecoLink
