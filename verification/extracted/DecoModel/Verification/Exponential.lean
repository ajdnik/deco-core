import DecoModel.Verification.Ramp
import DecoSpec.FixedExp
import DecoSpec.FixedLog

/-! `log2` and `exp2` of `src/fixed.rs`, linked to `DecoSpec`. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### The logarithm -/

/-- The two Horner loops over a table are the same translated code. -/
theorem log2_loop1_eq : deco_core.fixed.log2_loop1 = deco_core.fixed.ramp_series_loop := by
  funext it y tail
  unfold deco_core.fixed.log2_loop1 deco_core.fixed.ramp_series_loop
  rfl

theorem inv_integer_table :
    (deco_core.fixed_tables.INV_INTEGER.val.map (·.val)) = DecoSpec.invInteger := by
  unfold deco_core.fixed_tables.INV_INTEGER DecoSpec.invInteger
  simp [Array.make]

theorem node_uptake_pos (n : ℕ) (h0 : 0 < n) (h : n < 32) :
    0 < DecoSpec.nodeUptake.getD n 0 := by
  interval_cases n <;> decide

theorem or_bit (n b : ℕ) (h : 2 ^ (b + 1) ∣ n) : n ||| 2 ^ b = n + 2 ^ b := by
  obtain ⟨k, rfl⟩ := h
  exact (Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)) k).symm

/-- The bit-by-bit search is `DecoSpec.logSearch`, and it ends with what is left of
the mantissa at that node. -/
theorem log2_loop0_spec (m : Std.U64) :
    deco_core.fixed.log2_loop0
      { iter := { start := 0#u32, «end» := deco_core.fixed.NODE_BITS } } m 0#usize m ⦃ node reduced =>
      node.val = DecoSpec.logSearch m.val 5 0 ∧
        reduced.val = DecoSpec.logProbe m.val node.val ⦄ := by
  have hbits : deco_core.fixed.NODE_BITS.val = 5 := by simp [deco_core.fixed.NODE_BITS]
  unfold deco_core.fixed.log2_loop0
  -- With `end` bits to go, the node has none of them set, and the search from
  -- here ends where the whole one does.
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x => x.1.iter.start.val = 0 ∧ x.1.iter.end.val ≤ 5 ∧
      2 ^ x.1.iter.end.val ∣ x.2.1.val ∧ x.2.1.val < 32 ∧
      x.2.2.val = DecoSpec.logProbe m.val x.2.1.val ∧
      DecoSpec.logSearch m.val x.1.iter.end.val x.2.1.val = DecoSpec.logSearch m.val 5 0)
  · rintro ⟨⟨⟨s, e⟩⟩, node, reduced⟩ ⟨hs, he, hdvd, hnode, hreduced, hsearch⟩
    simp only at hs he hdvd hnode hreduced hsearch ⊢
    unfold deco_core.fixed.log2_loop0.body
    step with rev_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, bit, hbit, ho, hit⟩
    · subst ho
      have h0 : e.val = 0 := by omega
      rw [h0] at hsearch
      simp only [WP.spec_ok]
      exact ⟨hsearch, hreduced⟩
    · subst ho hit
      have he1 : e.val = bit.val + 1 := by omega
      rw [he1] at hdvd hsearch
      have hbit5 : bit.val < 5 := by omega
      have hpow : 2 ^ bit.val ≤ 16 := by
        generalize bit.val = b at *; interval_cases b <;> decide
      have hcand : node.val + 2 ^ bit.val < 32 := by
        generalize bit.val = b at *; generalize node.val = n at *
        interval_cases b <;> omega
      have hpos := Nat.two_pow_pos bit.val
      have hsize : 2 ^ 32 ≤ Usize.size := by
        have hu : Usize.size = 2 ^ System.Platform.numBits := by
          rw [Usize.size_def]; congr 1; simp [Usize.numBits]
        rw [hu]
        exact Nat.pow_le_pow_right (by norm_num)
          (by rcases System.Platform.numBits_eq with h' | h' <;> omega)
      step as ⟨one, hone⟩
      · rcases System.Platform.numBits_eq with h' | h' <;> omega
      step as ⟨candidate, hcandidate⟩
      replace hcandidate : candidate.val = node.val + 2 ^ bit.val := by
        rw [hcandidate, UScalar.val_or, hone, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt (by omega), or_bit _ _ hdvd]
      simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
        core.option.OptionShared0T.copied]
      step with table_get_spec as ⟨o, up, ho, hup⟩
      subst ho
      simp only [core.option.Option.unwrap_or]
      rw [node_uptake_table] at hup
      have hup0 := node_uptake_pos candidate.val (by omega) (by omega)
      have hup1 : up.val < 2 ^ 64 := up.bv.isLt
      step as ⟨share, hshare⟩
      step as ⟨divided, hdivided⟩
      step as ⟨half, hhalf⟩
      replace hhalf : half.val = 2 ^ 63 := by rw [hhalf, u64_size]; rfl
      replace hdivided : divided.val = DecoSpec.logProbe m.val (node.val + 2 ^ bit.val) := by
        rw [hdivided, hshare, Nat.mod_eq_of_lt (by omega), hup, hcandidate]
        unfold DecoSpec.logProbe
        rw [ite_eq_right (by omega)]
      rw [DecoSpec.logSearch, ← hdivided] at hsearch
      by_cases hge : divided ≥ half
      · simp only [hge, ite_true, WP.spec_ok]
        rw [ge_iff_le, UScalar.le_equiv, hhalf] at hge
        rw [ite_eq_left hge, ← hcandidate] at hsearch
        refine ⟨hs, by omega, ?_, by omega, by rw [hdivided, hcandidate], hsearch, by omega⟩
        rw [hcandidate]
        exact ((Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans hdvd).add (dvd_refl _)
      · simp only [hge, ite_false, WP.spec_ok]
        rw [ge_iff_le, UScalar.le_equiv, hhalf] at hge
        rw [ite_eq_right hge] at hsearch
        exact ⟨hs, by omega, (Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans hdvd, hnode, hreduced,
          hsearch, by omega⟩
  · have h0 : (0#usize : Std.Usize).val = 0 := by simp
    refine ⟨by simp, by simp only [hbits]; omega, by simp, by simp, ?_, ?_⟩
    · simp [DecoSpec.logProbe]
    · simp only [hbits, h0]

/-- `log2` of a value that is not zero is `DecoSpec.log2Fx`; of zero it is `None`. Its debug
assertion never fires. -/
@[step]
theorem log2_spec (value : Std.U64) :
    deco_core.fixed.log2 value ⦃ r =>
      (value.val = 0 ∧ r = .None) ∨
        (0 < value.val ∧ ∃ v : Std.I64, r = .Some v ∧ v.val = DecoSpec.log2Fx value.val) ⦄ := by
  have hv : value.val < 2 ^ 64 := by scalar_tac
  have hbits : deco_core.fixed.NODE_BITS.val = 5 := by simp [deco_core.fixed.NODE_BITS]
  have hlog : deco_core.fixed.LOG_BITS.val = 56 := by simp [deco_core.fixed.LOG_BITS]
  have h64 : core.num.U64.BITS.val = 64 := by simp [core.num.U64.BITS]
  have hsize : Nat.size value.val ≤ 64 := Nat.size_le.mpr hv
  unfold deco_core.fixed.log2
  step as ⟨zeros, hzeros⟩
  step as ⟨zeros', hzeros'⟩
  step as ⟨exponent, hexponent⟩
  rw [hzeros', hzeros] at hexponent
  step as ⟨o, ho⟩
  rcases ho with ⟨hlt, m, ho, hm⟩ | ⟨hge, ho⟩
  case inr =>
    subst ho
    have h0 : value.val = 0 := Nat.size_eq_zero.mp (by omega)
    simp [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, h0]
  subst ho
  have hpos : 0 < value.val := by
    rcases Nat.eq_zero_or_pos value.val with h0 | h0
    · rw [hzeros, h0, Nat.size_zero] at hlt; omega
    · exact h0
  have hs0 : 0 < Nat.size value.val := Nat.size_pos.mpr hpos
  -- The shift brings the leading one to the top bit.
  have hlow : 2 ^ (Nat.size value.val - 1) ≤ value.val := Nat.lt_size.mp (by omega)
  have hhigh : value.val < 2 ^ Nat.size value.val := Nat.lt_size_self _
  have hm63 : 2 ^ 63 ≤ value.val * 2 ^ (64 - Nat.size value.val) := by
    calc 2 ^ 63 = 2 ^ (Nat.size value.val - 1) * 2 ^ (64 - Nat.size value.val) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hlow
  have hm64 : value.val * 2 ^ (64 - Nat.size value.val) < 2 ^ 64 := by
    calc _ < 2 ^ Nat.size value.val * 2 ^ (64 - Nat.size value.val) :=
          Nat.mul_lt_mul_of_pos_right hhigh (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  rw [hzeros, Nat.mod_eq_of_lt hm64] at hm
  rw [← hm] at hm63 hm64
  obtain ⟨hk, hr0, hr1⟩ := DecoSpec.logSearch_rest m.val hm63 hm64
  simp only [core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    core.iter.traits.iterator.Iterator.rev.default, core.iter.adapters.rev.Rev.new]
  step with log2_loop0_spec as ⟨node, reduced, hnode, hreduced⟩
  rw [hnode] at hreduced
  rw [← hreduced] at hr0 hr1
  have hr2 : reduced.val * 45 ≤ 46 * 2 ^ 63 := by
    have h : (reduced.val : ℝ) * 45 ≤ 46 * 2 ^ 63 := by
      rw [div_le_iff₀ (by positivity)] at hr1; linarith
    exact_mod_cast h
  step as ⟨z, hz⟩
  replace hz : z.val = 2 * reduced.val - 2 ^ 64 := by
    rw [hz, u64_size, Nat.shiftLeft_eq]
    have : (1#i32 : Std.I32).toNat = 1 := by simp
    omega
  step as ⟨limit, hlimit⟩
  replace hlimit : limit.val = 2 ^ 59 := by rw [hlimit, u64_size]; decide
  have hz59 : z.val < 2 ^ 59 := by omega
  have hassert : z < limit := by rw [UScalar.lt_equiv, hlimit]; exact hz59
  step
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
    core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice]
  refine spec_ok_bind (WP.spec_bind (spec_ok_bind (WP.spec_ok _ |>.mpr rfl)) fun s hs => ?_)
  subst hs
  rw [log2_loop1_eq]
  refine WP.spec_bind (horner_loop_spec _ DecoSpec.invInteger_sorted z _ ?_) fun tail htail => ?_
  · rw [← inv_integer_table]
    exact congrArg (List.map _) (Array.val_to_slice _)
  have hz64 : z.val < 2 ^ 64 := by omega
  have hle := DecoSpec.mulFraction_le z.val _ (DecoSpec.horner_invInteger_lt z.val hz64)
  rw [← htail] at hle
  step as ⟨excess, hexcess⟩
  step as ⟨natural, hnatural⟩
  replace hnatural : natural.val = DecoSpec.logSeries z.val := by
    rw [hnatural, hexcess, htail]; rfl
  have hn59 : natural.val < 2 ^ 59 := by
    rw [hnatural]; exact (Nat.sub_le _ _).trans_lt hz59
  step as ⟨gain, hgain⟩
  rw [inv_ln_2_constant] at hgain
  have hgain_le := DecoSpec.mulFraction_le natural.val DecoSpec.invLn2Fx (by decide)
  rw [← hgain] at hgain_le
  step as ⟨part, hpart⟩
  step as ⟨r, k, hr, hk'⟩
  subst hr
  simp only [core.result.Result.ok]
  refine spec_ok_bind ?_
  refine spec_ok_bind ?_
  simp only
  step as ⟨i5, hi5⟩
  rw [hlog, hbits] at hi5
  have hk32 : k.val = DecoSpec.logSearch m.val 5 0 := by rw [hk', hnode]
  step as ⟨node_log, hnode_log⟩
  replace hnode_log : node_log.val = k.val * 2 ^ 51 := by
    rw [hnode_log, hi5, Int.shiftLeft_eq, i64_size]
    exact bmod_exact _ (by omega) (by omega)
  step as ⟨i6, hi6⟩
  have hi6' : i6.val = 8 := by rw [hi6, hlog]; rfl
  step as ⟨i7, hi7⟩
  rw [hi6', Nat.shiftRight_eq_div_pow] at hi7
  step as ⟨part_log, hpart_log⟩
  replace hpart_log : part_log.val = (part.val / 2 ^ 8 : ℕ) := by
    rw [hpart_log, UScalar.hcast_val_eq, hi7]
    exact bmod_small _ (by omega)
  step as ⟨whole, hwhole⟩
  replace hwhole : whole.val = exponent.val * 2 ^ 56 := by
    rw [hwhole, hlog, Int.shiftLeft_eq, i64_size]
    exact bmod_exact _ (by omega) (by omega)
  step as ⟨sum, hsum⟩
  step as ⟨result, hresult⟩
  refine .inr ⟨hpos, result, rfl, ?_⟩
  unfold DecoSpec.log2Fx
  simp only [← hm, ← hreduced, ← hz, ← hnatural, ← hgain, ← hpart]
  rw [hresult, hsum, hwhole, hnode_log, hpart_log, hk32, hexponent]
  push_cast
  omega

/-! ### The power -/

/-- The least part of a half-time that `exp2` passes on has an uptake of at least
two, so just below `2^32` its last shift does not overflow. -/
theorem uptakeWithin_ge (b : ℕ) (h1 : 2 ^ 8 ≤ b) (h2 : b < 2 ^ 64) :
    2 ≤ DecoSpec.uptakeWithin b := by
  have he := (abs_le.mp (DecoSpec.uptakeWithin_error b h2).2).1
  obtain ⟨hL1, hL2⟩ := DecoSpec.log_two_rough
  have hb1 : (2 : ℝ) ^ 8 ≤ b := by exact_mod_cast h1
  have hb2 : (b : ℝ) / 2 ^ 64 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast h2.le
  set x := (b : ℝ) / 2 ^ 64 * Real.log 2
  have hx0 : 100 / 2 ^ 64 ≤ x := by
    have : (2 : ℝ) ^ 8 / 2 ^ 64 ≤ b / 2 ^ 64 := by gcongr
    calc (100 : ℝ) / 2 ^ 64 ≤ 2 ^ 8 / 2 ^ 64 * (69 / 100) := by norm_num
      _ ≤ x := mul_le_mul this hL1 (by norm_num) (by positivity)
  have hx1 : x ≤ 1 := by
    have hb0 : (0 : ℝ) ≤ b / 2 ^ 64 := by positivity
    simp only [x]; nlinarith
  have hx00 : 0 ≤ x := le_trans (by positivity) hx0
  -- `e^(-x) (1 + x) ≤ 1`, so `1 - e^(-x)` is at least half of `x`.
  have hexp : x / 2 ≤ 1 - Real.exp (-x) := by
    have h3 := Real.add_one_le_exp x
    have h4 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-x)]
  have h5 : (2 : ℝ) / 2 ^ 64 ≤ DecoSpec.uptakeWithin b / 2 ^ 64 := by
    have : (2 : ℝ) / 2 ^ 64 ≤ 100 / 2 ^ 64 / 2 - 6 / 2 ^ 64 := by norm_num
    linarith
  have h6 : (2 : ℝ) ≤ DecoSpec.uptakeWithin b := by
    rwa [div_le_div_iff_of_pos_right (by positivity)] at h5
  exact_mod_cast h6

/-- `exp2` is `DecoSpec.exp2Fx`, for every power an `i64` holds, and its debug
assertion never fires. -/
@[step]
theorem exp2_spec (power : Std.I64) :
    deco_core.fixed.exp2 power ⦃ r => r.val = DecoSpec.exp2Fx power.val ⦄ := by
  have hp : -2 ^ 63 ≤ power.val ∧ power.val < 2 ^ 63 := by constructor <;> scalar_tac
  have hlog : deco_core.fixed.LOG_BITS.val = 56 := by simp [deco_core.fixed.LOG_BITS]
  have h64 : core.num.U64.BITS.val = 64 := by simp [core.num.U64.BITS]
  unfold deco_core.fixed.exp2
  step as ⟨floor, hfloor⟩
  replace hfloor : floor.val = power.val / 2 ^ 56 := by
    rw [hfloor, hlog, Int.shiftRight_eq_div_pow]; rfl
  step as ⟨base, hbase⟩
  replace hbase : base.val = floor.val * 2 ^ 56 := by
    rw [hbase, hlog, Int.shiftLeft_eq, i64_size]
    exact bmod_exact _ (by omega) (by omega)
  step as ⟨rest, hrest⟩
  replace hrest : rest.val = power.val % 2 ^ 56 := by omega
  step as ⟨rest', hrest'⟩
  replace hrest' : rest'.val = (power.val % 2 ^ 56).toNat := by
    rw [hrest', IScalar.hcast_val_eq, UScalarTy.U64_numBits_eq, hrest,
      Int.emod_eq_of_lt (by omega) (by omega)]
  step as ⟨up, hup⟩
  have hup' : up.val = 8 := by rw [hup, hlog]; rfl
  step as ⟨part, hpart⟩
  replace hpart : part.val = (power.val % 2 ^ 56).toNat * 2 ^ 8 := by
    rw [hpart, hup', u64_size, Nat.shiftLeft_eq, hrest']
    exact Nat.mod_eq_of_lt (by omega)
  have hsplit : (if part = 0#u64 then ok (floor, 0#u64)
      else do
        let i4 ← core.num.I64.wrapping_add floor 1#i64
        let i5 ← core.num.U64.wrapping_neg part
        ok (i4, i5)) ⦃ above below =>
      above.val = (if part.val = 0 then floor.val else floor.val + 1) ∧
        below.val = (if part.val = 0 then 0 else 2 ^ 64 - part.val) ⦄ := by
    by_cases h0 : part = 0#u64
    · have h0' : part.val = 0 := by scalar_tac
      simp [h0]
    · have h0' : part.val ≠ 0 := by scalar_tac
      simp only [h0, h0', ite_false]
      step as ⟨above, habove⟩
      step as ⟨below, hbelow⟩
      exact ⟨habove, by rw [hbelow, Nat.mod_eq_of_lt (by omega)]⟩
  step with hsplit as ⟨above, below, habove, hbelow⟩
  clear hsplit
  have hspec : DecoSpec.exp2Fx power.val =
      if above.val ≤ 31 then DecoSpec.powerFx above.val below.val
      else if above.val = 32 ∧ below.val ≠ 0 then
        2 * (2 ^ 63 - DecoSpec.uptakeWithin below.val / 2)
      else 2 ^ 64 - 1 := by
    unfold DecoSpec.exp2Fx
    simp only [← hpart, ← hfloor, ← habove, ← hbelow]
  rw [hspec]
  clear hspec
  have hrange : -128 ≤ above.val ∧ above.val ≤ 128 := by split at habove <;> omega
  have hbelow8 : below.val ≠ 0 → 2 ^ 8 ≤ below.val := by split at hbelow <;> omega
  have hbelow64 : below.val < 2 ^ 64 := by scalar_tac
  clear * - hrange hbelow8 hbelow64
  step as ⟨one, hone⟩
  replace hone : one.val = 2 ^ 63 := by rw [hone, u64_size]; decide
  step with uptake_spec as ⟨u, hu⟩
  replace hu : u.val = DecoSpec.uptakeWithin below.val := by
    rw [hu, DecoSpec.uptakeFx, ite_eq_left (by simp)]
  step as ⟨u2, hu2⟩
  replace hu2 : u2.val = DecoSpec.uptakeWithin below.val / 2 := by
    rw [hu2, hu, Nat.shiftRight_eq_div_pow]
  have hu64 : u.val < 2 ^ 64 := by scalar_tac
  step as ⟨scaled, hscaled⟩
  rw [hone, hu2] at hscaled
  step as ⟨n, hn⟩
  step as ⟨r, hr⟩
  rcases hr with ⟨hn0, hn32, shift, hr, hshift⟩ | ⟨hneg, hr⟩
  · subst hr
    simp only
    have hle : scaled ≤ one := by rw [UScalar.le_equiv, hone, hscaled]; omega
    have habove31 : above.val ≤ 31 := by omega
    simp only [habove31, ite_true]
    unfold DecoSpec.powerFx
    simp only [← hscaled]
    step
    by_cases h0 : shift = 0#u32
    · have h0' : shift.val = 0 := by rw [h0]; rfl
      have habove0 : above.val = 31 := by omega
      simp only [h0, habove0, ite_true, WP.spec_ok]
    · have h0' : shift.val ≠ 0 := by scalar_tac
      have habove0 : above.val ≠ 31 := by omega
      simp only [h0, habove0, ite_false]
      step as ⟨less, hless⟩
      rw [show (30 - above.val).toNat = less.val by omega]
      step as ⟨o, ho⟩
      have hhalf : core.option.Option.unwrap_or o 0#u64 ⦃ half =>
          half.val = scaled.val / 2 ^ less.val ⦄ := by
        rcases ho with ⟨-, v, ho, hv⟩ | ⟨hge, ho⟩
        · subst ho; simp [core.option.Option.unwrap_or, hv]
        · subst ho
          have : scaled.val < 2 ^ less.val :=
            lt_of_lt_of_le (by scalar_tac : scaled.val < 2 ^ 64)
              (Nat.pow_le_pow_right (by norm_num) hge)
          simp [core.option.Option.unwrap_or, Nat.div_eq_of_lt this]
      step with hhalf as ⟨half, hh⟩
      have hscaled63 : scaled.val ≤ 2 ^ 63 := by omega
      have := Nat.div_le_self scaled.val (2 ^ less.val)
      step as ⟨sum, hsum⟩
      step as ⟨r, hr⟩
      rw [hr, hsum, hh, Nat.shiftRight_eq_div_pow]
  · subst hr
    have habove31 : ¬ above.val ≤ 31 := by omega
    simp only [habove31, ite_false]
    by_cases h32 : above = 32#i64
    · have h32' : above.val = 32 := by rw [h32]; simp
      by_cases h0 : below = 0#u64
      · have h0' : below.val = 0 := by rw [h0]; rfl
        simp [h32, h0, u64_rmax]
      · have h0' : below.val ≠ 0 := by scalar_tac
        have hge := uptakeWithin_ge below.val (hbelow8 h0') hbelow64
        simp only [h32, h0, h0', bne_iff_ne, ne_eq, not_false_eq_true, ite_true]
        step as ⟨r, hr⟩
        have h32v : (32#i64 : Std.I64).val = 32 := by simp
        rw [ite_eq_left h32v, hr, u64_size, Nat.shiftLeft_eq, ← hscaled]
        have : (1#i32 : Std.I32).toNat = 1 := by simp
        omega
    · have h32' : above.val ≠ 32 := by scalar_tac
      simp only [h32, h32', ite_false, false_and, WP.spec_ok]
      exact u64_max_val

end DecoLink
