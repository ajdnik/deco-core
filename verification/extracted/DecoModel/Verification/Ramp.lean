import DecoModel.Verification.Uptake
import DecoSpec.FixedRamp

/-! `HalfTime::ramp_uptake` of `src/fixed.rs`, linked to `DecoSpec`. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### The series -/

/-- The Horner loop over any table that does not increase. -/
theorem horner_loop_spec (coefficients : List ℕ) (hdecreasing : coefficients.Pairwise (· ≥ ·))
    (y : Std.U64) (it : core.iter.adapters.rev.Rev (core.slice.iter.Iter Std.U64))
    (hit : remaining it = coefficients) :
    deco_core.fixed.ramp_series_loop it y 0#u64 ⦃ r =>
      r.val = DecoSpec.horner y.val coefficients ⦄ := by
  have hy : y.val < 2 ^ 64 := by scalar_tac
  unfold deco_core.fixed.ramp_series_loop
  -- The coefficients still to come, then those summed into the tail.
  apply loop.spec_decr_nat (fun x => (remaining x.1).length)
    (fun x => ∃ done : List ℕ, remaining x.1 ++ done = coefficients ∧
      x.2.val = DecoSpec.horner y.val done)
  · rintro ⟨it, tail⟩ ⟨done, hsplit, htail⟩
    simp only at hsplit htail ⊢
    unfold deco_core.fixed.ramp_series_loop.body
    step with slice_rev_next as ⟨o, it', hnext⟩
    rcases hnext with ⟨hnil, ho⟩ | ⟨x, hx, ho⟩
    · subst ho
      simp only [WP.spec_ok]
      rw [hnil] at hsplit
      rw [htail, ← hsplit]; rfl
    · subst ho
      rw [hx, List.append_assoc] at hsplit
      have hsorted : (x.val :: done).Pairwise (· ≥ ·) :=
        hdecreasing.sublist (hsplit ▸ List.sublist_append_right _ _)
      have hle := DecoSpec.horner_le_head y.val hy _ _ hsorted
      rw [← htail] at hle
      step as ⟨d, hd⟩
      step as ⟨tail', htail'⟩
      refine ⟨⟨x.val :: done, hsplit, ?_⟩, ?_⟩
      · rw [htail', hd, htail]; rfl
      · rw [hx]; simp
  · exact ⟨[], by simpa using hit, rfl⟩

/-- `ramp_series` is `DecoSpec.rampSeries`. -/
@[step]
theorem ramp_series_spec (y : Std.U64) :
    deco_core.fixed.ramp_series y ⦃ r => r.val = DecoSpec.rampSeries y.val ⦄ := by
  unfold deco_core.fixed.ramp_series
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
    core.slice.Slice.iter, rust_primitives.sequence.seq_from_slice,
    core.iter.traits.iterator.Iterator.rev.default, core.iter.adapters.rev.Rev.new]
  refine spec_ok_bind (WP.spec_bind (spec_ok_bind (WP.spec_ok _ |>.mpr rfl)) fun s hs => ?_)
  subst hs
  refine spec_ok_bind ?_
  refine horner_loop_spec _ DecoSpec.invFactorial_sorted y _ ?_
  rw [← inv_factorial_table]
  exact congrArg (List.map _) (Array.val_to_slice _)

/-! ### Past a quarter of a half-time -/

theorem inv_ln_2_constant : deco_core.fixed_tables.INV_LN_2_FRACTION.val = DecoSpec.invLn2Fx := by
  simp [deco_core.fixed_tables.INV_LN_2_FRACTION, DecoSpec.invLn2Fx]
/-- `ramp_uptake` from a quarter of a half-time: the uptake over `v`. -/
theorem ramp_long_spec (h : deco_core.fixed.HalfTime) (t whole part : Std.U64)
    (hvalid : HalfTimeValid h)
    (hwhole : whole.val = t.val * h.reciprocal.val / 2 ^ 64)
    (hpart : part.val = t.val * h.reciprocal.val % 2 ^ 64)
    (hbig : 2 ^ 62 ≤ t.val * h.reciprocal.val) :
    (do
      let i1 ← deco_core.fixed.uptake whole part
      let i2 ← core.U64.Insts.CoreConvertFromU32.from h.millis
      let (ms, fraction) ← deco_core.fixed.mul_wide i1 i2
      let (extra_ms, extra) ← deco_core.fixed.mul_wide ms deco_core.fixed_tables.INV_LN_2_FRACTION
      let i3 ← deco_core.fixed.mul_fraction fraction deco_core.fixed_tables.INV_LN_2_FRACTION
      let (extra1, carry_a) ← core.num.U64.overflowing_add extra i3
      let (fraction1, carry_b) ← core.num.U64.overflowing_add fraction extra1
      let i4 ← core.num.U64.wrapping_add ms extra_ms
      let i5 ← core.U64.Insts.CoreConvertFromBool.from carry_a
      let i6 ← core.num.U64.wrapping_add i4 i5
      let i7 ← core.U64.Insts.CoreConvertFromBool.from carry_b
      let ms1 ← core.num.U64.wrapping_add i6 i7
      massert (ms1 < t)
      let i8 ← deco_core.fixed.divide_mixed ms1 fraction1 t
      core.num.U64.wrapping_sub core.num.U64.MAX i8) ⦃ r =>
    r.val = (2 ^ 64 - 1) -
      DecoSpec.divideMixed (DecoSpec.lagMillis (DecoSpec.uptakeOf t.val h.millis.val) h.millis.val)
        t.val ⦄ := by
  obtain ⟨hpos, hrec⟩ := hvalid
  have hu32 : h.millis.val < 2 ^ 32 := by scalar_tac
  have ht : t.val < 2 ^ 64 := by scalar_tac
  have ht1 : 1 ≤ t.val := by
    rcases Nat.eq_zero_or_pos t.val with h0 | h0
    · rw [h0, Nat.zero_mul] at hbig; exact absurd hbig (by decide)
    · exact h0
  have hlt := DecoSpec.lagMillis_lt t.val h.millis.val ht1 hpos hu32 (hrec ▸ hbig)
  step with uptake_spec as ⟨u, hu⟩
  replace hu : u.val = DecoSpec.uptakeOf t.val h.millis.val := by
    rw [hu, hwhole, hpart, hrec]; rfl
  rw [← hu] at hlt ⊢
  have hwords := DecoSpec.lagMillis_words (u.val * h.millis.val) DecoSpec.invLn2Fx
  simp only at hwords
  rw [show u.val * h.millis.val + u.val * h.millis.val * DecoSpec.invLn2Fx / 2 ^ 64 =
    DecoSpec.lagMillis u.val h.millis.val by unfold DecoSpec.lagMillis; rfl] at hwords
  step as ⟨half, hhalf⟩
  step as ⟨ms, fraction, hms, hfraction⟩
  step as ⟨extra_ms, extra, hextra_ms, hextra⟩
  step as ⟨low, hlow⟩
  step as ⟨extra', carry_a, hextra', hcarry_a⟩
  step as ⟨fraction', carry_b, hfraction', hcarry_b⟩
  simp only [DecoSpec.mulFraction] at hlow
  rw [hhalf] at hms hfraction
  rw [inv_ln_2_constant] at hextra_ms hextra hlow
  rw [← hms, ← hfraction, ← hextra_ms, ← hextra, ← hlow, ← hextra', ← hcarry_a,
    ← hfraction', ← hcarry_b] at hwords
  rw [← hwords] at hlt ⊢
  have htotal : ms.val + extra_ms.val + carry_a.toNat + carry_b.toNat < t.val := by omega
  clear * - ht htotal
  step as ⟨sum1, hsum1⟩
  step as ⟨a, ha⟩
  step as ⟨sum2, hsum2⟩
  step as ⟨b, hb⟩
  step as ⟨sum3, hsum3⟩
  have hsum : sum3.val = ms.val + extra_ms.val + carry_a.toNat + carry_b.toNat := by omega
  have hassert : sum3 < t := by rw [UScalar.lt_equiv, hsum]; exact htotal
  step
  step as ⟨q, hq⟩
  have hmax := u64_max_val
  have hq64 : q.val < 2 ^ 64 := by scalar_tac
  step with u64_wrapping_sub_spec as ⟨r, hr⟩
  rw [hr, u64_rmax, hq, hsum]

/-- `HalfTime::ramp_uptake` is `DecoSpec.rampOf`, for every duration, and its
debug assertion never fires. -/
@[step]
theorem half_time_ramp_uptake_spec (h : deco_core.fixed.HalfTime) (t : Std.U64)
    (hvalid : HalfTimeValid h) :
    deco_core.fixed.HalfTime.ramp_uptake h t ⦃ r => r.val = DecoSpec.rampOf t.val h.millis.val ⦄ := by
  have hrec := hvalid.2
  unfold deco_core.fixed.HalfTime.ramp_uptake deco_core.fixed.HalfTime.count DecoSpec.rampOf
  step as ⟨whole, part, hwhole, hpart⟩
  by_cases h0 : whole = 0#u64
  · have h0' : whole.val = 0 := by rw [h0]; rfl
    simp only [h0, ite_true]
    step as ⟨quarter, hquarter⟩
    replace hquarter : quarter.val = 2 ^ 62 := by rw [hquarter, u64_size]; decide
    by_cases hlt : part < quarter
    · simp only [hlt, ite_true]
      rw [UScalar.lt_equiv, hquarter] at hlt
      have hsmall : t.val * h.reciprocal.val = part.val := by omega
      rw [← hrec, hsmall, ite_eq_left hlt]
      step as ⟨y, hy⟩
      step as ⟨r, hr⟩
      rw [hr, hy, ln_2_constant]
    · simp only [hlt, ite_false]
      rw [UScalar.lt_equiv, hquarter] at hlt
      have hbig : 2 ^ 62 ≤ t.val * h.reciprocal.val := by omega
      rw [ite_eq_right (by rw [← hrec]; omega)]
      exact ramp_long_spec h t _ part hvalid (h0 ▸ hwhole) hpart hbig
  · have h0' : whole.val ≠ 0 := by scalar_tac
    simp only [h0, ite_false]
    have hbig : 2 ^ 62 ≤ t.val * h.reciprocal.val := by omega
    rw [ite_eq_right (by rw [← hrec]; omega)]
    exact ramp_long_spec h t whole part hvalid hwhole hpart hbig

end DecoLink
