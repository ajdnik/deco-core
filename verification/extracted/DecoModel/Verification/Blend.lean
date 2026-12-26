import DecoModel.Verification.Tables
import DecoSpec.FixedCeiling

/-!
# Blended coefficients

The inputs the ceiling search takes from the stored tensions: the total, and the
`a` and `b` of the mix, which are `DecoSpec.blendFx` of the published figures.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

@[step]
theorem entry_spec {T : Type} (inst : core.marker.Copy T) (values : Array T 16#usize)
    (i : Std.Usize) (d : T) (h : i.val < 16) :
    deco_core.tissue.entry inst values i d ⦃ r => r = entryAt values ⟨i.val, h⟩ ⦄ := by
  have h16 : deco_core.tables.COMPARTMENTS.val = 16 := by simp [deco_core.tables.COMPARTMENTS]
  unfold deco_core.tissue.entry
  have hi : i < deco_core.tables.COMPARTMENTS := by scalar_tac
  simp only [hi, massert, ite_true]
  refine spec_ok_bind ?_
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice]
  refine spec_ok_bind ?_
  simp only [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index]
  have hl : (Array.to_slice values).val.length = 16 := by simp
  have hlen : i < Slice.len (Array.to_slice values) := by
    rw [UScalar.lt_equiv]; simpa using h
  simp only [bind_ok, hlen, ite_true]
  step as ⟨v, hv1, hv⟩
  simp only [core.option.OptionShared0T.copied, bind_ok, core.option.Option.unwrap_or, WP.spec_ok]
  rw [hv]; simp [entryAt]

/-- `blend` is `DecoSpec.blendFx`, and lies between its parts. -/
@[step]
theorem blend_spec (n2 he : deco_core.units.Bar) (xN xHe : Std.I64) (hn : Moderate n2)
    (hh : Moderate he) (hxN : |xN.val| ≤ 2 ^ 60) (hxHe : |xHe.val| ≤ 2 ^ 60) :
    deco_core.tissue.blend n2 he xN xHe ⦃ r =>
      r.val = DecoSpec.blendFx n2.val he.val xN.val xHe.val ∧
        min xN.val xHe.val ≤ r.val ∧ r.val ≤ max xN.val xHe.val ⦄ := by
  have hn' := abs_le.mp hn
  have hh' := abs_le.mp hh
  have hxN' := abs_le.mp hxN
  have hxHe' := abs_le.mp hxHe
  have h0 : deco_core.units.Bar.ZERO.val = 0 := by simp [deco_core.units.Bar.ZERO]
  unfold deco_core.tissue.blend DecoSpec.blendFx
  step as ⟨b, hb⟩
  rw [h0] at hb
  by_cases h1 : he.val ≤ 0
  · simp only [h1, decide_true] at hb
    simp only [hb, h1, ite_true, WP.spec_ok]
    exact ⟨trivial, min_le_left _ _, le_max_left _ _⟩
  simp only [h1, decide_false] at hb
  simp only [hb, h1, Bool.false_eq_true, ite_false]
  step as ⟨b', hb'⟩
  rw [h0] at hb'
  by_cases h2 : n2.val ≤ 0
  · simp only [h2, decide_true] at hb'
    simp only [hb', h2, ite_true, WP.spec_ok]
    exact ⟨trivial, min_le_right _ _, le_max_right _ _⟩
  simp only [h2, decide_false] at hb'
  simp only [hb', h2, Bool.false_eq_true, ite_false]
  step as ⟨part, hpart⟩
  step as ⟨sum, hsum⟩
  step as ⟨whole, hwhole⟩
  step with share_spec as ⟨w, hw⟩
  step as ⟨d, hd⟩
  step as ⟨move, hmove⟩
  obtain ⟨r1, r2⟩ := DecoSpec.scaleFx_range d.val w.val (by scalar_tac)
  rw [← hmove] at r1 r2
  have hrange : min xN.val xHe.val ≤ xN.val + move.val ∧
      xN.val + move.val ≤ max xN.val xHe.val := by
    rcases le_total 0 d.val with h | h
    · have := r1 h; omega
    · have := r2 h; omega
  step as ⟨mixed, hmixed⟩
  step as ⟨lo, hlo⟩
  have g1 : mixed ≥ lo := by scalar_tac
  simp only [g1, massert, ite_true]
  refine spec_ok_bind ?_
  step as ⟨hi, hhi⟩
  have g2 : mixed ≤ hi := by scalar_tac
  simp only [g2, ite_true]
  refine spec_ok_bind ?_
  simp only [WP.spec_ok]
  refine ⟨?_, by omega, by omega⟩
  rw [hmixed, hmove, hd, hw, hpart, hwhole, hsum]

/-- One published `a`, in steps of `2^-40` bar. -/
def Figures.aFx (figures : Figures) (i : Fin 16) : ℤ :=
  (figures.a.getD i 0 * 100 * 2 ^ 40 + 500000) / 1000000

/-- One published `b`, in steps of `2^-31`. -/
def Figures.bFx (figures : Figures) (i : Fin 16) : ℕ :=
  (figures.b.getD i 0 * 100 * 2 ^ 31 + 500000) / 1000000

theorem figures_range (v : deco_core.tables.Variant) (i : Fin 16) :
    (0 ≤ (nitrogenFigures v).aFx i ∧ (nitrogenFigures v).aFx i ≤ 2 ^ 41) ∧
      (0 ≤ (heliumFigures v).aFx i ∧ (heliumFigures v).aFx i ≤ 2 ^ 41) ∧
      (2 ^ 31 < 3 * (nitrogenFigures v).bFx i ∧ (nitrogenFigures v).bFx i ≤ 2 ^ 31) ∧
      (2 ^ 31 < 3 * (heliumFigures v).bFx i ∧ (heliumFigures v).bFx i ≤ 2 ^ 31) := by
  cases v <;> fin_cases i <;> decide

/-- `blended_a_internal`: the blend of the published figures. -/
@[step]
theorem blended_a_spec (t : deco_core.tissue.Tissues) (i : Std.Usize)
    (v : deco_core.tables.Variant) (h : i.val < 16) (hn : Moderate (entryAt t.n2 ⟨i.val, h⟩))
    (hh : Moderate (entryAt t.he ⟨i.val, h⟩)) :
    deco_core.tissue.Tissues.blended_a_internal t i v ⦃ r =>
      r.val = DecoSpec.blendFx (entryAt t.n2 ⟨i.val, h⟩).val (entryAt t.he ⟨i.val, h⟩).val
        ((nitrogenFigures v).aFx ⟨i.val, h⟩) ((heliumFigures v).aFx ⟨i.val, h⟩) ∧
      0 ≤ r.val ∧ r.val ≤ 2 ^ 41 ⦄ := by
  obtain ⟨⟨n1, n2⟩, ⟨h1, h2⟩, -, -⟩ := figures_range v ⟨i.val, h⟩
  unfold deco_core.tissue.Tissues.blended_a_internal deco_core.tissue.Tissues.blend
  step as ⟨tn, htn⟩
  step as ⟨xN, hxN⟩
  step as ⟨th, hth⟩
  step as ⟨xH, hxH⟩
  have eN : xN.val = (nitrogenFigures v).aFx ⟨i.val, h⟩ := by rw [hxN, (htn _).a_value, Figures.aFx]
  have eH : xH.val = (heliumFigures v).aFx ⟨i.val, h⟩ := by rw [hxH, (hth _).a_value, Figures.aFx]
  step as ⟨n, hn'⟩
  step as ⟨he, hhe⟩
  subst hn' hhe
  step with blend_spec _ _ xN xH hn hh (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    as ⟨r, hr, hr1, hr2⟩
  rw [eN, eH] at hr hr1 hr2
  exact ⟨hr, by omega, by omega⟩

/-- `blended_b_internal`: the blend of the published figures. It is over a third
and at most one, as the search needs. -/
@[step]
theorem blended_b_spec (t : deco_core.tissue.Tissues) (i : Std.Usize)
    (v : deco_core.tables.Variant) (h : i.val < 16) (hn : Moderate (entryAt t.n2 ⟨i.val, h⟩))
    (hh : Moderate (entryAt t.he ⟨i.val, h⟩)) :
    deco_core.tissue.Tissues.blended_b_internal t i v ⦃ r =>
      r.val = (DecoSpec.blendFx (entryAt t.n2 ⟨i.val, h⟩).val (entryAt t.he ⟨i.val, h⟩).val
        ((nitrogenFigures v).bFx ⟨i.val, h⟩) ((heliumFigures v).bFx ⟨i.val, h⟩)).toNat ∧
      2 ^ 31 < 3 * r.val ∧ r.val ≤ 2 ^ 31 ⦄ := by
  obtain ⟨-, -, ⟨n1, n2⟩, ⟨h1, h2⟩⟩ := figures_range v ⟨i.val, h⟩
  unfold deco_core.tissue.Tissues.blended_b_internal deco_core.tissue.Tissues.blend
    deco_core.units.Fraction.to_bits deco_core.units.Fraction.from_bits
  step as ⟨tn, htn⟩
  step with fraction_one_spec as ⟨one, hone⟩
  step as ⟨xN, hxN⟩
  step as ⟨th, hth⟩
  step as ⟨xH, hxH⟩
  have eN : xN.val = (nitrogenFigures v).bFx ⟨i.val, h⟩ := by rw [hxN, (htn _).b_value, Figures.bFx]
  have eH : xH.val = (heliumFigures v).bFx ⟨i.val, h⟩ := by rw [hxH, (hth _).b_value, Figures.bFx]
  generalize (nitrogenFigures v).bFx ⟨i.val, h⟩ = bN at *
  generalize (heliumFigures v).bFx ⟨i.val, h⟩ = bH at *
  step as ⟨yN, hyN⟩
  step as ⟨yH, hyH⟩
  rw [eN] at hyN
  rw [eH] at hyH
  step as ⟨n, hn'⟩
  step as ⟨he, hhe⟩
  subst hn' hhe
  step with blend_spec _ _ yN yH hn hh (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    as ⟨m, hm, hm1, hm2⟩
  rw [hyN, hyH] at hm hm1 hm2
  step as ⟨c, hc⟩
  rcases hc with ⟨-, -, u, hu, hu'⟩ | ⟨hbad, -⟩
  · step as ⟨r, hr⟩
    subst hr
    step with fraction_one_spec as ⟨one', hone'⟩
    rw [← hm]
    generalize DecoSpec.blendFx _ _ _ _ = mixed at *
    have hr31 : r.val ≤ 2 ^ 31 := by omega
    have hgt : ¬ r > one' := by rw [gt_iff_lt, UScalar.lt_equiv, hone']; exact not_lt.mpr hr31
    simp only [hgt, ite_false, WP.spec_ok]
    exact ⟨by omega, by omega, hr31⟩
  · omega

/-- `tension_internal`: the two inert gases together. -/
@[step]
theorem tension_spec (t : deco_core.tissue.Tissues) (i : Std.Usize) (h : i.val < 16)
    (hn : Moderate (entryAt t.n2 ⟨i.val, h⟩)) (hh : Moderate (entryAt t.he ⟨i.val, h⟩)) :
    deco_core.tissue.Tissues.tension_internal t i ⦃ r =>
      r.val = (entryAt t.n2 ⟨i.val, h⟩).val + (entryAt t.he ⟨i.val, h⟩).val ⦄ := by
  have hn' := abs_le.mp hn
  have hh' := abs_le.mp hh
  unfold deco_core.tissue.Tissues.tension_internal deco_core.units.Bar.MAX
    deco_core.units.Bar.from_millibar
  step with binary_spec as ⟨mx, hmx⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  subst ha hb
  step as ⟨r, hr⟩
  exact hr

end DecoLink
