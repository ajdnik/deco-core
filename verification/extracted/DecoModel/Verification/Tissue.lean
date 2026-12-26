import DecoModel.Verification.Tables
import DecoModel.Verification.Ramp
import DecoSpec.FixedTissue
import DecoSpec.FixedPressure

/-!
# The tissue update

One update of all 32 stored tensions, at constant depth and across a ramp, is
`DecoSpec.fxStep` in every compartment.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

theorem scaleFx_abs (v : ℤ) (f B : ℕ) (hf : f < 2 ^ 64) (hv : |v| ≤ B) :
    |DecoSpec.scaleFx v f| ≤ B := by
  obtain ⟨h1, h2⟩ := DecoSpec.scaleFx_range v f hf
  rw [abs_le] at hv ⊢
  rcases le_total 0 v with h | h
  · have := h1 h; omega
  · have := h2 h; omega

/-- A pressure far inside what an `i64` holds: up to a million bar. The code
saturates, and within this it never does. -/
def Moderate (p : deco_core.units.Bar) : Prop := |p.val| ≤ 2 ^ 60

theorem haldane_spec (P A : deco_core.units.Bar) (t : deco_core.units.Minutes)
    (h : deco_core.fixed.HalfTime) (hP : Moderate P) (hA : Moderate A) (hh : HalfTimeValid h) :
    deco_core.tissue.haldane_tension P A t h ⦃ r =>
      r.val = P.val + DecoSpec.scaleFx (A.val - P.val)
        (DecoSpec.uptakeOf t.val.toNat h.millis.val) ⦄ := by
  unfold Moderate at hP hA
  have hP' := abs_le.mp hP
  have hA' := abs_le.mp hA
  unfold deco_core.tissue.haldane_tension
  step as ⟨ms, hms⟩
  step as ⟨u, hu⟩
  step as ⟨d, hd⟩
  step as ⟨move, hmove⟩
  have hb := abs_le.mp (scaleFx_abs d.val u.val (2 ^ 61) (by scalar_tac)
    (by rw [abs_le, hd]; push_cast; omega))
  push_cast at hb
  step as ⟨r, hr⟩
  rw [hr, hmove, hd, hu, hms]

theorem schreiner_spec (P A E : deco_core.units.Bar) (t : deco_core.units.Minutes)
    (h : deco_core.fixed.HalfTime) (hP : Moderate P) (hA : Moderate A) (hE : Moderate E)
    (hh : HalfTimeValid h) :
    deco_core.tissue.schreiner_tension P A E t h ⦃ r =>
      r.val = P.val + DecoSpec.scaleFx (A.val - P.val)
          (DecoSpec.uptakeOf t.val.toNat h.millis.val) +
        DecoSpec.scaleFx (E.val - A.val) (DecoSpec.rampOf t.val.toNat h.millis.val) ⦄ := by
  have hP' := abs_le.mp hP
  have hA' := abs_le.mp hA
  have hE' := abs_le.mp hE
  unfold deco_core.tissue.schreiner_tension
  step as ⟨ms, hms⟩
  step as ⟨w, hw⟩
  step with haldane_spec P A t h hP hA hh as ⟨first, hfirst⟩
  have hut := (DecoSpec.uptakeOf_error t.val.toNat h.millis.val hh.1).1
  have hb1 := abs_le.mp (scaleFx_abs (A.val - P.val) _ (2 ^ 61) hut
    (by rw [abs_le]; push_cast; omega))
  push_cast at hb1
  step as ⟨d, hd⟩
  step as ⟨move, hmove⟩
  have hb := abs_le.mp (scaleFx_abs d.val w.val (2 ^ 61) (by scalar_tac)
    (by rw [abs_le, hd]; push_cast; omega))
  push_cast at hb
  step as ⟨r, hr⟩
  rw [hr, hmove, hd, hw, hms, hfirst]

/-- `inspired` is `DecoSpec.inspiredFx`, for each gas's share. -/
theorem inspired_spec (ambient : deco_core.units.Bar) (g : deco_core.gas.Gas)
    (ha : |ambient.val| ≤ 2 ^ 59) (hg : GasValid g) :
    deco_core.tissue.inspired ambient g ⦃ n2 he =>
      n2.val = DecoSpec.inspiredFx ambient.val (2 ^ 31 - g.o2.val - g.he.val) ∧
        he.val = DecoSpec.inspiredFx ambient.val g.he.val ∧ Moderate n2 ∧ Moderate he ⦄ := by
  have ha' := abs_le.mp ha
  have hbound : ∀ s : ℕ, s ≤ 2 ^ 31 → |DecoSpec.inspiredFx ambient.val s| ≤ 2 ^ 60 := by
    intro s hs
    have hv : |ambient.val - DecoSpec.vapourFx| ≤ ((2 ^ 60 : ℕ) : ℤ) := by
      rw [abs_le]; unfold DecoSpec.vapourFx; push_cast; omega
    unfold DecoSpec.inspiredFx DecoSpec.portionFx
    split_ifs with h
    · exact_mod_cast hv
    · exact_mod_cast scaleFx_abs _ (s * 2 ^ 33) (2 ^ 60) (by omega) hv
  unfold deco_core.tissue.inspired
  step as ⟨v, hv⟩
  have hvb : v.val = 68939379062 := hv
  step as ⟨dry, hdry⟩
  step as ⟨fn, hfn⟩
  unfold GasValid at hg
  step with portion_spec as ⟨n2, hn2⟩
  simp only [deco_core.gas.Gas.impl.he]
  refine spec_ok_bind ?_
  step with portion_spec as ⟨he, hhe⟩
  have e1 : n2.val = DecoSpec.inspiredFx ambient.val (2 ^ 31 - g.o2.val - g.he.val) := by
    rw [hn2, hdry, hv, hfn]; rfl
  have e2 : he.val = DecoSpec.inspiredFx ambient.val g.he.val := by
    rw [hhe, hdry, hv]; rfl
  refine ⟨e1, e2, ?_, ?_⟩
  · unfold Moderate; rw [e1]; exact hbound _ (by omega)
  · unfold Moderate; rw [e2]; exact hbound _ (by omega)

/-- `load_all` steps every compartment by `DecoSpec.fxStep`, where both skips in
the code change nothing. -/
theorem load_all_spec (tensions : Array deco_core.units.Bar 16#usize)
    (table : deco_core.tables.GasTable) (A E : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (hP : ∀ i, Moderate (entryAt tensions i))
    (hA : Moderate A) (hE : Moderate E) (hh : ∀ i, HalfTimeValid (entryAt table.kinetics i)) :
    deco_core.tissue.load_all tensions table A E t ⦃ r => ∀ i : Fin 16,
      (entryAt r i).val = DecoSpec.fxStep (entryAt tensions i).val A.val E.val t.val.toNat
        (entryAt table.kinetics i).millis.val ⦄ := by
  have h0 : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  have h16 : deco_core.tables.COMPARTMENTS.val = 16 := by simp [deco_core.tables.COMPARTMENTS]
  unfold deco_core.tissue.load_all
  step as ⟨b, hb⟩
  rw [h0] at hb
  by_cases ht : t.val ≤ 0
  · simp only [ht, decide_true] at hb
    simp only [hb, ite_true, WP.spec_ok]
    intro i
    rw [DecoSpec.fxStep, ite_eq_left (by omega)]
  have ht' : t.val.toNat ≠ 0 := by omega
  simp only [ht, decide_false] at hb
  simp only [hb, Bool.false_eq_true, ite_false, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice]
  refine spec_ok_bind ?_
  have hlen : core.slice.Slice.len (Array.to_slice table.kinetics) ⦃ n =>
      deco_core.tables.COMPARTMENTS = n ⦄ := by
    unfold core.slice.Slice.len rust_primitives.slice.slice_length
    simp only [WP.spec_ok]
    apply UScalar.eq_of_val_eq
    rw [h16]
    simp
  step with hlen as ⟨n, hn⟩
  step
  unfold deco_core.tissue.load_all_loop
  -- The compartments before the counter are stepped, the rest untouched.
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.end = deco_core.tables.COMPARTMENTS ∧ ∀ i : Fin 16, (entryAt x.2 i).val =
      if i.val < x.1.start.val then DecoSpec.fxStep (entryAt tensions i).val A.val E.val t.val.toNat
        (entryAt table.kinetics i).millis.val else (entryAt tensions i).val)
  · rintro ⟨⟨s, e⟩, now⟩ ⟨he, hnow⟩
    simp only at he hnow ⊢
    subst he
    unfold deco_core.tissue.load_all_loop.body
    step with range_next as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      simp only [WP.spec_ok]
      intro i
      rw [hnow i, ite_eq_left (by have := i.isLt; omega)]
    · subst ho hit
      rw [h16] at hlt
      simp only
      step with index_entry_spec as ⟨tension, htension⟩
      step with index_entry_spec as ⟨half, hhalf⟩
      have hold : tension.val = (entryAt tensions ⟨s.val, hlt⟩).val := by
        rw [htension, hnow]; simp
      have hmod : Moderate tension := by unfold Moderate; rw [hold]; exact hP _
      have hvalid : HalfTimeValid half := by rw [hhalf]; exact hh _
      -- One compartment's new tension, however the code gets it.
      have hstep : (if A = E then deco_core.tissue.haldane_tension tension A t half
          else deco_core.tissue.schreiner_tension tension A E t half) ⦃ r => r.val =
          DecoSpec.fxStep tension.val A.val E.val t.val.toNat half.millis.val ⦄ := by
        unfold DecoSpec.fxStep
        rw [ite_eq_right ht']
        by_cases hAE : A = E
        · subst hAE
          simp only [ite_true, sub_self, DecoSpec.scaleFx_zero, add_zero]
          exact haldane_spec tension A t half hmod hA hvalid
        · simp only [hAE, ite_false]
          exact schreiner_spec tension A E t half hmod hA hE hvalid
      -- Writing that tension moves the invariant on by one compartment.
      have hnew : ∀ (x : deco_core.units.Bar) (a1 : Array deco_core.units.Bar 16#usize),
          x.val = DecoSpec.fxStep tension.val A.val E.val t.val.toNat half.millis.val →
          (∀ j : Fin 16, entryAt a1 j = if j.val = s.val then x else entryAt now j) →
          ∀ i : Fin 16, (entryAt a1 i).val =
            if i.val < n.val then DecoSpec.fxStep (entryAt tensions i).val A.val E.val t.val.toNat
              (entryAt table.kinetics i).millis.val else (entryAt tensions i).val := by
        intro x a1 hx ha1 i
        rw [ha1 i, hn]
        by_cases his : i.val = s.val
        · have : i = ⟨s.val, hlt⟩ := Fin.ext his
          rw [ite_eq_left his, ite_eq_left (by omega), hx, hold, hhalf, this]
        · rw [ite_eq_right his, hnow i]
          by_cases hi : i.val < s.val
          · rw [ite_eq_left hi, ite_eq_left (by omega)]
          · rw [ite_eq_right hi, ite_eq_right (by omega)]
      simp only [deco_core.units.Bar.Insts.CoreCmpPartialEqBar.eq, bind_ok, decide_eq_true_eq]
      by_cases hTA : tension = A
      · by_cases hAE : A = E
        · have hstay := hnew tension now
            (by rw [hTA, ← hAE, DecoSpec.fxStep_steady])
            (by
              intro j
              split_ifs with hj
              · rw [htension]; congr 1; exact Fin.ext hj
              · rfl)
          simp only [ite_eq_left hTA, ite_eq_left hAE, WP.spec_ok]
          exact ⟨trivial, hstay, by omega⟩
        · simp only [hAE, ite_false] at hstep ⊢
          simp only [hTA, ite_true] at hstep hnew ⊢
          step with hstep as ⟨x, hx⟩
          step with update_entry_spec as ⟨a1, ha1⟩
          exact ⟨hnew x a1 hx ha1, by omega⟩
      · simp only [hTA, ite_false]
        step with hstep as ⟨x, hx⟩
        step with update_entry_spec as ⟨a1, ha1⟩
        exact ⟨hnew x a1 hx ha1, by omega⟩
  · refine ⟨rfl, fun i => ?_⟩
    simp

/-- The share of a mix that is nitrogen, in steps of `2^-31`. -/
def nitrogenShare (g : deco_core.gas.Gas) : ℕ := 2 ^ 31 - g.o2.val - g.he.val

/-- `Tissues::transit_unchecked` moves each compartment by `DecoSpec.fxStep`
between the inspired pressures at the two ends. -/
theorem transit_spec (tissues : deco_core.tissue.Tissues) (P₀ P₁ : deco_core.units.Bar)
    (g : deco_core.gas.Gas) (t : deco_core.units.Minutes) (v : deco_core.tables.Variant)
    (hn : ∀ i, Moderate (entryAt tissues.n2 i)) (hh : ∀ i, Moderate (entryAt tissues.he i))
    (h₀ : |P₀.val| ≤ 2 ^ 59) (h₁ : |P₁.val| ≤ 2 ^ 59) (hg : GasValid g) :
    deco_core.tissue.Tissues.transit_unchecked tissues P₀ P₁ g t v ⦃ r => ∀ i : Fin 16,
      (entryAt r.n2 i).val = DecoSpec.fxStep (entryAt tissues.n2 i).val
        (DecoSpec.inspiredFx P₀.val (nitrogenShare g)) (DecoSpec.inspiredFx P₁.val (nitrogenShare g))
        t.val.toNat ((nitrogenFigures v).millis i) ∧
      (entryAt r.he i).val = DecoSpec.fxStep (entryAt tissues.he i).val
        (DecoSpec.inspiredFx P₀.val g.he.val) (DecoSpec.inspiredFx P₁.val g.he.val)
        t.val.toNat ((heliumFigures v).millis i) ⦄ := by
  unfold deco_core.tissue.Tissues.transit_unchecked
  step with inspired_spec P₀ g h₀ hg as ⟨n₀, e₀, hn₀, he₀, mn₀, me₀⟩
  step with inspired_spec P₁ g h₁ hg as ⟨n₁, e₁, hn₁, he₁, mn₁, me₁⟩
  step as ⟨tn, htn⟩
  step with load_all_spec _ tn n₀ n₁ t hn mn₀ mn₁ (fun i => (htn i).valid) as ⟨a, ha⟩
  step as ⟨th, hth⟩
  step with load_all_spec _ th e₀ e₁ t hh me₀ me₁ (fun i => (hth i).valid) as ⟨b, hb⟩
  intro i
  rw [ha, hb, (htn i).millis, (hth i).millis, hn₀, hn₁, he₀, he₁]
  exact ⟨rfl, rfl⟩

/-- `Tissues::constant_depth_unchecked` is the same step with the depth held. -/
theorem constant_depth_spec (tissues : deco_core.tissue.Tissues) (P : deco_core.units.Bar)
    (g : deco_core.gas.Gas) (t : deco_core.units.Minutes) (v : deco_core.tables.Variant)
    (hn : ∀ i, Moderate (entryAt tissues.n2 i)) (hh : ∀ i, Moderate (entryAt tissues.he i))
    (hP : |P.val| ≤ 2 ^ 59) (hg : GasValid g) :
    deco_core.tissue.Tissues.constant_depth_unchecked tissues P g t v ⦃ r => ∀ i : Fin 16,
      (entryAt r.n2 i).val = DecoSpec.fxStep (entryAt tissues.n2 i).val
        (DecoSpec.inspiredFx P.val (nitrogenShare g)) (DecoSpec.inspiredFx P.val (nitrogenShare g))
        t.val.toNat ((nitrogenFigures v).millis i) ∧
      (entryAt r.he i).val = DecoSpec.fxStep (entryAt tissues.he i).val
        (DecoSpec.inspiredFx P.val g.he.val) (DecoSpec.inspiredFx P.val g.he.val)
        t.val.toNat ((heliumFigures v).millis i) ⦄ := by
  unfold deco_core.tissue.Tissues.constant_depth_unchecked
  step with inspired_spec P g hP hg as ⟨n₀, e₀, hn₀, he₀, mn₀, me₀⟩
  step as ⟨tn, htn⟩
  step with load_all_spec _ tn n₀ n₀ t hn mn₀ mn₀ (fun i => (htn i).valid) as ⟨a, ha⟩
  step as ⟨th, hth⟩
  step with load_all_spec _ th e₀ e₀ t hh me₀ me₀ (fun i => (hth i).valid) as ⟨b, hb⟩
  intro i
  rw [ha, hb, (htn i).millis, (hth i).millis, hn₀, he₀]
  exact ⟨rfl, rfl⟩

end DecoLink
