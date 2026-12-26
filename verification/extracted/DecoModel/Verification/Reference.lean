import DecoModel.Verification.Blend
import DecoModel.Verification.Ceiling
import DecoModel.Verification.Tissue
import DecoSpec.FixedModel

/-!
# The model's ceiling and its reference

The loops over the 16 compartments in `src/model.rs`: `ceiling_pressure`,
`owes_at_surface` and `refresh_gradient_reference`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### What a model holds -/

/-- The tension a compartment is judged at, both gases together. -/
def totalFx (t : deco_core.tissue.Tissues) (i : Fin 16) : ℤ :=
  (entryAt t.n2 i).val + (entryAt t.he i).val

/-- The blended `a` of a compartment. -/
def blendedAFx (t : deco_core.tissue.Tissues) (v : deco_core.tables.Variant) (i : Fin 16) : ℤ :=
  DecoSpec.blendFx (entryAt t.n2 i).val (entryAt t.he i).val ((nitrogenFigures v).aFx i)
    ((heliumFigures v).aFx i)

/-- The blended `b` of a compartment. -/
def blendedBFx (t : deco_core.tissue.Tissues) (v : deco_core.tables.Variant) (i : Fin 16) : ℕ :=
  (DecoSpec.blendFx (entryAt t.n2 i).val (entryAt t.he i).val ((nitrogenFigures v).bFx i)
    ((heliumFigures v).bFx i)).toNat

/-- Tensions of either sign up to 128 bar: more than any one step can leave behind
in a model that was valid before it. -/
def Bounded (t : deco_core.tissue.Tissues) : Prop :=
  ∀ i, |(entryAt t.n2 i).val| ≤ 2 ^ 47 ∧ |(entryAt t.he i).val| ≤ 2 ^ 47

theorem Bounded.moderate {t : deco_core.tissue.Tissues} (h : Bounded t) (i : Fin 16) :
    Moderate (entryAt t.n2 i) ∧ Moderate (entryAt t.he i) := by
  unfold Moderate; have := h i; omega

theorem Bounded.total {t : deco_core.tissue.Tissues} (h : Bounded t) (i : Fin 16) :
    |totalFx t i| ≤ 2 ^ 48 := by
  have h1 := abs_le.mp (h i).1
  have h2 := abs_le.mp (h i).2
  unfold totalFx; rw [abs_le]; omega

/-- A maximum over the compartments below `n`, as a loop builds it up. -/
def maxBelow (f : Fin 16 → ℤ) (b : ℤ) (n : ℕ) : ℤ :=
  (Finset.univ.filter fun i : Fin 16 => i.val < n).fold max b f

theorem maxBelow_zero (f : Fin 16 → ℤ) (b : ℤ) : maxBelow f b 0 = b := by simp [maxBelow]

theorem maxBelow_succ (f : Fin 16 → ℤ) (b : ℤ) (n : ℕ) (h : n < 16) :
    maxBelow f b (n + 1) = max (maxBelow f b n) (f ⟨n, h⟩) := by
  unfold maxBelow
  have : (Finset.univ.filter fun i : Fin 16 => i.val < n + 1) =
      insert ⟨n, h⟩ (Finset.univ.filter fun i : Fin 16 => i.val < n) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.fold_insert (by simp), max_comm]

theorem maxBelow_all (f : Fin 16 → ℤ) (b : ℤ) (n : ℕ) (h : 16 ≤ n) :
    maxBelow f b n = Finset.univ.fold max b f := by
  unfold maxBelow
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega

theorem compartments_val : deco_core.tables.COMPARTMENTS.val = 16 := by
  simp [deco_core.tables.COMPARTMENTS]

/-! ### The ceiling -/

/-- `ceiling_pressure`: the highest ceiling of the 16 compartments, and no less
than zero. -/
def ceilingPressureFx (low high : ℕ) (reference surface : ℤ) (T a : Fin 16 → ℤ) (b : Fin 16 → ℕ) :
    ℤ :=
  Finset.univ.fold max 0 fun i => DecoSpec.ceilingFx low high reference surface (T i) (a i) (b i)

/-- A stored reference as a number of steps. -/
def referenceValue (r : core.option.Option deco_core.units.Bar) : Option ℤ :=
  _root_.Option.map (fun b : deco_core.units.Bar => b.val) r

/-- `effective_reference`. -/
def referenceFx (m : deco_core.model.DecoModel) : ℤ :=
  (referenceValue m.gradient_reference).getD m.environment.surface_pressure.val

theorem effective_reference_spec (m : deco_core.model.DecoModel) :
    deco_core.model.DecoModel.effective_reference m ⦃ r => r.val = referenceFx m ⦄ := by
  unfold deco_core.model.DecoModel.effective_reference referenceFx
    deco_core.environment.Environment.impl.surface_pressure
  refine spec_ok_bind ?_
  cases m.gradient_reference <;> simp [referenceValue, core.option.Option.unwrap_or]

theorem ceiling_pressure_spec (m : deco_core.model.DecoModel) (ht : Bounded m.tissues)
    (hT : ∀ i, totalFx m.tissues i ≤ 2 ^ 44)
    (hlow : m.gradient_factors.low.val ≤ 2 ^ 31) (hhigh : m.gradient_factors.high.val ≤ 2 ^ 31)
    (hs : m.environment.surface_pressure.val < 2 ^ 45) (hr : referenceFx m < 2 ^ 45 - 2 ^ 13) :
    deco_core.model.DecoModel.ceiling_pressure m ⦃ r =>
      r.val = ceilingPressureFx m.gradient_factors.low.val m.gradient_factors.high.val
        (referenceFx m) m.environment.surface_pressure.val (totalFx m.tissues)
        (blendedAFx m.tissues m.variant) (blendedBFx m.tissues m.variant) ⦄ := by
  unfold deco_core.model.DecoModel.ceiling_pressure
    deco_core.environment.Environment.impl.surface_pressure
  refine spec_ok_bind ?_
  step with effective_reference_spec as ⟨ref, href⟩
  step with factor_line_new_spec as ⟨line, hline⟩
  rw [href] at hline
  set f : Fin 16 → ℤ := fun i => DecoSpec.ceilingFx m.gradient_factors.low.val
    m.gradient_factors.high.val (referenceFx m) m.environment.surface_pressure.val
    (totalFx m.tissues i) (blendedAFx m.tissues m.variant i) (blendedBFx m.tissues m.variant i)
    with hf
  rw [show ceilingPressureFx _ _ _ _ _ _ _ = Finset.univ.fold max 0 f from rfl]
  unfold deco_core.model.DecoModel.ceiling_pressure_loop
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.end = deco_core.tables.COMPARTMENTS ∧ x.2.val = maxBelow f 0 x.1.start.val)
  · rintro ⟨⟨s, e⟩, worst⟩ ⟨he, hworst⟩
    simp only at he hworst ⊢
    subst he
    unfold deco_core.model.DecoModel.ceiling_pressure_loop.body
    step with range_next as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      rw [compartments_val] at hdone
      simp only [WP.spec_ok]
      rw [hworst, maxBelow_all _ _ _ hdone]
    · subst ho hit
      rw [compartments_val] at hlt
      have hm := ht.moderate ⟨s.val, hlt⟩
      simp only
      step with tension_spec _ s hlt hm.1 hm.2 as ⟨T, hT'⟩
      step with blended_a_spec _ s m.variant hlt hm.1 hm.2 as ⟨a, ha, ha0, ha1⟩
      step with blended_b_spec _ s m.variant hlt hm.1 hm.2 as ⟨b, hb, hb0, hb1⟩
      have hTm : T.val ≤ 2 ^ 44 := by rw [hT']; exact hT ⟨s.val, hlt⟩
      step with compartment_ceiling_spec line _ _ _ _ hline hlow hhigh T a b hTm (by omega) hb0
        as ⟨c, hc⟩
      step as ⟨w, hw⟩
      refine ⟨?_, by omega⟩
      rw [hw, hn, maxBelow_succ f 0 s.val hlt, hworst, hc, hT', ha, hb]
      rfl
  · exact ⟨rfl, by simp [maxBelow_zero, bar_zero]⟩

/-! ### Owing decompression -/

/-- `m_value_internal` at the surface, less the surface, times GF High, back on the
surface: the tension `owes_at_surface` allows. -/
def surfaceAllowedFx (surface : ℤ) (high : ℕ) (a : ℤ) (b : ℕ) : ℤ :=
  surface + DecoSpec.portionFx (a + DecoSpec.divideByShare surface b - surface) high

/-- `owes_at_surface`: some compartment holds more than GF High allows there. -/
def owesFx (surface : ℤ) (high : ℕ) (T a : Fin 16 → ℤ) (b : Fin 16 → ℕ) : Bool :=
  decide (∃ i, surfaceAllowedFx surface high (a i) (b i) < T i)

theorem divideByShare_le (p : ℤ) (b : ℕ) (hp0 : 0 ≤ p) (hp : p ≤ 2 ^ 50) (hb : 2 ^ 31 < 3 * b) :
    (DecoSpec.divideByShare p b : ℤ) ≤ 3 * p := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
  unfold DecoSpec.divideByShare DecoSpec.divideWide
  have h : n * 2 ^ 31 / b ≤ 3 * n := by
    refine Nat.div_le_of_le_mul ?_
    nlinarith
  rw [Int.toNat_natCast, ite_eq_right (by omega)]
  omega

theorem portionFx_abs (v : ℤ) (f B : ℕ) (hf : f ≤ 2 ^ 31) (hv : |v| ≤ B) :
    |DecoSpec.portionFx v f| ≤ B := by
  unfold DecoSpec.portionFx
  split_ifs with h
  · exact hv
  · exact scaleFx_abs v _ B (by omega) hv

theorem owes_spec (m : deco_core.model.DecoModel) (ht : Bounded m.tissues)
    (hhigh : m.gradient_factors.high.val ≤ 2 ^ 31)
    (hs0 : 0 ≤ m.environment.surface_pressure.val)
    (hs : m.environment.surface_pressure.val ≤ 2 ^ 44) :
    deco_core.model.DecoModel.owes_at_surface m ⦃ r =>
      r = owesFx m.environment.surface_pressure.val m.gradient_factors.high.val
        (totalFx m.tissues) (blendedAFx m.tissues m.variant)
        (blendedBFx m.tissues m.variant) ⦄ := by
  unfold deco_core.model.DecoModel.owes_at_surface
    deco_core.environment.Environment.impl.surface_pressure
    deco_core.gradient.GradientFactors.impl.high
  refine spec_ok_bind ?_
  refine spec_ok_bind ?_
  unfold owesFx
  set surface := m.environment.surface_pressure
  set over : Fin 16 → Prop := fun i => surfaceAllowedFx surface.val m.gradient_factors.high.val
    (blendedAFx m.tissues m.variant i) (blendedBFx m.tissues m.variant i) < totalFx m.tissues i
    with hover
  unfold deco_core.model.DecoModel.owes_at_surface_loop
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.end = deco_core.tables.COMPARTMENTS ∧
      (x.2 = true ↔ ∃ i : Fin 16, i.val < x.1.start.val ∧ over i))
  · rintro ⟨⟨s, e⟩, owes⟩ ⟨he, howes⟩
    simp only at he howes ⊢
    subst he
    unfold deco_core.model.DecoModel.owes_at_surface_loop.body
    step with range_next as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      rw [compartments_val] at hdone
      simp only [WP.spec_ok]
      rw [Bool.eq_iff_iff, howes, decide_eq_true_iff]
      exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, by omega, hi⟩⟩
    · subst ho hit
      rw [compartments_val] at hlt
      have hm := ht.moderate ⟨s.val, hlt⟩
      have hTb := abs_le.mp (ht.total ⟨s.val, hlt⟩)
      simp only [deco_core.tissue.Tissues.m_value_internal]
      step with blended_b_spec _ s m.variant hlt hm.1 hm.2 as ⟨b, hb, hb0, hb1⟩
      step with divide_by_share_spec as ⟨slope, hslope⟩
      have hd := divideByShare_le surface.val b.val hs0 (by omega) hb0
      replace hslope : slope.val = DecoSpec.divideByShare surface.val b.val := by omega
      step with blended_a_spec _ s m.variant hlt hm.1 hm.2 as ⟨a, ha, ha0, ha1⟩
      step as ⟨limit, hlimit⟩
      step as ⟨d, hd'⟩
      step as ⟨p, hp⟩
      have hpb := abs_le.mp (portionFx_abs d.val m.gradient_factors.high.val (2 ^ 50) hhigh
        (by rw [abs_le]; push_cast; omega))
      rw [← hp] at hpb
      push_cast at hpb
      step as ⟨allowed, hallowed⟩
      step with tension_spec _ s hlt hm.1 hm.2 as ⟨T, hT'⟩
      step as ⟨c, hc⟩
      refine ⟨?_, by omega⟩
      have hthis : c = true ↔ over ⟨s.val, hlt⟩ := by
        rw [hc, decide_eq_true_iff, hover, hallowed, hp, hd', hlimit, hslope, hT', hb, ha]
        rfl
      rw [Bool.or_eq_true, howes, hthis, hn]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨_, by simp, h⟩
      · rintro ⟨i, hi, h⟩
        by_cases his : i.val < s.val
        · exact .inl ⟨i, his, h⟩
        · have : i = ⟨s.val, hlt⟩ := Fin.ext (by simp only; omega)
          exact .inr (this ▸ h)
  · exact ⟨rfl, by simp⟩

/-! ### The gradient reference -/

theorem gfLowCeilingFx_le (low : ℕ) (T a : ℤ) (b : ℕ) :
    DecoSpec.gfLowCeilingFx low T a b ≤ T := by
  unfold DecoSpec.gfLowCeilingFx; exact min_le_right _ _

/-- The deepest GF Low ceiling is no deeper than the surface or some tension. -/
theorem deepestFx_le (low : ℕ) (surface B : ℤ) (T a : Fin 16 → ℤ) (b : Fin 16 → ℕ)
    (hs : surface ≤ B) (hT : ∀ i, T i ≤ B) : DecoSpec.deepestFx low surface T a b ≤ B := by
  unfold DecoSpec.deepestFx
  exact (Finset.fold_max_le _).mpr ⟨hs, fun i _ => (gfLowCeilingFx_le _ _ _ _).trans (hT i)⟩

/-- The deepest GF Low ceiling is one of the loop's maxima. -/
theorem deepest_loop_spec (t : deco_core.tissue.Tissues) (v : deco_core.tables.Variant)
    (low : deco_core.units.Fraction) (surface : deco_core.units.Bar) (ht : Bounded t)
    (hlow : low.val ≤ 2 ^ 31) :
    deco_core.model.DecoModel.refresh_gradient_reference_loop
      { start := 0#usize, «end» := deco_core.tables.COMPARTMENTS } t v low surface ⦃ r =>
      r.val = DecoSpec.deepestFx low.val surface.val (totalFx t) (blendedAFx t v)
        (blendedBFx t v) ⦄ := by
  unfold DecoSpec.deepestFx
  set f : Fin 16 → ℤ := fun i => DecoSpec.gfLowCeilingFx low.val (totalFx t i) (blendedAFx t v i)
    (blendedBFx t v i) with hf
  unfold deco_core.model.DecoModel.refresh_gradient_reference_loop
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.end = deco_core.tables.COMPARTMENTS ∧
      x.2.val = maxBelow f surface.val x.1.start.val)
  · rintro ⟨⟨s, e⟩, deepest⟩ ⟨he, hdeepest⟩
    simp only at he hdeepest ⊢
    subst he
    unfold deco_core.model.DecoModel.refresh_gradient_reference_loop.body
    step with range_next as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      rw [compartments_val] at hdone
      simp only [WP.spec_ok]
      rw [hdeepest, maxBelow_all _ _ _ hdone]
    · subst ho hit
      rw [compartments_val] at hlt
      have hm := ht.moderate ⟨s.val, hlt⟩
      have hTb := abs_le.mp (ht.total ⟨s.val, hlt⟩)
      simp only [deco_core.units.Fraction.to_bits]
      step with blended_a_spec _ s v hlt hm.1 hm.2 as ⟨a, ha, ha0, ha1⟩
      step with blended_b_spec _ s v hlt hm.1 hm.2 as ⟨b, hb, hb0, hb1⟩
      step with tension_spec _ s hlt hm.1 hm.2 as ⟨T, hT⟩
      replace hT : T.val = totalFx t ⟨s.val, hlt⟩ := hT
      rw [← hT] at hTb
      step as ⟨pa, hpa⟩
      have hpa' := abs_le.mp (portionFx_abs a.val low.val (2 ^ 41) hlow
        (by rw [abs_le]; push_cast; omega))
      rw [← hpa] at hpa'
      push_cast at hpa'
      step as ⟨above, habove⟩
      step with complement_spec as ⟨c, hc⟩
      step as ⟨ci, hci⟩
      step as ⟨rest, hrest⟩
      have hr1 : 0 ≤ rest.val ∧ rest.val ≤ ci.val := by
        rw [hrest]; unfold DecoSpec.portionFx
        split_ifs
        · omega
        · exact (DecoSpec.scaleFx_range ci.val _ (by omega)).1 (by omega)
      step as ⟨bi, hbi⟩
      step as ⟨bottom, hbottom⟩
      step as ⟨q, hq⟩
      have hfrac : core.result.Result.unwrap_or q 0#u32 ⦃ u => (u.val : ℤ) = bottom.val ⦄ := by
        rcases hq with ⟨-, -, u, hu, hu'⟩ | ⟨hbad, -⟩
        · subst hu; simp only [core.result.Result.unwrap_or, WP.spec_ok]; exact hu'
        · omega
      step with hfrac as ⟨u, hu⟩
      step with from_bits_spec as ⟨den, hden⟩
      step as ⟨num, hnum⟩
      step as ⟨p, hp⟩
      step as ⟨x, hx⟩
      step as ⟨w, hw⟩
      refine ⟨?_, by omega⟩
      have hone : x.val = f ⟨s.val, hlt⟩ := by
        have hden' : den.val = b.val + (DecoSpec.portionFx ((2 ^ 31 - b.val : ℕ) : ℤ) low.val).toNat := by
          rw [← hc, ← hci, ← hrest]; omega
        have : f ⟨s.val, hlt⟩ = min (DecoSpec.divideByShare num.val den.val : ℤ) T.val := by
          rw [hnum, habove, hpa, hden', hT, ha, hb]; rfl
        rw [this, hx, hp]
        omega
      rw [hw, hn, maxBelow_succ f _ s.val hlt, hdeepest, hone]
  · exact ⟨rfl, by simp [maxBelow_zero]⟩

/-- `refresh_gradient_reference` is `DecoSpec.refreshFx`, and touches nothing else. -/
theorem refresh_spec (m : deco_core.model.DecoModel) (ht : Bounded m.tissues)
    (hlow : m.gradient_factors.low.val ≤ 2 ^ 31) (hhigh : m.gradient_factors.high.val ≤ 2 ^ 31)
    (hs0 : 0 ≤ m.environment.surface_pressure.val)
    (hs : m.environment.surface_pressure.val ≤ 2 ^ 44) :
    deco_core.model.DecoModel.refresh_gradient_reference m ⦃ r =>
      ∃ g, r = { m with gradient_reference := g } ∧
        referenceValue g = DecoSpec.refreshFx m.gradient_factors.low.val
          m.environment.surface_pressure.val (totalFx m.tissues) (blendedAFx m.tissues m.variant)
          (blendedBFx m.tissues m.variant)
          (owesFx m.environment.surface_pressure.val m.gradient_factors.high.val
            (totalFx m.tissues) (blendedAFx m.tissues m.variant) (blendedBFx m.tissues m.variant))
          (referenceValue m.gradient_reference) ⦄ := by
  unfold deco_core.model.DecoModel.refresh_gradient_reference DecoSpec.refreshFx
    deco_core.gradient.GradientFactors.impl.low
    deco_core.environment.Environment.impl.surface_pressure
  refine spec_ok_bind ?_
  refine spec_ok_bind ?_
  step with deepest_loop_spec as ⟨deepest, hdeepest⟩
  rw [← hdeepest]
  step as ⟨b, hb⟩
  -- The deepened reference, whatever branch makes it.
  have hdeep : (if b = true then (do
        let deeper ← match m.gradient_reference with
          | core.option.Option.None => ok true
          | core.option.Option.Some existing =>
            core.cmp.PartialOrd.gt.default deco_core.units.Bar.Insts.CoreCmpPartialOrdBar
              deepest existing
        if deeper = true then ok (core.option.Option.Some deepest) else ok m.gradient_reference)
      else ok m.gradient_reference) ⦃ o =>
      referenceValue o = (if m.environment.surface_pressure.val < deepest.val then
        match referenceValue m.gradient_reference with
        | some existing => if existing < deepest.val then some deepest.val else some existing
        | none => some deepest.val
      else referenceValue m.gradient_reference) ∧
      ∀ x y, m.gradient_reference = some x → o = some y → x.val ≤ y.val ⦄ := by
    by_cases h : m.environment.surface_pressure.val < deepest.val
    · simp only [h, decide_true] at hb
      simp only [hb, h, ite_true]
      cases hg : m.gradient_reference with
      | none => simp [referenceValue]
      | some e =>
        simp only
        step as ⟨d, hd⟩
        by_cases h' : e.val < deepest.val
        · simp only [h', decide_true] at hd
          simp only [hd, ite_true, WP.spec_ok]
          refine ⟨by simp [referenceValue, h'], ?_⟩
          rintro x y hx hy
          cases hx; cases hy; exact h'.le
        · simp only [h', decide_false] at hd
          simp only [hd, Bool.false_eq_true, ite_false, WP.spec_ok]
          refine ⟨by simp [referenceValue, h'], ?_⟩
          rintro x y hx hy
          cases hx; cases hy; exact le_rfl
    · simp only [h, decide_false] at hb
      simp only [hb, h, Bool.false_eq_true, ite_false, WP.spec_ok]
      refine ⟨trivial, ?_⟩
      intro x y hx hy
      rw [hx] at hy; cases hy; exact le_rfl
  step with hdeep as ⟨o, ho, hmono⟩
  step with owes_spec { m with gradient_reference := o } ht hhigh hs0 hs as ⟨owes, howes⟩
  rw [← howes]
  have hlast : (if owes = true then ok o else ok core.option.Option.None) ⦃ o1 =>
      o1 = if owes = true then o else none ⦄ := by
    cases owes <;> simp
  step with hlast as ⟨o1, ho1⟩
  have hassert : core.option.Option.is_none_or
      deco_core.model.DecoModel.refresh_gradient_reference.closure.Insts.CoreOpsFunctionFnOnceTupleBarBool
      m.gradient_reference o1 ⦃ r => r = true ⦄ := by
    unfold core.option.Option.is_none_or
    cases hg : m.gradient_reference with
    | none => simp
    | some x =>
      simp only [deco_core.model.DecoModel.refresh_gradient_reference.closure.Insts.CoreOpsFunctionFnOnceTupleBarBool.call_once,
        core.option.Option.is_none_or]
      cases h1 : o1 with
      | none => simp
      | some y =>
        simp only [deco_core.model.DecoModel.refresh_gradient_reference.closure.closure.Insts.CoreOpsFunctionFnOnceTupleBarBool.call_once]
        step as ⟨c, hc⟩
        rw [hc, decide_eq_true_iff]
        rw [h1] at ho1
        cases owes with
        | false => simp at ho1
        | true => exact hmono x y hg (by simpa using ho1.symm)
  step with hassert as ⟨c, hc⟩
  subst hc
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  simp only [WP.spec_ok]
  refine ⟨o1, rfl, ?_⟩
  rw [ho1]
  cases owes with
  | false => simp [referenceValue]
  | true => simp only [ite_true]; exact ho

end DecoLink
