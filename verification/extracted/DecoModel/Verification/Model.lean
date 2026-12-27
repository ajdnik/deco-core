import DecoModel.Verification.Reference
import DecoModel.Verification.Slices
import DecoSpec.FixedOxygenDive

/-!
# Stays and moves

`DecoModel::record` and `record_transit`, the calls a dive is made of, do what
`DecoSpec` says one segment does: to all 32 tensions, to both oxygen clocks and to
the gradient reference. A call that fails leaves the model as it was.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-- What `Environment::new` makes sure of: a surface pressure the model accepts
and one to a hundred metres to the bar, in micrometres. -/
structure EnvironmentValid (e : deco_core.environment.Environment) : Prop where
  surface_pos : 0 ≤ e.surface_pressure.val
  surface_max : e.surface_pressure.val ≤ 2 ^ 44
  water_pos : 0 < e.meters_per_bar.val
  water_max : e.meters_per_bar.val < 2 ^ 32

/-- `water_pressure` is `DecoSpec.waterPressureFx`, held at `i64::MAX`. -/
theorem water_pressure_spec (d mpb : deco_core.units.Meters) (hd : 0 ≤ d.val) (h0 : 0 < mpb.val)
    (h1 : mpb.val < 2 ^ 32) :
    deco_core.environment.water_pressure d mpb ⦃ r =>
      r.val = min (DecoSpec.waterPressureFx d.val mpb.val.toNat) (2 ^ 63 - 1) ∧ 0 ≤ r.val ⦄ := by
  have hd63 : d.val < 2 ^ 63 := by scalar_tac
  have hz : deco_core.units.Meters.ZERO.val = 0 := by simp [deco_core.units.Meters.ZERO]
  unfold deco_core.environment.water_pressure
  step as ⟨size, hsize⟩
  step as ⟨r, hr⟩
  have hper : core.result.Result.unwrap_or r core.num.U32.MAX ⦃ v => v.val = mpb.val.toNat ⦄ := by
    rcases hr with ⟨-, -, v, hv, hv'⟩ | ⟨hbad, -⟩
    · subst hv; simp only [core.result.Result.unwrap_or, WP.spec_ok]; omega
    · omega
  step with hper as ⟨per, hper'⟩
  step as ⟨high, hhigh⟩
  step as ⟨low, hlow⟩
  step as ⟨doubled, hdoubled⟩
  have hwords : high.val * 2 ^ 64 + low.val = d.val.natAbs * 2 ^ 41 := by
    rw [Nat.shiftRight_eq_div_pow] at hhigh
    rw [Nat.shiftLeft_eq, u64_size] at hlow
    omega
  rw [hwords, hper'] at hdoubled
  have hlt : doubled.val < 2 ^ 64 := by scalar_tac
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have h1' : (1#u64 : Std.U64).val = 1 := by simp
  rw [UScalar.val_and, h1', Nat.and_one_is_mod] at hi3
  rw [Nat.shiftRight_eq_div_pow] at hi2
  step with u64_saturating_add_spec as ⟨i4, hi4⟩
  step as ⟨r1, hr1⟩
  have hbits : core.result.Result.unwrap_or r1 core.num.I64.MAX ⦃ v =>
      v.val = min (((doubled.val + 1) / 2 : ℕ) : ℤ) (2 ^ 63 - 1) ⦄ := by
    rcases hr1 with ⟨hfit, v, hv, hv'⟩ | ⟨hbig, hv⟩
    · subst hv; simp only [core.result.Result.unwrap_or, WP.spec_ok]; omega
    · subst hv; simp only [core.result.Result.unwrap_or, WP.spec_ok, i64_max_val]; omega
  step with hbits as ⟨bits, hbits'⟩
  step as ⟨b, hb⟩
  have hn : ¬ d.val < 0 := by omega
  rw [hz] at hb
  simp only [hn, decide_false] at hb
  simp only [hb, Bool.false_eq_true, ite_false, WP.spec_ok]
  refine ⟨?_, by omega⟩
  unfold DecoSpec.waterPressureFx
  rw [hbits', hdoubled]
  rcases hd.eq_or_lt with h | h
  · rw [← h]; simp [DecoSpec.divideWide]
    rw [ite_eq_right (by omega)]; norm_num
  · rw [Int.sign_eq_one_of_pos h, one_mul]

/-- `Environment::ambient_at` is `DecoSpec.ambientFx`, held at `i64::MAX`. -/
@[step]
theorem ambient_at_spec (e : deco_core.environment.Environment) (d : deco_core.units.Meters)
    (he : EnvironmentValid e) (hd : 0 ≤ d.val) :
    deco_core.environment.Environment.ambient_at e d ⦃ r =>
      r.val = min (DecoSpec.ambientFx e.surface_pressure.val e.meters_per_bar.val.toNat d.val)
        (2 ^ 63 - 1) ∧ 0 ≤ r.val ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  unfold deco_core.environment.Environment.ambient_at DecoSpec.ambientFx
    deco_core.units.Bar.Insts.CoreOpsArithAddBarBar.add
  step with water_pressure_spec as ⟨b, hb, hb0⟩
  step with i64_saturating_add_top_spec as ⟨r, hr⟩
  omega

/-! ### Checking a model -/

/-- What `DecoModel::validate` asks of what a model holds: no tension below zero,
no compartment over 16 bar, and no clock below zero. -/
structure Holds (t : deco_core.tissue.Tissues) (o : deco_core.oxygen.OxygenExposure) : Prop where
  tensions : ∀ i, 0 ≤ (entryAt t.n2 i).val ∧ 0 ≤ (entryAt t.he i).val ∧ totalFx t i ≤ 2 ^ 44
  cns : 0 ≤ o.cns_fraction.val
  otu : 0 ≤ o.otu.val

theorem check_pair_spec (n h : deco_core.units.Bar) :
    deco_core.tissue.Tissues.check_pair n h ⦃ r =>
      (r = .Ok () ∧ 0 ≤ n.val ∧ 0 ≤ h.val ∧ n.val + h.val ≤ 2 ^ 44) ∨
        ((∃ e, r = .Err e) ∧ ¬ (0 ≤ n.val ∧ 0 ≤ h.val ∧ n.val + h.val ≤ 2 ^ 44)) ⦄ := by
  unfold deco_core.tissue.Tissues.check_pair
  simp only [nonnegative_eq, bind_ok]
  by_cases hn : 0 ≤ n.val
  swap
  · simp only [hn, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => h.1.elim⟩
  by_cases hh : 0 ≤ h.val
  swap
  · simp only [hn, hh, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => h.2.1.elim⟩
  simp only [hn, hh, ite_true, result_branch_ok, bind_ok,
    deco_core.units.Bar.Insts.CoreOpsArithAddBarBar.add]
  step with i64_saturating_add_top_spec as ⟨b, hb⟩
  step as ⟨m, hm⟩
  step as ⟨c, hc⟩
  rw [hm] at hc
  by_cases hbig : 2 ^ 44 < b.val
  · simp only [hbig, decide_true] at hc
    simp only [hc, ite_true, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, by omega⟩
  · simp only [hbig, decide_false] at hc
    simp only [hc, Bool.false_eq_true, ite_false, WP.spec_ok]
    exact .inl ⟨trivial, by omega⟩

theorem array_slice_get {α : Type} (a : Array α 16#usize) (i : Std.Usize) (h : i.val < 16) :
    (Array.to_slice a).val[i.val]? = some (entryAt a ⟨i.val, h⟩) := by
  simp [entryAt]

theorem check_tensions_spec (n2 he : Array deco_core.units.Bar 16#usize) :
    deco_core.tissue.Tissues.check_tensions n2 he ⦃ r =>
      (r = .Ok () ∧ ∀ i, 0 ≤ (entryAt n2 i).val ∧ 0 ≤ (entryAt he i).val ∧
          (entryAt n2 i).val + (entryAt he i).val ≤ 2 ^ 44) ∨
        ((∃ e, r = .Err e) ∧ ¬ ∀ i, 0 ≤ (entryAt n2 i).val ∧ 0 ≤ (entryAt he i).val ∧
          (entryAt n2 i).val + (entryAt he i).val ≤ 2 ^ 44) ⦄ := by
  unfold deco_core.tissue.Tissues.check_tensions deco_core.tissue.Tissues.check_tensions_loop
  apply loop.spec_decr_nat (fun x => 16 - x.1.start.val)
    (fun x => x.1.end = deco_core.tables.COMPARTMENTS ∧ x.2 = .Ok () ∧ ∀ i : Fin 16,
      i.val < x.1.start.val → 0 ≤ (entryAt n2 i).val ∧ 0 ≤ (entryAt he i).val ∧
        (entryAt n2 i).val + (entryAt he i).val ≤ 2 ^ 44)
  · rintro ⟨⟨s, e⟩, outcome⟩ ⟨he', hok, hdone⟩
    simp only at he' hok hdone ⊢
    subst he' hok
    unfold deco_core.tissue.Tissues.check_tensions_loop.body
    step with range_next as ⟨o, it, hnext⟩
    rcases hnext with ⟨hend, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      rw [compartments_val] at hend
      simp only [WP.spec_ok]
      exact .inl ⟨trivial, fun i => hdone i (by omega)⟩
    · subst ho hit
      rw [compartments_val] at hlt
      simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice, bind_ok,
        core.option.OptionShared0T.copied]
      step with slice_get_spec as ⟨o1, ho1⟩
      rw [array_slice_get _ s hlt] at ho1
      subst ho1
      simp only [core.option.Option.unwrap_or, bind_ok]
      step with slice_get_spec as ⟨o3, ho3⟩
      rw [array_slice_get _ s hlt] at ho3
      subst ho3
      simp only [bind_ok]
      step with check_pair_spec as ⟨r, hr⟩
      rcases hr with ⟨hr, hgood⟩ | ⟨⟨e, hr⟩, hbad⟩
      · subst hr
        simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok]
        refine ⟨trivial, trivial, fun i hi => ?_, by omega⟩
        by_cases his : i.val < s.val
        · exact hdone i his
        · have : i = ⟨s.val, hlt⟩ := Fin.ext (by simp only; omega)
          rw [this]; exact hgood
      · subst hr
        simp only [core.result.Result.is_err, bind_ok, ite_true, WP.spec_ok]
        exact .inr ⟨⟨e, rfl⟩, fun h => hbad (h ⟨s.val, hlt⟩)⟩
  · exact ⟨rfl, rfl, fun i hi => absurd hi (by simp)⟩

/-- `DecoModel::validate` passes exactly the models that hold what they should. -/
theorem validate_spec (m : deco_core.model.DecoModel) :
    deco_core.model.DecoModel.validate m ⦃ r =>
      (r = .Ok () ∧ Holds m.tissues m.oxygen) ∨
        ((∃ e, r = .Err e) ∧ ¬ Holds m.tissues m.oxygen) ⦄ := by
  unfold deco_core.model.DecoModel.validate deco_core.tissue.Tissues.validate
    deco_core.tissue.Tissues.from_tensions
  step with check_tensions_spec as ⟨r, hr⟩
  rcases hr with ⟨hr, hgood⟩ | ⟨⟨e, hr⟩, hbad⟩
  swap
  · subst hr
    simp only [result_branch_err, bind_ok, result_from_residual, core.result.Result.map,
      deco_core.error.computed, core.result.Result.map_err,
      deco_core.error.computed.closure.Insts.CoreOpsFunctionFnOnceTupleEError.call_once, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => hbad h.tensions⟩
  subst hr
  simp only [result_branch_ok, bind_ok, core.result.Result.map, deco_core.error.computed,
    core.result.Result.map_err, deco_core.oxygen.OxygenExposure.validate, nonnegative_eq,
    deco_core.tissue.Tissues.validate.closure.Insts.CoreOpsFunctionFnOnceTupleTissuesTuple.call_once]
  by_cases h1 : 0 ≤ m.oxygen.cns_fraction.val
  swap
  · simp only [h1, ite_false, result_branch_err, bind_ok, result_from_residual,
      deco_core.error.computed.closure.Insts.CoreOpsFunctionFnOnceTupleEError.call_once, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => h1 h.cns⟩
  by_cases h2 : 0 ≤ m.oxygen.otu.val
  swap
  · simp only [h1, h2, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual,
      deco_core.error.computed.closure.Insts.CoreOpsFunctionFnOnceTupleEError.call_once, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => h2 h.otu⟩
  simp only [h1, h2, ite_true, result_branch_ok, bind_ok, WP.spec_ok]
  exact .inl ⟨trivial, hgood, h1, h2⟩

/-! ### Stays and moves -/

/-- `Gas::ppo2`. -/
theorem ppo2_spec (g : deco_core.gas.Gas) (a : deco_core.units.Bar) (hg : g.o2.val ≤ 2 ^ 31) :
    deco_core.gas.Gas.ppo2 g a ⦃ r => r.val = DecoSpec.openPpo2Fx g.o2.val a.val ⦄ := by
  unfold deco_core.gas.Gas.ppo2 DecoSpec.openPpo2Fx
  step as ⟨r, hr⟩
  exact hr

/-- What one segment leaves behind: `step` for each gas of each compartment, from
its half-time in milliseconds; both clocks over the exposures `l`; and the
reference refreshed from the new tensions. Everything else is as it was. -/
structure Stepped (m r : deco_core.model.DecoModel) (step : ℕ → Bool → ℤ → ℤ)
    (l : List DecoSpec.Exposure) : Prop where
  nitrogen : ∀ i, (entryAt r.tissues.n2 i).val =
    step ((nitrogenFigures m.variant).millis i) false (entryAt m.tissues.n2 i).val
  helium : ∀ i, (entryAt r.tissues.he i).val =
    step ((heliumFigures m.variant).millis i) true (entryAt m.tissues.he i).val
  cns : r.oxygen.cns_fraction.val =
    DecoSpec.runExposures (fun s => DecoSpec.cnsStepFx s.stored s.t) l m.oxygen.cns_fraction.val
  otu : r.oxygen.otu.val =
    DecoSpec.runExposures (fun s => DecoSpec.otuStepFx s.stored s.t) l m.oxygen.otu.val
  reference : referenceValue r.gradient_reference =
    DecoSpec.refreshFx m.gradient_factors.low.val m.environment.surface_pressure.val
      (totalFx r.tissues) (blendedAFx r.tissues m.variant) (blendedBFx r.tissues m.variant)
      (owesFx m.environment.surface_pressure.val m.gradient_factors.high.val (totalFx r.tissues)
        (blendedAFx r.tissues m.variant) (blendedBFx r.tissues m.variant))
      (referenceValue m.gradient_reference)
  environment : r.environment = m.environment
  variant : r.variant = m.variant
  factors : r.gradient_factors = m.gradient_factors

/-- A model as the public API leaves it. Every call keeps it so. -/
structure ModelValid (m : deco_core.model.DecoModel) : Prop where
  holds : Holds m.tissues m.oxygen
  environment : EnvironmentValid m.environment
  low : m.gradient_factors.low.val ≤ 2 ^ 31
  high : m.gradient_factors.high.val ≤ 2 ^ 31
  reference : ∀ r ∈ referenceValue m.gradient_reference, 0 ≤ r ∧ r ≤ 2 ^ 44

theorem Holds.bounds {t : deco_core.tissue.Tissues} {o : deco_core.oxygen.OxygenExposure}
    (h : Holds t o) (i : Fin 16) :
    (0 ≤ (entryAt t.n2 i).val ∧ (entryAt t.n2 i).val ≤ 2 ^ 44) ∧
      0 ≤ (entryAt t.he i).val ∧ (entryAt t.he i).val ≤ 2 ^ 44 := by
  have := h.tensions i
  unfold totalFx at this
  omega

theorem Holds.bounded {t : deco_core.tissue.Tissues} {o : deco_core.oxygen.OxygenExposure}
    (h : Holds t o) : Bounded t := by
  intro i
  have := h.bounds i
  constructor <;> rw [abs_le] <;> omega

theorem inspiredFx_bound (a : ℤ) (s : ℕ) (hs : s ≤ 2 ^ 31) (h0 : -2 ^ 44 ≤ a) (h1 : a ≤ 2 ^ 44) :
    |DecoSpec.inspiredFx a s| ≤ 2 ^ 45 := by
  unfold DecoSpec.inspiredFx
  exact_mod_cast portionFx_abs _ s (2 ^ 45) hs
    (by rw [abs_le]; unfold DecoSpec.vapourFx; push_cast; omega)

/-- A step from a tension the model accepts stays within 128 bar, whatever the time. -/
theorem fxStep_bound (P A E : ℤ) (t h : ℕ) (hh : 0 < h) (hh1 : h ≤ 2 ^ 26)
    (ht : A = E ∨ t ≤ 2 ^ 50) (h0 : 0 ≤ P) (h1 : P ≤ 2 ^ 44) (hA : |A| ≤ 2 ^ 45)
    (hE : |E| ≤ 2 ^ 45) : |DecoSpec.fxStep P A E t h| ≤ 2 ^ 47 := by
  have hA' := abs_le.mp hA
  have hE' := abs_le.mp hE
  unfold DecoSpec.fxStep
  split_ifs with ht0
  · rw [abs_le]; omega
  have hu := (DecoSpec.uptakeOf_error t h hh).1
  have b1 := abs_le.mp (scaleFx_abs (A - P) _ (2 ^ 44 + 2 ^ 45) hu (by rw [abs_le]; push_cast; omega))
  have b2 : |DecoSpec.scaleFx (E - A) (DecoSpec.rampOf t h)| ≤ ((2 ^ 46 : ℕ) : ℤ) := by
    rcases ht with ht | ht
    · subst ht; rw [sub_self, DecoSpec.scaleFx_zero]; norm_num
    · exact scaleFx_abs _ _ _ (DecoSpec.rampOf_error t h (by omega) ht hh hh1).1
        (by rw [abs_le]; push_cast; omega)
  have b2' := abs_le.mp b2
  push_cast at b1 b2'
  rw [abs_le]; omega

theorem millis_range (v : deco_core.tables.Variant) (i : Fin 16) :
    (0 < (nitrogenFigures v).millis i ∧ (nitrogenFigures v).millis i ≤ 2 ^ 26) ∧
      0 < (heliumFigures v).millis i ∧ (heliumFigures v).millis i ≤ 2 ^ 26 := by
  cases v <;> fin_cases i <;> decide

theorem gasShare_false (g : deco_core.gas.Gas) :
    DecoSpec.gasShare false g.o2.val g.he.val = nitrogenShare g := rfl

theorem gasShare_true (g : deco_core.gas.Gas) :
    DecoSpec.gasShare true g.o2.val g.he.val = g.he.val := rfl

/-- `hold_unchecked`. -/
theorem hold_spec (m : deco_core.model.DecoModel) (hm : ModelValid m) (P : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (g : deco_core.gas.Gas) (hg : GasValid g) (h0 : 0 ≤ P.val)
    (h1 : P.val ≤ 2 ^ 44) (x : ℝ) :
    deco_core.model.DecoModel.hold_unchecked m P t g ⦃ r =>
      Stepped m r (fun h helium T =>
          let inspired := DecoSpec.inspiredFx P.val (DecoSpec.gasShare helium g.o2.val g.he.val)
          DecoSpec.fxStep T inspired inspired t.val.toNat h)
        [⟨DecoSpec.openPpo2Fx g.o2.val P.val, x, t.val.toNat⟩] ⦄ := by
  have hg' : g.o2.val + g.he.val ≤ 2 ^ 31 := hg
  have hmod := hm.holds.bounded.moderate
  unfold deco_core.model.DecoModel.hold_unchecked
  step with constant_depth_spec m.tissues P g t m.variant (fun i => (hmod i).1)
    (fun i => (hmod i).2) (by rw [abs_le]; omega) hg as ⟨t', ht'⟩
  step with ppo2_spec as ⟨b, hb⟩
  step with expose_spec as ⟨o', hcns, hotu⟩
  have hbound : Bounded t' := by
    intro i
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hm.holds.bounds i
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := millis_range m.variant i
    have hn := inspiredFx_bound P.val (nitrogenShare g) (by unfold nitrogenShare; omega) (by omega) h1
    have hh := inspiredFx_bound P.val g.he.val (by omega) (by omega) h1
    rw [(ht' i).1, (ht' i).2]
    exact ⟨fxStep_bound _ _ _ _ _ k1 k2 (.inl rfl) a1 a2 hn hn,
      fxStep_bound _ _ _ _ _ k3 k4 (.inl rfl) b1 b2 hh hh⟩
  step with refresh_spec { m with tissues := t', oxygen := o' } hbound hm.low hm.high
    hm.environment.surface_pos hm.environment.surface_max as ⟨r, gr, hr, href⟩
  subst hr
  exact ⟨fun i => (ht' i).1, fun i => (ht' i).2, by rw [← hb]; exact hcns,
    by rw [← hb]; exact hotu, href, rfl, rfl, rfl⟩

/-- `ramp_unchecked`. -/
theorem ramp_spec (m : deco_core.model.DecoModel) (hm : ModelValid m) (P Q : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (g : deco_core.gas.Gas) (hg : GasValid g) (h0 : 0 ≤ P.val)
    (h1 : P.val ≤ 2 ^ 44) (h2 : 0 ≤ Q.val) (h3 : Q.val ≤ 2 ^ 44) (ht : 0 ≤ t.val)
    (ht1 : t.val ≤ 2 ^ 50) (G : ℝ → ℝ) (x y : ℝ) :
    deco_core.model.DecoModel.ramp_unchecked m P Q t g ⦃ r =>
      Stepped m r (fun h helium T =>
          DecoSpec.fxStep T (DecoSpec.inspiredFx P.val (DecoSpec.gasShare helium g.o2.val g.he.val))
            (DecoSpec.inspiredFx Q.val (DecoSpec.gasShare helium g.o2.val g.he.val)) t.val.toNat h)
        (DecoSpec.sliceExposures (DecoSpec.openPpo2Fx g.o2.val) G P.val Q.val x y t.val.toNat) ⦄ := by
  have hg' : g.o2.val + g.he.val ≤ 2 ^ 31 := hg
  have hmod := hm.holds.bounded.moderate
  unfold deco_core.model.DecoModel.ramp_unchecked
  step with transit_spec m.tissues P Q g t m.variant (fun i => (hmod i).1)
    (fun i => (hmod i).2) (by rw [abs_le]; omega) (by rw [abs_le]; omega) hg as ⟨t', ht'⟩
  have hf : GivesPpo2 deco_core.model.DecoModel.ramp_unchecked.closure.Insts.CoreOpsFunctionFnTupleBarBar
      g (DecoSpec.openPpo2Fx g.o2.val) := by
    intro a ha
    simp only [deco_core.model.DecoModel.ramp_unchecked.closure.Insts.CoreOpsFunctionFnTupleBarBar.call]
    step with ppo2_spec as ⟨r, hr⟩
    refine ⟨hr, ?_⟩
    rw [hr]
    have : |DecoSpec.openPpo2Fx g.o2.val a.val| ≤ ((2 ^ 59 : ℕ) : ℤ) :=
      portionFx_abs a.val g.o2.val (2 ^ 59) (by omega) (by exact_mod_cast ha)
    push_cast at this
    omega
  step with charge_slices_spec _ g _ hf m.oxygen P Q t (by rw [abs_le]; omega)
    (by rw [abs_le]; omega) ht (by omega) G x y as ⟨o', hcns, hotu⟩
  have hbound : Bounded t' := by
    intro i
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hm.holds.bounds i
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := millis_range m.variant i
    have hs : nitrogenShare g ≤ 2 ^ 31 := by unfold nitrogenShare; omega
    have hn := inspiredFx_bound P.val _ hs (by omega) h1
    have hn' := inspiredFx_bound Q.val _ hs (by omega) h3
    have hh := inspiredFx_bound P.val g.he.val (by omega) (by omega) h1
    have hh' := inspiredFx_bound Q.val g.he.val (by omega) (by omega) h3
    rw [(ht' i).1, (ht' i).2]
    exact ⟨fxStep_bound _ _ _ _ _ k1 k2 (.inr (by omega)) a1 a2 hn hn',
      fxStep_bound _ _ _ _ _ k3 k4 (.inr (by omega)) b1 b2 hh hh'⟩
  step with refresh_spec { m with tissues := t', oxygen := o' } hbound hm.low hm.high
    hm.environment.surface_pos hm.environment.surface_max as ⟨r, gr, hr, href⟩
  subst hr
  exact ⟨fun i => (ht' i).1, fun i => (ht' i).2, hcns, hotu, href, rfl, rfl, rfl⟩

/-- The refreshed reference stays between zero and 16 bar. -/
theorem refreshed_range {m : deco_core.model.DecoModel} (hm : ModelValid m)
    {t : deco_core.tissue.Tissues} (ht : ∀ i, totalFx t i ≤ 2 ^ 44) {new : Option ℤ}
    (h : new = DecoSpec.refreshFx m.gradient_factors.low.val m.environment.surface_pressure.val
      (totalFx t) (blendedAFx t m.variant) (blendedBFx t m.variant)
      (owesFx m.environment.surface_pressure.val m.gradient_factors.high.val (totalFx t)
        (blendedAFx t m.variant) (blendedBFx t m.variant))
      (referenceValue m.gradient_reference)) : ∀ r ∈ new, 0 ≤ r ∧ r ≤ 2 ^ 44 := by
  intro x hx
  rw [h] at hx
  have hs0 := hm.environment.surface_pos
  have hs1 := hm.environment.surface_max
  have hd := deepestFx_le m.gradient_factors.low.val m.environment.surface_pressure.val (2 ^ 44)
    (totalFx t) (blendedAFx t m.variant) (blendedBFx t m.variant) hs1 ht
  have hold := hm.reference
  unfold DecoSpec.refreshFx at hx
  simp only at hx
  generalize DecoSpec.deepestFx _ _ _ _ _ = deepest at hx hd
  generalize referenceValue m.gradient_reference = old at hx hold
  split at hx
  · split at hx
    · split at hx
      · split at hx
        · simp only [Option.mem_def, Option.some.injEq] at hx; omega
        · exact hold x hx
      · simp only [Option.mem_def, Option.some.injEq] at hx; omega
    · exact hold x hx
  · simp at hx

/-- A step the model's own check passes leaves a valid model. -/
theorem Stepped.valid {m r : deco_core.model.DecoModel} {step : ℕ → Bool → ℤ → ℤ}
    {l : List DecoSpec.Exposure} (h : Stepped m r step l) (hm : ModelValid m)
    (hr : Holds r.tissues r.oxygen) : ModelValid r :=
  ⟨hr, h.environment ▸ hm.environment, h.factors ▸ hm.low, h.factors ▸ hm.high,
    refreshed_range hm (fun i => (hr.tensions i).2.2) h.reference⟩

/-! ### The public calls -/

/-- `r` is `m` after one segment of a dive, as `DecoSpec` computes it. -/
def AfterSegment (m r : deco_core.model.DecoModel) (s : DecoSpec.Segment) : Prop :=
  Stepped m r (fun h helium => DecoSpec.segmentFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat h helium s)
    (DecoSpec.segmentExposures m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat s)

/-- The model accepts a depth: the pressure there is above zero and at most 16 bar. -/
def Accepted (m : deco_core.model.DecoModel) (d : deco_core.units.Meters) : Prop :=
  0 < DecoSpec.ambientFx m.environment.surface_pressure.val m.environment.meters_per_bar.val.toNat
      d.val ∧
    DecoSpec.ambientFx m.environment.surface_pressure.val m.environment.meters_per_bar.val.toNat
      d.val ≤ 2 ^ 44

/-- What a call that records a segment may do. It returns `Ok`, and the model is the
old one after the segment, or untouched if that took no time; or it returns an
error, and the model is untouched. `Refused` says when it may return an error. -/
def Recorded (m : deco_core.model.DecoModel) (s : DecoSpec.Segment) (Refused : Prop)
    (outcome : core.result.Result Unit deco_core.error.Error) (r : deco_core.model.DecoModel) :
    Prop :=
  (outcome = .Ok () ∧ ¬ Refused ∧ ModelValid r ∧
      ((s.duration = 0 ∧ r = m) ∨ (0 < s.duration ∧ AfterSegment m r s))) ∨
    ((∃ e, outcome = .Err e) ∧ r = m ∧
      (Refused ∨ ∃ next, AfterSegment m next s ∧ ¬ Holds next.tissues next.oxygen))

theorem minutes_eq_zero (t : deco_core.units.Minutes) :
    deco_core.units.Minutes.Insts.CoreCmpPartialEqMinutes.eq t deco_core.units.Minutes.ZERO =
      ok (decide (t.val = 0)) := by
  have h0 : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.units.Minutes.Insts.CoreCmpPartialEqMinutes.eq
  congr 1
  rw [decide_eq_decide, ← h0]
  exact ⟨fun h => by rw [h], fun h => IScalar.eq_of_val_eq h⟩

/-- `DecoModel::record`: a stay at one depth. -/
theorem record_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (t : deco_core.units.Minutes) (g : deco_core.gas.Gas)
    (hg : GasValid g) :
    deco_core.model.DecoModel.record m d t g ⦃ outcome r =>
      Recorded m (.stay d.val g.o2.val g.he.val t.val.toNat)
        (d.val < 0 ∨ t.val < 0 ∨ (t.val ≠ 0 ∧ ¬ Accepted m d)) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.record
  simp only [nonnegative_eq, bind_ok]
  by_cases hd : 0 ≤ d.val
  swap
  · simp only [hd, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inl (by omega))⟩
  by_cases ht : 0 ≤ t.val
  swap
  · simp only [hd, ht, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inl (by omega)))⟩
  simp only [hd, ht, ite_true, result_branch_ok, bind_ok, minutes_eq_zero]
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true, WP.spec_ok]
    exact .inl ⟨rfl, by omega, hm, .inl ⟨by simp [DecoSpec.Segment.duration], rfl⟩⟩
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step with ambient_at_spec m.environment d hm.environment hd as ⟨P, hP, hP0⟩
  simp only [pressure_eq, bind_ok]
  by_cases ha : 0 < P.val ∧ P.val ≤ 2 ^ 44
  swap
  · simp only [ha, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    refine .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr ⟨ht0, ?_⟩))⟩
    unfold Accepted; omega
  simp only [ha, and_self, ite_true, result_branch_ok, bind_ok]
  replace hP : DecoSpec.ambientFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d.val = P.val := by omega
  step as ⟨c, hc⟩
  have hc' : c = true := by rw [hc, hz]; simp; omega
  subst hc'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  have hnext : deco_core.model.DecoModel.record_unchecked m d t g ⦃ r =>
      AfterSegment m r (.stay d.val g.o2.val g.he.val t.val.toNat) ⦄ := by
    unfold deco_core.model.DecoModel.record_unchecked
    step with ambient_at_spec m.environment d hm.environment hd as ⟨P', hP', hP0'⟩
    replace hP' : DecoSpec.ambientFx m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat d.val = P'.val := by omega
    step with hold_spec m hm P' t g hg hP0' (by omega) (DecoSpec.openPpo2 ((g.o2.val : ℝ) / 2 ^ 31)
      (DecoSpec.realAmbient m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat d.val)) as ⟨r, hr⟩
    rw [← hP'] at hr
    exact hr
  step with hnext as ⟨next, hafter⟩
  step with validate_spec as ⟨v, hv⟩
  rcases hv with ⟨hv, hholds⟩ | ⟨⟨e, hv⟩, hbad⟩
  · subst hv
    simp only [result_branch_ok, bind_ok, WP.spec_ok]
    refine .inl ⟨rfl, ?_, hafter.valid hm hholds, .inr ⟨?_, hafter⟩⟩
    · unfold Accepted; omega
    · simp only [DecoSpec.Segment.duration]; omega
  · subst hv
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inr ⟨next, hafter, hbad⟩⟩

/-- `DecoModel::record_transit`: a depth change at a steady rate. -/
theorem record_transit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d₁ d₂ : deco_core.units.Meters) (t : deco_core.units.Minutes) (g : deco_core.gas.Gas)
    (hg : GasValid g) (htop : t.val ≤ 2 ^ 50) :
    deco_core.model.DecoModel.record_transit m d₁ d₂ t g ⦃ outcome r =>
      Recorded m (.move d₁.val d₂.val g.o2.val g.he.val t.val.toNat)
        (d₁.val < 0 ∨ d₂.val < 0 ∨ t.val < 0 ∨ (t.val = 0 ∧ d₁ ≠ d₂) ∨
          (t.val ≠ 0 ∧ ¬ (Accepted m d₁ ∧ Accepted m d₂))) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.record_transit
  simp only [nonnegative_eq, bind_ok]
  by_cases hd₁ : 0 ≤ d₁.val
  swap
  · simp only [hd₁, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inl (by omega))⟩
  by_cases hd₂ : 0 ≤ d₂.val
  swap
  · simp only [hd₁, hd₂, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inl (by omega)))⟩
  by_cases ht : 0 ≤ t.val
  swap
  · simp only [hd₁, hd₂, ht, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inl (by omega))))⟩
  simp only [hd₁, hd₂, ht, ite_true, result_branch_ok, bind_ok, minutes_eq_zero,
    deco_core.units.Meters.Insts.CoreCmpPartialEqMeters.eq]
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true]
    by_cases hsame : d₁ = d₂
    · simp only [hsame, decide_true, ite_true, WP.spec_ok]
      refine .inl ⟨rfl, ?_, hm, .inl ⟨by simp [DecoSpec.Segment.duration], rfl⟩⟩
      simp; omega
    · simp only [hsame, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inr (.inl ⟨trivial, hsame⟩))))⟩
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step with ambient_at_spec m.environment d₁ hm.environment hd₁ as ⟨P, hP, hP0⟩
  simp only [pressure_eq, bind_ok]
  by_cases ha : 0 < P.val ∧ P.val ≤ 2 ^ 44
  swap
  · simp only [ha, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    refine .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inr (.inr ⟨ht0, ?_⟩))))⟩
    unfold Accepted; omega
  simp only [ha, and_self, ite_true, result_branch_ok, bind_ok]
  replace hP : DecoSpec.ambientFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d₁.val = P.val := by omega
  step with ambient_at_spec m.environment d₂ hm.environment hd₂ as ⟨Q, hQ, hQ0⟩
  by_cases hb : 0 < Q.val ∧ Q.val ≤ 2 ^ 44
  swap
  · simp only [hb, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    refine .inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inr (.inr ⟨ht0, ?_⟩))))⟩
    unfold Accepted; omega
  simp only [hb, and_self, ite_true, result_branch_ok, bind_ok]
  replace hQ : DecoSpec.ambientFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d₂.val = Q.val := by omega
  step as ⟨c, hc⟩
  have hc' : c = true := by rw [hc, hz]; simp; omega
  subst hc'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  have hnext : deco_core.model.DecoModel.record_transit_unchecked m d₁ d₂ t g ⦃ r =>
      AfterSegment m r (.move d₁.val d₂.val g.o2.val g.he.val t.val.toNat) ⦄ := by
    unfold deco_core.model.DecoModel.record_transit_unchecked
    step with ambient_at_spec m.environment d₁ hm.environment hd₁ as ⟨P', hP', hP0'⟩
    replace hP' : DecoSpec.ambientFx m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat d₁.val = P'.val := by omega
    step with ambient_at_spec m.environment d₂ hm.environment hd₂ as ⟨Q', hQ', hQ0'⟩
    replace hQ' : DecoSpec.ambientFx m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat d₂.val = Q'.val := by omega
    step with ramp_spec m hm P' Q' t g hg hP0' (by omega) hQ0' (by omega) ht htop
      (DecoSpec.openPpo2 ((g.o2.val : ℝ) / 2 ^ 31))
      (DecoSpec.realAmbient m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat d₁.val)
      (DecoSpec.realAmbient m.environment.surface_pressure.val
        m.environment.meters_per_bar.val.toNat d₂.val) as ⟨r, hr⟩
    rw [← hP', ← hQ'] at hr
    exact hr
  step with hnext as ⟨next, hafter⟩
  step with validate_spec as ⟨v, hv⟩
  rcases hv with ⟨hv, hholds⟩ | ⟨⟨e, hv⟩, hbad⟩
  · subst hv
    simp only [result_branch_ok, bind_ok, WP.spec_ok]
    refine .inl ⟨rfl, ?_, hafter.valid hm hholds, .inr ⟨?_, hafter⟩⟩
    · unfold Accepted
      rintro (h | h | h | h | ⟨-, h⟩)
      · omega
      · omega
      · omega
      · exact h.1.elim
      · exact h ⟨by omega, by omega⟩
    · simp only [DecoSpec.Segment.duration]; omega
  · subst hv
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, rfl, .inr ⟨next, hafter, hbad⟩⟩

/-- `ceiling_pressure` of any model the public API leaves: the highest ceiling of
the 16 compartments, each searched for as `DecoSpec` does. -/
theorem ceiling_spec (m : deco_core.model.DecoModel) (hm : ModelValid m) :
    deco_core.model.DecoModel.ceiling_pressure m ⦃ r =>
      r.val = ceilingPressureFx m.gradient_factors.low.val m.gradient_factors.high.val
        (referenceFx m) m.environment.surface_pressure.val (totalFx m.tissues)
        (blendedAFx m.tissues m.variant) (blendedBFx m.tissues m.variant) ⦄ := by
  have hs := hm.environment.surface_max
  refine ceiling_pressure_spec m hm.holds.bounded (fun i => (hm.holds.tensions i).2.2) hm.low
    hm.high (by omega) ?_
  unfold referenceFx
  have h := hm.reference
  cases hr : referenceValue m.gradient_reference with
  | none => simp only [Option.getD_none]; omega
  | some x => have := h x hr; simp only [Option.getD_some]; omega

end DecoLink
