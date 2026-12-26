import DecoModel.Verification.Oxygen
import DecoModel.Verification.Tissue
import DecoSpec.FixedOxygenDive

/-!
# The oxygen clocks over a depth change

`charge_slices` of `src/model.rs` charges both clocks over
`DecoSpec.sliceExposures`.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### Slices of a depth change -/

/-- Rounding a pressure range up to whole slices, in `ℤ` as the code does and in `ℕ`. -/
theorem whole_slices (N : ℕ) :
    min (max (((N : ℤ) + 54975581388) / 54975581389).toNat 1) 64 =
      min (max ((N + ((54975581389 : ℤ).toNat - 1)) / (54975581389 : ℤ).toNat) 1) 64 := by
  have h : ((N : ℤ) + 54975581388) / 54975581389 = ((N + 54975581388) / 54975581389 : ℕ) := by
    push_cast; rfl
  rw [h, Int.toNat_natCast]
  rfl

/-- `oxygen_slices` is `DecoSpec.slicesFx`. -/
theorem oxygen_slices_spec (p q : deco_core.units.Bar) (hp : |p.val| ≤ 2 ^ 60)
    (hq : |q.val| ≤ 2 ^ 60) :
    deco_core.model.oxygen_slices p q ⦃ r => r.val = DecoSpec.slicesFx p.val q.val ⦄ := by
  have hp' := abs_le.mp hp
  have hq' := abs_le.mp hq
  have h50 : DecoSpec.millibarFx 50 = 54975581389 := by decide
  have h64 : deco_core.model.MAX_OXYGEN_SLICES.val = 64 := by simp [deco_core.model.MAX_OXYGEN_SLICES]
  have h1 : (1#u32 : Std.U32).val = 1 := by simp
  have h1' : (1#i64 : Std.I64).val = 1 := by simp
  unfold deco_core.model.oxygen_slices deco_core.model.OXYGEN_SLICE
    deco_core.units.Bar.from_millibar
  step as ⟨d, hd⟩
  step with i64_saturating_abs_spec as ⟨range, hrange⟩
  step with binary_spec as ⟨slice, hslice⟩
  replace hslice : slice.val = 54975581389 := by rw [hslice]; norm_num
  step as ⟨i, hi⟩
  have habs : 0 ≤ range.val ∧ range.val ≤ 2 ^ 61 := by
    rw [hrange]; exact ⟨abs_nonneg _, abs_le.mpr (by omega)⟩
  step as ⟨sum, hsum⟩
  step as ⟨whole, hwhole⟩
  replace hwhole : whole.val = (range.val + 54975581388) / 54975581389 := by
    rw [hwhole, Int.tdiv_eq_ediv_of_nonneg (by omega), hsum, hi, hslice]; norm_num
  step as ⟨r, hr⟩
  have hcap : core.result.Result.unwrap_or r deco_core.model.MAX_OXYGEN_SLICES ⦃ u =>
      min (max u.val 1) 64 = min (max whole.val.toNat 1) 64 ⦄ := by
    rcases hr with ⟨-, -, u, hu, hu'⟩ | ⟨hbig, hu⟩
    · subst hu; simp only [core.result.Result.unwrap_or, WP.spec_ok]
      rw [show u.val = whole.val.toNat by omega]
    · subst hu; simp only [core.result.Result.unwrap_or, WP.spec_ok, h64]; omega
  step with hcap as ⟨u, hu⟩
  step with u32_clamp_spec as ⟨slices, hslices⟩
  rw [h64, hu] at hslices
  unfold core.ops.range.RangeInclusive.new
  refine spec_ok_bind ?_
  have hin : core.ops.range.RangeInclusive.contains core.U32.Insts.CoreCmpPartialOrdU32
      core.U32.Insts.CoreCmpPartialOrdU32 core.U32.Insts.CoreCmpPartialOrdU32
      { start_ := 1#u32, end_ := deco_core.model.MAX_OXYGEN_SLICES, exhausted := false } slices
      ⦃ b => b = true ⦄ := by
    have hs1 : 1 ≤ slices.val := by omega
    have hs2 : slices.val ≤ 64 := by omega
    unfold core.ops.range.RangeInclusive.contains
      core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound
      core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound
      core.ops.range.after_start core.ops.range.before_end core.ops.range.bound_le
    simp [u32_le_eq, h64, hs1, hs2]
  step with hin as ⟨b, hb⟩
  subst hb
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  simp only [WP.spec_ok]
  rw [hslices]
  unfold DecoSpec.slicesFx
  rw [h50, hwhole]
  have : range.val = ((q.val - p.val).natAbs : ℤ) := by rw [hrange, hd, Int.natCast_natAbs]
  rw [this]
  exact whole_slices _

/-- What `charge_slices` needs of the closure that gives the oxygen pressure. -/
def GivesPpo2 {F : Type} (inst : core.ops.function.Fn F deco_core.units.Bar deco_core.units.Bar)
    (ppo2 : F) (f : ℤ → ℤ) : Prop :=
  ∀ a : deco_core.units.Bar, |a.val| ≤ 2 ^ 59 → inst.call ppo2 a ⦃ r =>
    r.val = f a.val ∧ |r.val| ≤ 2 ^ 60 ⦄

theorem runExposures_append {α : Type} (step : DecoSpec.Exposure → α → α) :
    ∀ (l l' : List DecoSpec.Exposure) (c : α),
      DecoSpec.runExposures step (l ++ l') c = DecoSpec.runExposures step l'
        (DecoSpec.runExposures step l c)
  | [], _, _ => rfl
  | s :: l, l', c => by
    simp only [List.cons_append, DecoSpec.runExposures]; exact runExposures_append step l l' _

/-- `until`, the milliseconds gone by after `i` slices. -/
theorem until_spec {F : Type}
    (inst : core.ops.function.Fn F deco_core.units.Bar deco_core.units.Bar) (t n i : Std.I64)
    (ht : 0 ≤ t.val) (ht1 : t.val ≤ 2 ^ 56) (hn : 0 < n.val) (hi : 0 ≤ i.val) (hi1 : i.val ≤ 64) :
    deco_core.model.charge_slices.closure.Insts.CoreOpsFunctionFnTupleI64I64.call inst (t, n) i
      ⦃ r => r.val = ((t.val.toNat * i.val.toNat / n.val.toNat : ℕ) : ℤ) ⦄ := by
  have h0 : 0 ≤ t.val * i.val := mul_nonneg ht hi
  have h1 : t.val * i.val ≤ 2 ^ 56 * 64 := mul_le_mul ht1 hi1 hi (by norm_num)
  unfold deco_core.model.charge_slices.closure.Insts.CoreOpsFunctionFnTupleI64I64.call
  step with i64_saturating_mul_spec as ⟨x, hx⟩
  step with i64_checked_div_spec as ⟨o, q, ho, hq⟩
  subst ho
  simp only [core.option.Option.unwrap_or, WP.spec_ok]
  rw [hq, hx]
  push_cast
  rw [Int.toNat_of_nonneg ht, Int.toNat_of_nonneg hi, Int.toNat_of_nonneg hn.le]

/-- `charge_slices` runs both clocks over `DecoSpec.sliceExposures`. The real
pressures of those exposures play no part, so any will do. -/
theorem charge_slices_spec {F : Type}
    (inst : core.ops.function.Fn F deco_core.units.Bar deco_core.units.Bar) (ppo2 : F) (f : ℤ → ℤ)
    (hf : GivesPpo2 inst ppo2 f) (clocks : deco_core.oxygen.OxygenExposure)
    (p q : deco_core.units.Bar) (t : deco_core.units.Minutes) (hp : |p.val| ≤ 2 ^ 48)
    (hq : |q.val| ≤ 2 ^ 48) (ht : 0 ≤ t.val) (ht1 : t.val ≤ 2 ^ 56) (G : ℝ → ℝ) (x y : ℝ) :
    deco_core.model.charge_slices inst clocks (p, q) t ppo2 ⦃ r =>
      r.cns_fraction.val = DecoSpec.runExposures (fun s => DecoSpec.cnsStepFx s.stored s.t)
        (DecoSpec.sliceExposures f G p.val q.val x y t.val.toNat) clocks.cns_fraction.val ∧
      r.otu.val = DecoSpec.runExposures (fun s => DecoSpec.otuStepFx s.stored s.t)
        (DecoSpec.sliceExposures f G p.val q.val x y t.val.toNat) clocks.otu.val ⦄ := by
  have hp' := abs_le.mp hp
  have hq' := abs_le.mp hq
  have h0 : (0#i64 : Std.I64).val = 0 := by simp
  have h1 : (1#i64 : Std.I64).val = 1 := by simp
  have h2 : (2#i64 : Std.I64).val = 2 := by simp
  unfold deco_core.model.charge_slices DecoSpec.sliceExposures
  step with hf p (by omega) as ⟨op, hop, hop'⟩
  step with hf q (by omega) as ⟨oq, hoq, hoq'⟩
  step with oxygen_slices_spec as ⟨k, hk⟩
  rw [hop, hoq] at hk
  obtain ⟨hk1, hk2⟩ := DecoSpec.slicesFx_range (f p.val) (f q.val)
  rw [← hk] at hk1 hk2 ⊢
  step as ⟨n, hn⟩
  step as ⟨twice, htwice⟩
  set piece : ℕ → DecoSpec.Exposure := fun i =>
    { stored := f (p.val + ((q.val - p.val) * (2 * i + 1)).tdiv (2 * k.val))
      real := G (x + (y - x) * ((2 * i + 1) / (2 * k.val)))
      t := t.val.toNat * (i + 1) / k.val - t.val.toNat * i / k.val } with hpiece
  have hloop : deco_core.model.charge_slices_loop inst { start := 0#i64, «end» := n } clocks t ppo2
      p q n twice ⦃ r =>
      r.cns_fraction.val = DecoSpec.runExposures (fun s => DecoSpec.cnsStepFx s.stored s.t)
        ((List.range k.val).map piece) clocks.cns_fraction.val ∧
      r.otu.val = DecoSpec.runExposures (fun s => DecoSpec.otuStepFx s.stored s.t)
        ((List.range k.val).map piece) clocks.otu.val ⦄ := by
    unfold deco_core.model.charge_slices_loop
    apply loop.spec_decr_nat (fun z => (n.val - z.1.start.val).toNat)
      (fun z => z.1.end = n ∧ 0 ≤ z.1.start.val ∧ z.1.start.val ≤ n.val ∧
        z.2.cns_fraction.val = DecoSpec.runExposures (fun s => DecoSpec.cnsStepFx s.stored s.t)
          ((List.range z.1.start.val.toNat).map piece) clocks.cns_fraction.val ∧
        z.2.otu.val = DecoSpec.runExposures (fun s => DecoSpec.otuStepFx s.stored s.t)
          ((List.range z.1.start.val.toNat).map piece) clocks.otu.val)
    · rintro ⟨⟨s, e⟩, now⟩ ⟨he, hs0, hsn, hcns, hotu⟩
      simp only at he hs0 hsn hcns hotu ⊢
      subst he
      unfold deco_core.model.charge_slices_loop.body
      step with range_next_i64 as ⟨o, it, hnext⟩
      rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, m, hm, ho, hit⟩
      · subst ho
        simp only [WP.spec_ok]
        rw [show k.val = s.val.toNat by omega]
        exact ⟨hcns, hotu⟩
      · subst ho hit
        simp only
        obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hs0
        step as ⟨i2, hi2⟩
        step as ⟨middle, hmiddle⟩
        step as ⟨d, hd⟩
        have hprod : |d.val * middle.val| ≤ 2 ^ 49 * 128 := by
          rw [abs_mul]
          exact mul_le_mul (by rw [abs_le]; omega) (by rw [abs_le]; omega) (abs_nonneg _) (by norm_num)
        have hprod' := abs_le.mp hprod
        step with i64_saturating_mul_spec as ⟨i3, hi3⟩
        step with i64_checked_div_trunc_spec as ⟨along, w, hw, hwv⟩
        subst hw
        have hwb : |w.val| ≤ 2 ^ 56 := by
          rw [hwv, hi3, ← Int.natCast_natAbs, Int.natAbs_tdiv]
          have : Nat.div (d.val * middle.val).natAbs twice.val.natAbs ≤ (d.val * middle.val).natAbs :=
            Nat.div_le_self _ _
          omega
        have hwb' := abs_le.mp hwb
        simp only [core.option.Option.unwrap_or]
        refine spec_ok_bind ?_
        step as ⟨ambient, hambient⟩
        step as ⟨i5, hi5⟩
        step with until_spec inst t e i5 ht ht1 as ⟨u1, hu1⟩
        step with until_spec inst t e s ht ht1 as ⟨u0, hu0⟩
        have hmono : t.val.toNat * s.val.toNat / e.val.toNat ≤
            t.val.toNat * i5.val.toNat / e.val.toNat :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
        step as ⟨slice, hslice⟩
        step with hf ambient (by rw [abs_le]; omega) as ⟨b1, hb1, _hb⟩
        step with expose_spec as ⟨r, hr1, hr2⟩
        have hstored : b1.val = (piece j).stored := by
          rw [hb1, hambient, hwv, hi3, hd, hmiddle, hi2, htwice, hn, hj, hpiece]
          simp only
          rw [mul_comm (j : ℤ) 2, mul_comm ((k.val : ℕ) : ℤ) 2]
        have htime : slice.val.toNat = (piece j).t := by
          rw [hslice, hu1, hu0, hpiece, show i5.val.toNat = j + 1 by omega,
            show s.val.toNat = j by omega, show e.val.toNat = k.val by omega]
          simp only
          omega
        have hlist : (List.range m.val.toNat).map piece =
            (List.range s.val.toNat).map piece ++ [piece j] := by
          rw [show m.val.toNat = j + 1 by omega, show s.val.toNat = j by omega, List.range_succ,
            List.map_append]; rfl
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · rw [hlist, runExposures_append, ← hcns, hr1, hstored, htime]; rfl
        · rw [hlist, runExposures_append, ← hotu, hr2, hstored, htime]; rfl
    · refine ⟨rfl, by simp, by simp only [h0]; omega, ?_, ?_⟩ <;> simp [DecoSpec.runExposures]
  step with hloop as ⟨r, hr1, hr2⟩
  step with until_spec inst t n n ht ht1 as ⟨u, hu⟩
  have hend : u = t := by
    apply IScalar.eq_of_val_eq
    rw [hu, Nat.mul_div_cancel _ (by omega)]; omega
  simp only [hend, ite_true, WP.spec_ok]
  exact ⟨hr1, hr2⟩

end DecoLink
