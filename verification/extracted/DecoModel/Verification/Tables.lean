import DecoModel.Verification.Units
import DecoModel.Verification.Uptake

/-!
# The coefficient tables

`GasTable::published` builds the four ZH-L16 tables when the crate is compiled.
What each entry holds is the published figure, rounded to the nearest step, and
the kinetics are valid for the uptake kernels.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-- One gas's figures as published: half-times in hundredths of a minute, `a` in
ten-thousandths of a bar and `b` in ten-thousandths. -/
structure Figures where
  halfTimes : List ℕ
  a : List ℕ
  b : List ℕ

/-- What a table built from published figures holds for one compartment. -/
structure Compartment (table : deco_core.tables.GasTable) (figures : Figures) (i : Fin 16) :
    Prop where
  valid : HalfTimeValid (entryAt table.kinetics i)
  millis : (entryAt table.kinetics i).millis.val = figures.halfTimes.getD i 0 * 600
  minutes : (entryAt table.half_times i).val = figures.halfTimes.getD i 0 * 600
  a_value : (entryAt table.a i).val = (figures.a.getD i 0 * 100 * 2 ^ 40 + 500000) / 1000000
  b_value : (entryAt table.b i).val = (figures.b.getD i 0 * 100 * 2 ^ 31 + 500000) / 1000000

theorem published_spec (figures : Figures) (half : Array Std.U32 16#usize)
    (a : Array Std.I64 16#usize) (b : Array Std.U32 16#usize)
    (hhalf : ∀ i, (entryAt half i).val = figures.halfTimes.getD i 0)
    (ha : ∀ i, (entryAt a i).val = figures.a.getD i 0)
    (hb : ∀ i, (entryAt b i).val = figures.b.getD i 0)
    (hhalf' : ∀ i : Fin 16, 0 < figures.halfTimes.getD i 0 ∧ figures.halfTimes.getD i 0 ≤ 2 ^ 20)
    (ha' : ∀ i : Fin 16, figures.a.getD i 0 ≤ 2 ^ 20)
    (hb' : ∀ i : Fin 16, figures.b.getD i 0 < 10000) :
    deco_core.tables.GasTable.published half a b ⦃ t => ∀ i, Compartment t figures i ⦄ := by
  have h16 : deco_core.tables.COMPARTMENTS.val = 16 := by simp [deco_core.tables.COMPARTMENTS]
  unfold deco_core.tables.GasTable.published
  step with repeat_returns deco_core.units.Minutes.Insts.CoreCloneClone _
    (fun _ => rfl) as ⟨a1⟩
  step with repeat_returns deco_core.units.Bar.Insts.CoreCloneClone _
    (fun _ => rfl) as ⟨a2⟩
  step with repeat_returns deco_core.units.Fraction.Insts.CoreCloneClone _
    (fun _ => rfl) as ⟨a3⟩
  step as ⟨ht, hht⟩
  step with repeat_returns deco_core.fixed.HalfTime.Insts.CoreCloneClone _
    (fun _ => rfl) as ⟨a4⟩
  have hloop : deco_core.tables.GasTable.published_loop half a b a1 a2 a3 a4 0#usize ⦃ r =>
      ∀ i, Compartment ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩ figures i ⦄ := by
    unfold deco_core.tables.GasTable.published_loop
    apply loop.spec_decr_nat (fun x => 16 - x.2.2.2.2.val)
      (fun x => x.2.2.2.2.val ≤ 16 ∧ ∀ i : Fin 16, i.val < x.2.2.2.2.val →
        Compartment ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩ figures i)
    · rintro ⟨h, a', b', k, n⟩ ⟨hn, hdone⟩
      simp only at hn hdone ⊢
      unfold deco_core.tables.GasTable.published_loop.body
      by_cases hlt : n.val < 16
      · have hlt' : n < deco_core.tables.COMPARTMENTS := by rw [UScalar.lt_equiv, h16]; exact hlt
        simp only [hlt', ite_true]
        have f1 : 0 < figures.halfTimes.getD n.val 0 ∧ figures.halfTimes.getD n.val 0 ≤ 2 ^ 20 :=
          hhalf' ⟨n.val, hlt⟩
        have f2 : figures.a.getD n.val 0 ≤ 2 ^ 20 := ha' ⟨n.val, hlt⟩
        have f3 : figures.b.getD n.val 0 < 10000 := hb' ⟨n.val, hlt⟩
        step with index_entry_spec as ⟨raw, hraw⟩
        replace hraw : raw.val = figures.halfTimes.getD n.val 0 := by rw [hraw, hhalf]
        step as ⟨millis, hmillis⟩
        step as ⟨wide, hwide⟩
        replace hwide : wide.val = raw.val * 600 := by
          rw [hwide, UScalar.hcast_val_eq, hmillis]; exact bmod_small _ (by omega)
        simp only [deco_core.units.Minutes.from_millis]
        refine spec_ok_bind ?_
        step with update_entry_spec as ⟨h2, hh2⟩
        step with index_entry_spec as ⟨rawA, hrawA⟩
        replace hrawA : rawA.val = figures.a.getD n.val 0 := by rw [hrawA, ha]
        step as ⟨micro, hmicro⟩
        unfold deco_core.units.Bar.from_microbar
        step with binary_spec as ⟨pressure, hpressure⟩
        step with update_entry_spec as ⟨a2', ha2⟩
        step with index_entry_spec as ⟨rawB, hrawB⟩
        replace hrawB : rawB.val = figures.b.getD n.val 0 := by rw [hrawB, hb]
        step as ⟨ppm, hppm⟩
        step with from_ppm_spec as ⟨share, hshare⟩
        step with update_entry_spec as ⟨b2, hb2⟩
        step as ⟨kin, hkin, hkin2⟩
        step with update_entry_spec as ⟨k2, hk2⟩
        step with usize_wrapping_add_spec as ⟨next, hnext⟩
        refine ⟨by omega, fun i hi => ?_, by omega⟩
        by_cases hin : i.val = n.val
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hh2, ha2, hb2, hk2, hin, ite_true]
          · exact hkin
          · rw [hkin2, hmillis, hraw]; omega
          · rw [hwide, hraw]
          · rw [hpressure, hmicro, hrawA]; rfl
          · rw [hshare, hppm, hrawB]
        · obtain ⟨c1, c2, c3, c4, c5⟩ := hdone i (by omega)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hh2, ha2, hb2, hk2, hin, ite_false] <;>
            assumption
      · have hlt' : ¬ n < deco_core.tables.COMPARTMENTS := by
          rw [UScalar.lt_equiv, h16]; exact hlt
        simp only [hlt', ite_false, WP.spec_ok]
        exact fun i => hdone i (by have := i.isLt; omega)
    · exact ⟨by simp, fun i hi => absurd hi (by simp)⟩
  step with hloop as ⟨r1, r2, r3, r4, hr⟩
  step with index_entry_spec as ⟨m, hm⟩
  have hpos : m > 0#i64 := by
    have h1 := (hr ⟨0, by omega⟩).minutes
    have h2 := (hhalf' ⟨0, by omega⟩).1
    have h3 : m.val = (figures.halfTimes.getD 0 0 : ℤ) * 600 := by rw [hm]; exact h1
    have h4 : 0 < figures.halfTimes.getD 0 0 := h2
    rw [gt_iff_lt, IScalar.lt_equiv]
    have h0 : (0#i64 : Std.I64).val = 0 := by simp
    omega
  simp only [hpos, massert, ite_true]
  refine spec_ok_bind ?_
  exact WP.spec_ok _ |>.mpr hr

/-- ZH-L16C nitrogen as published. -/
def nitrogenC : Figures where
  halfTimes := [500, 800, 1250, 1850, 2700, 3830, 5430, 7700, 10900, 14600, 18700, 23900, 30500,
    39000, 49800, 63500]
  a := [11696, 10000, 8618, 7562, 6200, 5043, 4410, 4000, 3750, 3500, 3295, 3065, 2835, 2610,
    2480, 2327]
  b := [5578, 6514, 7222, 7825, 8126, 8434, 8693, 8910, 9092, 9222, 9319, 9403, 9477, 9544,
    9602, 9653]

/-- ZH-L16B nitrogen as published. -/
def nitrogenB : Figures where
  halfTimes := [500, 800, 1250, 1850, 2700, 3830, 5430, 7700, 10900, 14600, 18700, 23900, 30500,
    39000, 49800, 63500]
  a := [11696, 10000, 8618, 7562, 6667, 5600, 4947, 4500, 4187, 3798, 3497, 3223, 2850, 2737,
    2523, 2327]
  b := [5578, 6514, 7222, 7825, 8126, 8434, 8693, 8910, 9092, 9222, 9319, 9403, 9477, 9544,
    9602, 9653]

/-- ZH-L16A nitrogen as published. -/
def nitrogenA : Figures where
  halfTimes := [400, 800, 1250, 1850, 2700, 3830, 5430, 7700, 10900, 14600, 18700, 23900, 30500,
    39000, 49800, 63500]
  a := [12599, 10000, 8618, 7562, 6667, 5933, 5282, 4701, 4187, 3798, 3497, 3223, 2971, 2737,
    2523, 2327]
  b := [5050, 6514, 7222, 7725, 8125, 8434, 8693, 8910, 9092, 9222, 9319, 9403, 9477, 9544,
    9602, 9653]

/-- ZH-L16B and C helium as published. -/
def heliumC : Figures where
  halfTimes := [188, 302, 472, 699, 1021, 1448, 2053, 2911, 4120, 5519, 7069, 9034, 11529, 14742,
    18824, 24003]
  a := [16189, 13830, 11919, 10458, 9220, 8205, 7305, 6502, 5950, 5545, 5333, 5189, 5181, 5176,
    5172, 5119]
  b := [4770, 5747, 6527, 7223, 7582, 7957, 8279, 8553, 8757, 8903, 8997, 9073, 9122, 9171,
    9217, 9267]

/-- ZH-L16A helium as published. -/
def heliumA : Figures where
  halfTimes := [151, 302, 472, 699, 1021, 1448, 2053, 2911, 4120, 5519, 7069, 9034, 11529, 14742,
    18824, 24003]
  a := [17424, 13830, 11919, 10458, 9220, 8205, 7305, 6502, 5950, 5545, 5333, 5189, 5181, 5176,
    5172, 5119]
  b := [4245, 5747, 6527, 7223, 7582, 7957, 8279, 8553, 8757, 8903, 8997, 9073, 9122, 9171,
    9217, 9267]

/-- The nitrogen figures of a variant. -/
def nitrogenFigures : deco_core.tables.Variant → Figures
  | .A => nitrogenA
  | .B => nitrogenB
  | .C => nitrogenC

/-- The helium figures of a variant. -/
def heliumFigures : deco_core.tables.Variant → Figures
  | .A => heliumA
  | .B => heliumC
  | .C => heliumC

/-- The nitrogen table holds the published figures. -/
@[step]
theorem nitrogen_spec (v : deco_core.tables.Variant) :
    deco_core.tables.Variant.nitrogen v ⦃ t => ∀ i, Compartment t (nitrogenFigures v) i ⦄ := by
  cases v <;> simp only [deco_core.tables.Variant.nitrogen, deco_core.tables.ZH_L16A_N2,
    deco_core.tables.ZH_L16B_N2, deco_core.tables.ZH_L16C_N2, nitrogenFigures] <;>
  apply published_spec <;> intro i <;> fin_cases i <;> first | rfl | decide

/-- The helium table holds the published figures. -/
@[step]
theorem helium_spec (v : deco_core.tables.Variant) :
    deco_core.tables.Variant.helium v ⦃ t => ∀ i, Compartment t (heliumFigures v) i ⦄ := by
  cases v <;> simp only [deco_core.tables.Variant.helium, deco_core.tables.ZH_L16A_HE,
    deco_core.tables.ZH_L16_HE, heliumFigures] <;>
  apply published_spec <;> intro i <;> fin_cases i <;> first | rfl | decide

/-- A compartment's half-time in whole milliseconds, from the published figure. -/
def Figures.millis (figures : Figures) (i : Fin 16) : ℕ := figures.halfTimes.getD i 0 * 600

end DecoLink
