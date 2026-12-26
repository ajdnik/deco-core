import DecoModel.Verification.Division
import DecoSpec.FixedPressure

/-!
# Units and mixes

Pressures, durations and shares of a mix: the conversions from decimal figures
to binary steps, the arithmetic, and the inert shares of a gas. The code
saturates; within the ranges stated here it never does.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-- `units::binary` of a count that is not negative: `count / per` in steps of
`2^-40`, rounded to nearest. -/
theorem binary_spec (count : Std.I64) (per : Std.U32) (h0 : 0 ≤ count.val) (hper : 0 < per.val)
    (hper' : per.val ≤ 2 ^ 20) (hfit : count.val ≤ 2 ^ 22 * per.val) :
    deco_core.units.binary count per ⦃ r =>
      r.val = (count.val * 2 ^ 40 + per.val / 2) / per.val ⦄ := by
  have hbits : deco_core.units.BITS.val = 40 := by simp [deco_core.units.BITS]
  unfold deco_core.units.binary
  have hp : ¬ per = 0#u32 := by scalar_tac
  simp only [hp, ite_false]
  refine spec_ok_bind ?_
  have hwide : (UScalar.hcast .I64 per : Std.I64).val = per.val := by
    rw [UScalar.hcast_val_eq]; exact bmod_small _ (by omega)
  generalize (UScalar.hcast .I64 per : Std.I64) = wide at hwide ⊢
  step as ⟨o, q, ho, hq⟩
  step as ⟨o', m, ho', hm⟩
  subst ho ho'
  simp only
  refine spec_ok_bind ?_
  have hm0 : 0 ≤ m.val ∧ m.val < per.val := by
    rw [hm, hwide]; constructor
    · exact Int.emod_nonneg _ (by omega)
    · exact Int.emod_lt_of_pos _ (by omega)
  have hq0 : 0 ≤ q.val ∧ q.val ≤ 2 ^ 22 := by
    rw [hq, hwide]
    exact ⟨Int.ediv_nonneg h0 (by omega), Int.ediv_le_of_le_mul (by omega) hfit⟩
  step as ⟨half, hhalf⟩
  replace hhalf : half.val = per.val / 2 := by
    rw [hhalf, hwide, Int.shiftRight_eq_div_pow]; rfl
  have hneg : ¬ m < 0#i64 := by scalar_tac
  simp only [hneg, ite_false]
  refine spec_ok_bind ?_
  step as ⟨unit, hunit⟩
  replace hunit : unit.val = 2 ^ 40 := by
    rw [hunit, hbits, i64_size]; rfl
  step as ⟨scaled, hscaled⟩
  rw [hunit] at hscaled
  step as ⟨part, hpart⟩
  step as ⟨o, d, ho, hd⟩
  subst ho
  simp only
  refine spec_ok_bind ?_
  rw [hwide, hpart, hscaled, hhalf] at hd
  have hd0 : 0 ≤ d.val ∧ d.val ≤ 2 ^ 41 := by
    rw [hd]
    exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_le_of_le_mul (by omega) (by omega)⟩
  step as ⟨whole, hwhole⟩
  rw [hunit] at hwhole
  step as ⟨r, hr⟩
  rw [hr, hwhole, hd]
  have hsplit := Int.mul_ediv_add_emod count.val wide.val
  rw [← hq, ← hm, hwide] at hsplit
  rw [← hsplit, show (per.val * q.val + m.val) * 2 ^ 40 + (per.val : ℤ) / 2 =
    (m.val * 2 ^ 40 + per.val / 2) + per.val * (q.val * 2 ^ 40) by ring,
    Int.add_mul_ediv_left _ _ (by omega)]
  ring

/-- A pressure far inside what an `i64` holds: up to a million bar. The code
saturates, and within this it never does. -/
def Moderate (p : deco_core.units.Bar) : Prop := |p.val| ≤ 2 ^ 60

@[step]
theorem bar_add_spec (x y : deco_core.units.Bar) (h1 : -2 ^ 63 ≤ x.val + y.val)
    (h2 : x.val + y.val < 2 ^ 63) :
    deco_core.units.Bar.Insts.CoreOpsArithAddBarBar.add x y ⦃ r => r.val = x.val + y.val ⦄ := by
  unfold deco_core.units.Bar.Insts.CoreOpsArithAddBarBar.add
  step*

@[step]
theorem bar_sub_spec (x y : deco_core.units.Bar) (h1 : -2 ^ 63 ≤ x.val - y.val)
    (h2 : x.val - y.val < 2 ^ 63) :
    deco_core.units.Bar.Insts.CoreOpsArithSubBarBar.sub x y ⦃ r => r.val = x.val - y.val ⦄ := by
  unfold deco_core.units.Bar.Insts.CoreOpsArithSubBarBar.sub
  step*

/-- A negative duration counts as none. -/
@[step]
theorem elapsed_spec (t : deco_core.units.Minutes) :
    deco_core.units.Minutes.elapsed t ⦃ r => r.val = t.val.toNat ⦄ := by
  unfold deco_core.units.Minutes.elapsed
  have h0 : (0#i64 : Std.I64).val = 0 := by simp
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  omega

@[step]
theorem minutes_le_spec (x y : deco_core.units.Minutes) :
    core.cmp.PartialOrd.le.default deco_core.units.Minutes.Insts.CoreCmpPartialOrdMinutes x y ⦃ r =>
      r = decide (x.val ≤ y.val) ⦄ := by
  unfold core.cmp.PartialOrd.le.default
  simp only [deco_core.units.Minutes.Insts.CoreCmpPartialOrdMinutes.partial_cmp,
    deco_core.units.Minutes.Insts.CoreCmpOrd.cmp]
  rcases lt_trichotomy x.val y.val with h | h | h
  · have hle : x.val ≤ y.val := h.le
    simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, compare_lt_iff_lt.mpr h, hle]
  · simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, h]
  · have hle : ¬ x.val ≤ y.val := by omega
    simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, compare_gt_iff_gt.mpr h, hle]

/-- `Bar::WATER_VAPOUR` is `DecoSpec.vapourFx`. -/
@[step]
theorem water_vapour_spec :
    deco_core.units.Bar.WATER_VAPOUR ⦃ r => r.val = DecoSpec.vapourFx ⦄ := by
  unfold deco_core.units.Bar.WATER_VAPOUR deco_core.units.Bar.from_microbar
  have h1 : (62700#i64 : Std.I64).val = 62700 := by simp
  have h2 : (1000000#u32 : Std.U32).val = 1000000 := by simp
  step with binary_spec as ⟨r, hr⟩
  rw [hr]; decide

/-- A mix `Gas::new` accepts: the parts are at most the whole. -/
def GasValid (g : deco_core.gas.Gas) : Prop := g.o2.val + g.he.val ≤ 2 ^ 31

theorem fraction_one_spec : deco_core.units.Fraction.ONE ⦃ r => r.val = 2 ^ 31 ⦄ := by
  unfold deco_core.units.Fraction.ONE
  step*

@[step]
theorem gas_n2_spec (g : deco_core.gas.Gas) (h : GasValid g) :
    deco_core.gas.Gas.n2 g ⦃ r => r.val = 2 ^ 31 - g.o2.val - g.he.val ⦄ := by
  unfold GasValid at h
  unfold deco_core.gas.Gas.n2 deco_core.gas.Gas.inert deco_core.units.Fraction.complement
    deco_core.units.Fraction.to_bits deco_core.units.Fraction.from_bits
  step with fraction_one_spec as ⟨one, hone⟩
  step as ⟨inert, hinert⟩
  step as ⟨n, hn⟩
  step with fraction_one_spec as ⟨one', hone'⟩
  have hgt : ¬ n > one' := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
  simp only [hgt, ite_false, WP.spec_ok]
  omega

/-- `Fraction::from_ppm`, rounded to nearest. -/
theorem from_ppm_spec (ppm : Std.U32) (h : ppm.val < 1000000) :
    deco_core.units.Fraction.from_ppm ppm ⦃ r =>
      r.val = (ppm.val * 2 ^ 31 + 500000) / 1000000 ⦄ := by
  unfold deco_core.units.Fraction.from_ppm
  have hge : ¬ ppm ≥ 1000000#u32 := by scalar_tac
  simp only [hge, ite_false]
  step as ⟨wide, hwide⟩
  replace hwide : wide.val = ppm.val := by
    rw [hwide, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨shifted, hshifted⟩
  replace hshifted : shifted.val = ppm.val * 2 ^ 31 := by
    rw [hshifted, u64_size, Nat.shiftLeft_eq, hwide]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨sum, hsum⟩
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  rw [hr, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hq, hsum, hshifted]
  exact Nat.mod_eq_of_lt (by omega)

@[step]
theorem bar_le_spec (x y : deco_core.units.Bar) :
    core.cmp.PartialOrd.le.default deco_core.units.Bar.Insts.CoreCmpPartialOrdBar x y ⦃ r =>
      r = decide (x.val ≤ y.val) ⦄ := by
  unfold core.cmp.PartialOrd.le.default
  simp only [deco_core.units.Bar.Insts.CoreCmpPartialOrdBar.partial_cmp,
    deco_core.units.Bar.Insts.CoreCmpOrd.cmp]
  rcases lt_trichotomy x.val y.val with h | h | h
  · have hle : x.val ≤ y.val := h.le
    simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, compare_lt_iff_lt.mpr h, hle]
  · simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, h]
  · have hle : ¬ x.val ≤ y.val := by omega
    simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, compare_gt_iff_gt.mpr h, hle]

@[step]
theorem bar_gt_spec (x y : deco_core.units.Bar) :
    core.cmp.PartialOrd.gt.default deco_core.units.Bar.Insts.CoreCmpPartialOrdBar x y ⦃ r =>
      r = decide (y.val < x.val) ⦄ := by
  unfold core.cmp.PartialOrd.gt.default
  simp only [deco_core.units.Bar.Insts.CoreCmpPartialOrdBar.partial_cmp,
    deco_core.units.Bar.Insts.CoreCmpOrd.cmp]
  rcases lt_trichotomy x.val y.val with h | h | h
  · have hle : ¬ y.val < x.val := by omega
    simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, compare_lt_iff_lt.mpr h, hle]
  · simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, h]
  · simp [core.I64.Insts.CoreCmpOrd, core.mkIOrd, compare_gt_iff_gt.mpr h, h]

/-- A comparison built from `cmp` on the stored `i64`. -/
theorem i64_cmp_eq (x y : Std.I64) : core.I64.Insts.CoreCmpOrd.cmp x y =
    ok (if x.val < y.val then .Less else if x.val = y.val then .Equal else .Greater) := by
  simp only [core.I64.Insts.CoreCmpOrd, core.mkIOrd]
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [compare_lt_iff_lt.mpr h, h]
  · simp [h]
  · simp [compare_gt_iff_gt.mpr h, not_lt.mpr h.le, h.ne']

@[step]
theorem bar_lt_spec (x y : deco_core.units.Bar) :
    core.cmp.PartialOrd.lt.default deco_core.units.Bar.Insts.CoreCmpPartialOrdBar x y ⦃ r =>
      r = decide (x.val < y.val) ⦄ := by
  simp only [core.cmp.PartialOrd.lt.default, deco_core.units.Bar.Insts.CoreCmpPartialOrdBar.partial_cmp,
    deco_core.units.Bar.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

@[step]
theorem minutes_ge_spec (x y : deco_core.units.Minutes) :
    core.cmp.PartialOrd.ge.default deco_core.units.Minutes.Insts.CoreCmpPartialOrdMinutes x y ⦃ r =>
      r = decide (y.val ≤ x.val) ⦄ := by
  simp only [core.cmp.PartialOrd.ge.default,
    deco_core.units.Minutes.Insts.CoreCmpPartialOrdMinutes.partial_cmp,
    deco_core.units.Minutes.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

@[step]
theorem scalar_ge_spec (x y : deco_core.units.Scalar) :
    core.cmp.PartialOrd.ge.default deco_core.units.Scalar.Insts.CoreCmpPartialOrdScalar x y ⦃ r =>
      r = decide (y.val ≤ x.val) ⦄ := by
  simp only [core.cmp.PartialOrd.ge.default,
    deco_core.units.Scalar.Insts.CoreCmpPartialOrdScalar.partial_cmp,
    deco_core.units.Scalar.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

@[step]
theorem bar_min_spec (x y : deco_core.units.Bar) :
    core.cmp.Ord.min.default deco_core.units.Bar.Insts.CoreCmpOrd x y ⦃ r =>
      r.val = min x.val y.val ⦄ := by
  simp only [core.cmp.Ord.min.default, deco_core.units.Bar.Insts.CoreCmpOrd.cmp, i64_cmp_eq,
    bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> omega

@[step]
theorem minutes_max_spec (x y : deco_core.units.Minutes) :
    core.cmp.Ord.max.default deco_core.units.Minutes.Insts.CoreCmpOrd x y ⦃ r =>
      r.val = max x.val y.val ⦄ := by
  simp only [core.cmp.Ord.max.default, deco_core.units.Minutes.Insts.CoreCmpOrd.cmp, i64_cmp_eq,
    bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> omega

@[step]
theorem bar_max_spec (x y : deco_core.units.Bar) :
    core.cmp.Ord.max.default deco_core.units.Bar.Insts.CoreCmpOrd x y ⦃ r =>
      r.val = max x.val y.val ⦄ := by
  simp only [core.cmp.Ord.max.default, deco_core.units.Bar.Insts.CoreCmpOrd.cmp, i64_cmp_eq,
    bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> omega

@[step]
theorem bar_ge_spec (x y : deco_core.units.Bar) :
    core.cmp.PartialOrd.ge.default deco_core.units.Bar.Insts.CoreCmpPartialOrdBar x y ⦃ r =>
      r = decide (y.val ≤ x.val) ⦄ := by
  simp only [core.cmp.PartialOrd.ge.default, deco_core.units.Bar.Insts.CoreCmpPartialOrdBar.partial_cmp,
    deco_core.units.Bar.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

@[step]
theorem minutes_gt_spec (x y : deco_core.units.Minutes) :
    core.cmp.PartialOrd.gt.default deco_core.units.Minutes.Insts.CoreCmpPartialOrdMinutes x y ⦃ r =>
      r = decide (y.val < x.val) ⦄ := by
  simp only [core.cmp.PartialOrd.gt.default,
    deco_core.units.Minutes.Insts.CoreCmpPartialOrdMinutes.partial_cmp,
    deco_core.units.Minutes.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

@[step]
theorem meters_lt_spec (x y : deco_core.units.Meters) :
    core.cmp.PartialOrd.lt.default deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters x y ⦃ r =>
      r = decide (x.val < y.val) ⦄ := by
  simp only [core.cmp.PartialOrd.lt.default,
    deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters.partial_cmp,
    deco_core.units.Meters.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

theorem bar_zero : deco_core.units.Bar.ZERO.val = 0 := by simp [deco_core.units.Bar.ZERO]

/-- `Bar::MAX` is 16 bar. -/
@[step]
theorem max_pressure_spec : deco_core.units.Bar.MAX ⦃ r => r.val = 2 ^ 44 ⦄ := by
  unfold deco_core.units.Bar.MAX deco_core.units.Bar.from_millibar
  step with binary_spec as ⟨r, hr⟩
  rw [hr]; norm_num

/-- `error::pressure` accepts what is above zero and at most 16 bar. -/
theorem pressure_eq (p : deco_core.units.Bar) (f : deco_core.error.Field) :
    deco_core.error.pressure p f =
      ok (if 0 < p.val ∧ p.val ≤ 2 ^ 44 then .Ok () else .Err (.InvalidInput f)) := by
  have h : deco_core.error.pressure p f ⦃ r =>
      r = if 0 < p.val ∧ p.val ≤ 2 ^ 44 then .Ok () else .Err (.InvalidInput f) ⦄ := by
    unfold deco_core.error.pressure
    step as ⟨b, hb⟩
    rw [bar_zero] at hb
    by_cases h0 : 0 < p.val
    · simp only [h0, decide_true] at hb
      simp only [hb, ite_true]
      step as ⟨m, hm⟩
      step as ⟨b2, hb2⟩
      rw [hm] at hb2
      by_cases h1 : p.val ≤ 2 ^ 44
      · simp only [h1, decide_true] at hb2
        simp only [hb2, h0, h1, ite_true, and_self, WP.spec_ok]
      · simp only [h1, decide_false] at hb2
        simp only [hb2, h1, Bool.false_eq_true, ite_false, and_false, WP.spec_ok]
    · simp only [h0, decide_false] at hb
      simp only [hb, h0, Bool.false_eq_true, ite_false, false_and, WP.spec_ok]
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists h
  rw [hr, hp]


theorem complement_spec (f : deco_core.units.Fraction) (h : f.val ≤ 2 ^ 31) :
    deco_core.units.Fraction.complement f ⦃ r => r.val = 2 ^ 31 - f.val ⦄ := by
  unfold deco_core.units.Fraction.complement
  step with fraction_one_spec as ⟨one, hone⟩
  step as ⟨r, hr⟩
  omega

theorem from_bits_spec (bits : Std.U32) (h : bits.val ≤ 2 ^ 31) :
    deco_core.units.Fraction.from_bits bits ⦃ r => r.val = bits.val ⦄ := by
  unfold deco_core.units.Fraction.from_bits
  step with fraction_one_spec as ⟨one, hone⟩
  have hgt : ¬ bits > one := by rw [gt_iff_lt, UScalar.lt_equiv]; omega
  simp only [hgt, ite_false, WP.spec_ok]


theorem nonnegative_eq (x : Std.I64) (f : deco_core.error.Field) :
    deco_core.error.nonnegative x f =
      ok (if 0 ≤ x.val then .Ok () else .Err (.InvalidInput f)) := by
  unfold deco_core.error.nonnegative
  by_cases h : 0 ≤ x.val
  · have h' : x ≥ 0#i64 := by scalar_tac
    simp [h, h']
  · have h' : ¬ x ≥ 0#i64 := by scalar_tac
    simp only [h, h', ite_false]

theorem fraction_eq_zero (f : deco_core.units.Fraction) :
    deco_core.units.Fraction.Insts.CoreCmpPartialEqFraction.eq f deco_core.units.Fraction.ZERO =
      ok (decide (f.val = 0)) := by
  have h0 : deco_core.units.Fraction.ZERO.val = 0 := by simp [deco_core.units.Fraction.ZERO]
  unfold deco_core.units.Fraction.Insts.CoreCmpPartialEqFraction.eq
  congr 1
  rw [decide_eq_decide, ← h0]
  exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩

theorem bar_eq (p q : deco_core.units.Bar) :
    deco_core.units.Bar.Insts.CoreCmpPartialEqBar.eq p q = ok (decide (p.val = q.val)) := by
  unfold deco_core.units.Bar.Insts.CoreCmpPartialEqBar.eq
  congr 1
  rw [decide_eq_decide]
  exact ⟨fun h => by rw [h], fun h => IScalar.eq_of_val_eq h⟩

@[step]
theorem minutes_min_spec (x y : deco_core.units.Minutes) :
    core.cmp.Ord.min.default deco_core.units.Minutes.Insts.CoreCmpOrd x y ⦃ r =>
      r.val = min x.val y.val ⦄ := by
  simp only [core.cmp.Ord.min.default, deco_core.units.Minutes.Insts.CoreCmpOrd.cmp, i64_cmp_eq,
    bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> omega


theorem bar_gt_eq (x y : deco_core.units.Bar) :
    core.cmp.PartialOrd.gt.default deco_core.units.Bar.Insts.CoreCmpPartialOrdBar x y =
      ok (decide (y.val < x.val)) := by
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists (bar_gt_spec x y)
  rw [hr, hp]

theorem bar_lt_eq (x y : deco_core.units.Bar) :
    core.cmp.PartialOrd.lt.default deco_core.units.Bar.Insts.CoreCmpPartialOrdBar x y =
      ok (decide (x.val < y.val)) := by
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists (bar_lt_spec x y)
  rw [hr, hp]

theorem u32_cmp_eq (x y : Std.U32) :
    core.U32.Insts.CoreCmpOrd.cmp x y = ok (if x.val < y.val then .Less else
      if x.val = y.val then .Equal else .Greater) := by
  rcases lt_trichotomy x.val y.val with h | h | h
  · simp [core.U32.Insts.CoreCmpOrd, core.mkUOrd, compare_lt_iff_lt.mpr h, h]
  · simp [core.U32.Insts.CoreCmpOrd, core.mkUOrd, h]
  · simp [core.U32.Insts.CoreCmpOrd, core.mkUOrd, compare_gt_iff_gt.mpr h, h.not_gt, h.ne']

theorem fraction_max_spec (x y : deco_core.units.Fraction) :
    core.cmp.Ord.max.default deco_core.units.Fraction.Insts.CoreCmpOrd x y ⦃ r =>
      r.val = max x.val y.val ⦄ := by
  simp only [core.cmp.Ord.max.default, deco_core.units.Fraction.Insts.CoreCmpOrd.cmp, u32_cmp_eq,
    bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> omega

theorem fraction_min_spec (x y : deco_core.units.Fraction) :
    core.cmp.Ord.min.default deco_core.units.Fraction.Insts.CoreCmpOrd x y ⦃ r =>
      r.val = min x.val y.val ⦄ := by
  simp only [core.cmp.Ord.min.default, deco_core.units.Fraction.Insts.CoreCmpOrd.cmp, u32_cmp_eq,
    bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> omega

theorem fraction_ge_spec (x y : deco_core.units.Fraction) :
    core.cmp.PartialOrd.ge.default deco_core.units.Fraction.Insts.CoreCmpPartialOrdFraction x y
      ⦃ r => r = decide (y.val ≤ x.val) ⦄ := by
  simp only [core.cmp.PartialOrd.ge.default,
    deco_core.units.Fraction.Insts.CoreCmpPartialOrdFraction.partial_cmp,
    deco_core.units.Fraction.Insts.CoreCmpOrd.cmp, u32_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

theorem meters_le_spec (x y : deco_core.units.Meters) :
    core.cmp.PartialOrd.le.default deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters x y ⦃ r =>
      r = decide (x.val ≤ y.val) ⦄ := by
  simp only [core.cmp.PartialOrd.le.default,
    deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters.partial_cmp,
    deco_core.units.Meters.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

theorem meters_lt_eq (x y : deco_core.units.Meters) :
    core.cmp.PartialOrd.lt.default deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters x y =
      ok (decide (x.val < y.val)) := by
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists (meters_lt_spec x y)
  rw [hr, hp]

theorem meters_le_eq (x y : deco_core.units.Meters) :
    core.cmp.PartialOrd.le.default deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters x y =
      ok (decide (x.val ≤ y.val)) := by
  obtain ⟨r, hr, hp⟩ := WP.spec_imp_exists (meters_le_spec x y)
  rw [hr, hp]

theorem meters_gt_eq (x y : deco_core.units.Meters) :
    core.cmp.PartialOrd.gt.default deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters x y =
      ok (decide (y.val < x.val)) := by
  simp only [core.cmp.PartialOrd.gt.default,
    deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters.partial_cmp,
    deco_core.units.Meters.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

theorem meters_ge_eq (x y : deco_core.units.Meters) :
    core.cmp.PartialOrd.ge.default deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters x y =
      ok (decide (y.val ≤ x.val)) := by
  simp only [core.cmp.PartialOrd.ge.default,
    deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters.partial_cmp,
    deco_core.units.Meters.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

theorem meters_ne_eq (x y : deco_core.units.Meters) :
    core.cmp.PartialEq.ne.default deco_core.units.Meters.Insts.CoreCmpPartialEqMeters x y =
      ok (decide (x.val ≠ y.val)) := by
  have h : x = y ↔ x.val = y.val := ⟨fun h => by rw [h], fun h => IScalar.eq_of_val_eq h⟩
  simp only [core.cmp.PartialEq.ne.default,
    deco_core.units.Meters.Insts.CoreCmpPartialEqMeters.eq, bind_ok, h]
  by_cases h' : x.val = y.val <;> simp [h']

theorem meters_min_spec (x y : deco_core.units.Meters) :
    core.cmp.Ord.min.default deco_core.units.Meters.Insts.CoreCmpOrd x y ⦃ r =>
      r.val = min x.val y.val ⦄ := by
  simp only [core.cmp.Ord.min.default, deco_core.units.Meters.Insts.CoreCmpOrd.cmp, i64_cmp_eq,
    bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> omega

theorem meters_zero : deco_core.units.Meters.ZERO.val = 0 := by simp [deco_core.units.Meters.ZERO]

theorem meters_sub_spec (x y : deco_core.units.Meters) (h1 : -2 ^ 63 ≤ x.val - y.val)
    (h2 : x.val - y.val < 2 ^ 63) :
    deco_core.units.Meters.Insts.CoreOpsArithSubMetersMeters.sub x y ⦃ r =>
      r.val = x.val - y.val ⦄ := by
  unfold deco_core.units.Meters.Insts.CoreOpsArithSubMetersMeters.sub
  step as ⟨r, hr⟩
  exact hr

theorem meters_add_spec (x y : deco_core.units.Meters) (h : 0 ≤ y.val) :
    deco_core.units.Meters.Insts.CoreOpsArithAddMetersMeters.add x y ⦃ r =>
      r.val = min (x.val + y.val) (2 ^ 63 - 1) ⦄ := by
  unfold deco_core.units.Meters.Insts.CoreOpsArithAddMetersMeters.add
  step with i64_saturating_add_top_spec x y h as ⟨r, hr⟩
  exact hr

theorem fraction_lt_eq (x y : deco_core.units.Fraction) :
    core.cmp.PartialOrd.lt.default deco_core.units.Fraction.Insts.CoreCmpPartialOrdFraction x y =
      ok (decide (x.val < y.val)) := by
  simp only [core.cmp.PartialOrd.lt.default,
    deco_core.units.Fraction.Insts.CoreCmpPartialOrdFraction.partial_cmp,
    deco_core.units.Fraction.Insts.CoreCmpOrd.cmp, u32_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

theorem fraction_le_eq (x y : deco_core.units.Fraction) :
    core.cmp.PartialOrd.le.default deco_core.units.Fraction.Insts.CoreCmpPartialOrdFraction x y =
      ok (decide (x.val ≤ y.val)) := by
  simp only [core.cmp.PartialOrd.le.default,
    deco_core.units.Fraction.Insts.CoreCmpPartialOrdFraction.partial_cmp,
    deco_core.units.Fraction.Insts.CoreCmpOrd.cmp, u32_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

theorem bar_ne_eq (x y : deco_core.units.Bar) :
    core.cmp.PartialEq.ne.default deco_core.units.Bar.Insts.CoreCmpPartialEqBar x y =
      ok (decide (x ≠ y)) := by
  have h : x.val = y.val ↔ x = y := ⟨fun h => IScalar.eq_of_val_eq h, fun h => by rw [h]⟩
  simp only [core.cmp.PartialEq.ne.default, bar_eq, bind_ok, h]
  by_cases h' : x = y <;> simp [h']

theorem positive_eq (x : Std.I64) (f : deco_core.error.Field) :
    deco_core.error.positive x f =
      ok (if 0 < x.val then .Ok () else .Err (.InvalidInput f)) := by
  unfold deco_core.error.positive
  by_cases h : 0 < x.val
  · have h' : x > 0#i64 := by scalar_tac
    simp [h, h']
  · have h' : ¬ x > 0#i64 := by scalar_tac
    simp only [h, h', ite_false]

end DecoLink
