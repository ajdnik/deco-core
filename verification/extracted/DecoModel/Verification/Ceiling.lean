import DecoModel.Verification.Units
import DecoSpec.FixedCeiling

/-!
# The ceiling search

`compartment_ceiling` of `src/ceiling.rs`, with the prepared gradient factor
line it reads, is `DecoSpec.ceilingFx`: the same 31 halvings.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

theorem dropped_spec : deco_core.ceiling.DROPPED ⦃ r => r.val = 13 ⦄ := by
  unfold deco_core.ceiling.DROPPED deco_core.units.BITS deco_core.ceiling.FINE
  step*

/-- `steps_down` is `DecoSpec.fineDown`, below 32 bar. -/
@[step]
theorem steps_down_spec (p : deco_core.units.Bar) (h : p.val < 2 ^ 45) :
    deco_core.ceiling.steps_down p ⦃ r => r.val = DecoSpec.fineDown p.val ⦄ := by
  unfold deco_core.ceiling.steps_down DecoSpec.fineDown
  have h0 : (0#i64 : Std.I64).val = 0 := by simp
  step as ⟨m, hm⟩
  step with dropped_spec as ⟨d, hd⟩
  step as ⟨q, hq⟩
  replace hq : q.val = (p.val.toNat / 2 ^ 13 : ℕ) := by
    rw [hq, hm, hd, Int.shiftRight_eq_div_pow]; omega
  step as ⟨r, hr⟩
  rcases hr with ⟨-, -, v, hv, hv'⟩ | ⟨hbad, -⟩
  · subst hv
    simp only [core.result.Result.unwrap_or, WP.spec_ok]
    omega
  · omega

/-- `steps_up` is `DecoSpec.fineUp`, up to 16 bar and a little over. -/
@[step]
theorem steps_up_spec (p : deco_core.units.Bar) (h : p.val < 2 ^ 45 - 2 ^ 13) :
    deco_core.ceiling.steps_up p ⦃ r => r.val = DecoSpec.fineUp p.val ⦄ := by
  unfold deco_core.ceiling.steps_up DecoSpec.fineUp
  have hp : -2 ^ 63 ≤ p.val := by scalar_tac
  step with dropped_spec as ⟨d, hd⟩
  step as ⟨one, hone⟩
  replace hone : one.val = 2 ^ 13 := by rw [hone, hd, i64_size]; rfl
  step as ⟨low, hlow⟩
  step as ⟨sum, hsum⟩
  step as ⟨r, hr⟩
  rw [hr, hsum, hlow, hone]

/-- `times` is `DecoSpec.timesFx`, where the product fits. -/
@[step]
theorem times_spec (a b : Std.U32) (h : a.val * b.val < 2 ^ 63) :
    deco_core.ceiling.times a b ⦃ r => r.val = DecoSpec.timesFx a.val b.val ⦄ := by
  unfold deco_core.ceiling.times DecoSpec.timesFx
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨q, hq⟩
  rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hq, hz, hx, hy, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

/-- What `FactorLine::new` prepares, in the terms of `DecoSpec.factorFx`. -/
structure LineFor (line : deco_core.ceiling.FactorLine) (low high : ℕ) (reference surface : ℤ) :
    Prop where
  surface_eq : line.surface.val = DecoSpec.fineDown surface
  reference_eq : line.reference.val = DecoSpec.fineUp reference
  shift_eq : line.shift.val =
    32 - Nat.size (max (DecoSpec.fineUp reference - DecoSpec.fineDown surface) 1)
  reciprocal_eq : line.reciprocal.val =
    min (2 ^ 63 / (max (DecoSpec.fineUp reference - DecoSpec.fineDown surface) 1 *
      2 ^ line.shift.val)) (2 ^ 32 - 1)
  low_eq : line.low.val = if surface < reference then low else high
  high_eq : line.high.val = high

/-- A span shifted by its leading zeros fills 32 bits. -/
theorem span_shifted (span : ℕ) (h0 : 0 < span) (h : span < 2 ^ 32) :
    2 ^ 31 ≤ span * 2 ^ (32 - Nat.size span) ∧ span * 2 ^ (32 - Nat.size span) < 2 ^ 32 := by
  have hsize : Nat.size span ≤ 32 := Nat.size_le.mpr h
  have hpos : 0 < Nat.size span := Nat.size_pos.mpr h0
  have hlow : 2 ^ (Nat.size span - 1) ≤ span := Nat.lt_size.mp (by omega)
  have hhigh : span < 2 ^ Nat.size span := Nat.lt_size_self span
  constructor
  · calc 2 ^ 31 = 2 ^ (Nat.size span - 1) * 2 ^ (32 - Nat.size span) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hlow
  · calc _ < 2 ^ Nat.size span * 2 ^ (32 - Nat.size span) :=
          Nat.mul_lt_mul_of_pos_right hhigh (Nat.two_pow_pos _)
      _ = 2 ^ 32 := by rw [← pow_add]; congr 1; omega

@[step]
theorem factor_line_new_spec (factors : deco_core.gradient.GradientFactors)
    (reference surface : deco_core.units.Bar) (hr : reference.val < 2 ^ 45 - 2 ^ 13)
    (hs : surface.val < 2 ^ 45) :
    deco_core.ceiling.FactorLine.new factors reference surface ⦃ line =>
      LineFor line factors.low.val factors.high.val reference.val surface.val ⦄ := by
  unfold deco_core.ceiling.FactorLine.new
  simp only [deco_core.gradient.GradientFactors.impl.low,
    deco_core.gradient.GradientFactors.impl.high]
  step as ⟨b, hb⟩
  have hlow : (if b = true then ok factors.low else ok factors.high) ⦃ r =>
      r.val = if surface.val < reference.val then factors.low.val else factors.high.val ⦄ := by
    rw [hb]; by_cases h : surface.val < reference.val <;> simp [h]
  step with hlow as ⟨low, hlow'⟩
  step as ⟨s, hs'⟩
  step as ⟨r, hr'⟩
  step as ⟨d, hd⟩
  step as ⟨span, hspan⟩
  replace hspan : span.val =
      max (DecoSpec.fineUp reference.val - DecoSpec.fineDown surface.val) 1 := by
    rw [hspan, hd, hr', hs']
  have hspan0 : 0 < span.val := by omega
  have hspan32 : span.val < 2 ^ 32 := by scalar_tac
  obtain ⟨hlo, hhi⟩ := span_shifted span.val hspan0 hspan32
  step as ⟨shift, hshift⟩
  step as ⟨top, htop⟩
  replace htop : top.val = 2 ^ 63 := by rw [htop, u64_size]; rfl
  have hsz : 0 < Nat.size span.val := Nat.size_pos.mpr hspan0
  have hs32 : shift.val < 32 := by omega
  step as ⟨full, hfull⟩
  replace hfull : full.val = span.val * 2 ^ shift.val := by
    have h32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [hfull, Nat.shiftLeft_eq, h32, hshift]; exact Nat.mod_eq_of_lt hhi
  rw [← hshift] at hlo hhi
  step as ⟨wide, hwide⟩
  step as ⟨o, q, ho, hq⟩
  subst ho
  have hq31 : 2 ^ 31 ≤ q.val := by
    rw [hq, htop, hwide, hfull]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hsome : core.option.Option.and_then
      deco_core.ceiling.FactorLine.new.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32
      (some q) () ⦃ o1 => (∃ v : Std.U32, o1 = some v ∧ v.val = q.val) ∨
        (2 ^ 32 ≤ q.val ∧ o1 = none) ⦄ := by
    simp only [core.option.Option.and_then,
      deco_core.ceiling.FactorLine.new.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32.call_once]
    by_cases hbig : q.val < 2 ^ 32
    · step as ⟨x, v, hx, hv⟩
      subst hx
      simp only [core.result.Result.ok, WP.spec_ok]
      exact .inl ⟨v, rfl, hv⟩
    · step with u32_try_from_large_spec as ⟨x, hx⟩
      subst hx
      simp only [core.result.Result.ok, WP.spec_ok]
      exact .inr ⟨by omega, trivial⟩
  step with hsome as ⟨o1, ho1⟩
  have hrec : core.option.Option.unwrap_or o1 core.num.U32.MAX ⦃ r =>
      r.val = min q.val (2 ^ 32 - 1) ⦄ := by
    have hmax : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
    rcases ho1 with ⟨v, hv, hv'⟩ | ⟨hbig, hv⟩ <;> subst hv <;>
      simp only [core.option.Option.unwrap_or, WP.spec_ok]
    · have : v.val < 2 ^ 32 := by scalar_tac
      omega
    · omega
  step with hrec as ⟨reciprocal, hreciprocal⟩
  step as ⟨half, hhalf⟩
  replace hhalf : half.val = 2 ^ 31 := by
    have h32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [hhalf, h32]; rfl
  have hge : reciprocal ≥ half := by rw [ge_iff_le, UScalar.le_equiv]; omega
  simp only [hge, massert, ite_true]
  refine spec_ok_bind ?_
  simp only [WP.spec_ok]
  refine ⟨hs', hr', ?_, ?_, hlow', rfl⟩
  · rw [← hspan]; exact hshift
  · rw [← hspan, hreciprocal, hq, htop, hwide, hfull]

/-- What is left of the span, over the span, stays under one. -/
theorem along_fits (x q s : ℕ) (hx : x < s) (hq : q ≤ 2 ^ 63 / s) (hs : s ≤ 2 ^ 63) :
    x * q < 2 ^ 63 := by
  have hs0 : 0 < s := by omega
  calc x * q ≤ x * (2 ^ 63 / s) := Nat.mul_le_mul_left _ hq
    _ < s * (2 ^ 63 / s) := Nat.mul_lt_mul_of_pos_right hx (Nat.div_pos hs hs0)
    _ ≤ 2 ^ 63 := Nat.mul_div_le _ _

theorem part_le (c a : ℕ) (ha : a < 2 ^ 32) : c * a / 2 ^ 32 ≤ c :=
  Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ ha.le)

theorem part_fits (c a : ℕ) (hc : c < 2 ^ 32) (ha : a < 2 ^ 32) : c * a < 2 ^ 64 :=
  lt_of_lt_of_le (Nat.mul_lt_mul'' hc ha) (by norm_num)

/-- `FactorLine::at` is `DecoSpec.factorFx`. -/
@[step]
theorem factor_line_at_spec (line : deco_core.ceiling.FactorLine) (low high : ℕ)
    (reference surface : ℤ) (hline : LineFor line low high reference surface) (p : Std.U32) :
    deco_core.ceiling.FactorLine.at line p ⦃ r =>
      r.val = DecoSpec.factorFx low high reference surface p.val ∧ r.val ≤ max low high ⦄ := by
  obtain ⟨hs, hr, hshift, hrec, hlow, hhigh⟩ := hline
  have hspan32 : line.reference.val < 2 ^ 32 := by scalar_tac
  rw [hr] at hspan32
  have hlow' : line.low.val ≤ max low high := by rw [hlow]; split_ifs <;> omega
  unfold deco_core.ceiling.FactorLine.at DecoSpec.factorFx
  simp only [deco_core.units.Fraction.to_bits]
  rw [← hhigh] at hlow' ⊢
  rw [← hhigh] at hlow
  rw [← hlow, ← hs, ← hr]
  rw [← hr, ← hs] at hshift hrec
  rw [← hshift, ← hrec]
  refine spec_ok_bind ?_
  refine spec_ok_bind ?_
  by_cases hp : p.val ≤ line.surface.val
  · have hp' : p ≤ line.surface := by scalar_tac
    simp only [hp', hp, ite_true, WP.spec_ok]
    exact ⟨trivial, le_max_right _ _⟩
  have hp' : ¬ p ≤ line.surface := by scalar_tac
  simp only [hp', hp, ite_false]
  set span := max (line.reference.val - line.surface.val) 1 with hspan
  obtain ⟨hlo, hhi⟩ := span_shifted span (by omega) (by omega)
  rw [← hshift] at hlo hhi
  have hsz : 0 < Nat.size span := Nat.size_pos.mpr (by omega)
  step as ⟨risen, hrisen⟩
  have hle : risen.val * 2 ^ line.shift.val ≤ span * 2 ^ line.shift.val :=
    Nat.mul_le_mul_right _ (by omega)
  have hs32 : line.shift.val < 32 := by omega
  step as ⟨x, hx⟩
  replace hx : x.val = risen.val * 2 ^ line.shift.val := by
    have h32 : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    rw [hx, Nat.shiftLeft_eq, h32]; exact Nat.mod_eq_of_lt (by omega)
  have hprod : x.val * line.reciprocal.val < 2 ^ 63 := by
    have hstrict : x.val < span * 2 ^ line.shift.val := by
      rw [hx]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
    exact along_fits _ _ _ hstrict (by rw [hrec]; exact min_le_left _ _) (by omega)
  step as ⟨along, halong⟩
  rw [hx, hrisen] at halong
  rw [← halong]
  have halong32 : along.val < 2 ^ 32 := by scalar_tac
  have hpart : ∀ change : Std.U32,
      deco_core.ceiling.FactorLine.at.closure.Insts.CoreOpsFunctionFnTupleU32U32.call along change
        ⦃ r => r.val = change.val * along.val / 2 ^ 32 ∧ r.val ≤ change.val ⦄ := by
    intro change
    have hc : change.val < 2 ^ 32 := by scalar_tac
    have hmul : change.val * along.val < 2 ^ 64 := part_fits _ _ hc halong32
    have hq : change.val * along.val / 2 ^ 32 ≤ change.val := part_le _ _ halong32
    unfold deco_core.ceiling.FactorLine.at.closure.Insts.CoreOpsFunctionFnTupleU32U32.call
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨m, hm⟩
    step as ⟨q, hq'⟩
    have : (UScalar.cast .U32 q).val = change.val * along.val / 2 ^ 32 := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hq', hm, ha, hb,
        Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨this, by omega⟩
  by_cases hlh : line.low.val ≤ line.high.val
  · have hlh' : line.high ≥ line.low := by scalar_tac
    simp only [hlh', hlh, ite_true]
    step as ⟨c, hc⟩
    step with hpart as ⟨part, hp1, hp2⟩
    step as ⟨f, hf⟩
    step as ⟨mn, hmn⟩
    have h1 : f ≥ mn := by scalar_tac
    simp only [h1, massert, ite_true]
    refine spec_ok_bind ?_
    step as ⟨mx, hmx⟩
    have h2 : f ≤ mx := by scalar_tac
    simp only [h2, ite_true]
    refine spec_ok_bind ?_
    simp only [WP.spec_ok]
    exact ⟨by rw [hf, hp1, hc], by omega⟩
  · have hlh' : ¬ line.high ≥ line.low := by scalar_tac
    simp only [hlh', hlh, ite_false]
    step as ⟨c, hc⟩
    step with hpart as ⟨part, hp1, hp2⟩
    step as ⟨f, hf⟩
    step as ⟨mn, hmn⟩
    have h1 : f ≥ mn := by scalar_tac
    simp only [h1, massert, ite_true]
    refine spec_ok_bind ?_
    step as ⟨mx, hmx⟩
    have h2 : f ≤ mx := by scalar_tac
    simp only [h2, ite_true]
    refine spec_ok_bind ?_
    simp only [WP.spec_ok]
    exact ⟨by rw [hf, hp1, hc], by omega⟩

@[step]
theorem middle_spec (lo hi : Std.U32) (h : lo.val ≤ hi.val) :
    deco_core.ceiling.middle lo hi ⦃ r => r.val = lo.val + (hi.val - lo.val) / 2 ⦄ := by
  unfold deco_core.ceiling.middle
  step as ⟨w, hw⟩
  step as ⟨half, hhalf⟩
  replace hhalf : half.val = w.val / 2 := by rw [hhalf, Nat.shiftRight_eq_div_pow]
  have : hi.val < 2 ^ 32 := by scalar_tac
  step as ⟨r, hr⟩
  omega

@[step]
theorem halve_spec (lo hi : Std.U32) (deeper : Bool) (h : lo.val ≤ hi.val) :
    deco_core.ceiling.halve lo hi deeper ⦃ lo1 hi1 => (lo1.val, hi1.val) =
      if deeper then (lo.val + (hi.val - lo.val) / 2, hi.val)
      else (lo.val, lo.val + (hi.val - lo.val) / 2) ⦄ := by
  unfold deco_core.ceiling.halve
  cases deeper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> step as ⟨m, hm⟩ <;>
    rw [hm]

/-- The slope of an M-value line, less one, is under two for a published `b`. -/
theorem slope_lt (b : ℕ) (hb : 2 ^ 31 < 3 * b) :
    DecoSpec.divideByShare (2 ^ 31) b - 2 ^ 31 < 2 ^ 32 := by
  unfold DecoSpec.divideByShare DecoSpec.divideWide
  have h0 : (2 ^ 31 : ℤ).toNat * 2 ^ 31 = 2 ^ 62 := by norm_num
  rw [h0, ite_eq_right (by norm_num; omega)]
  have : 2 ^ 62 / b < 3 * 2 ^ 31 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

/-- `compartment_ceiling` is `DecoSpec.ceilingFx`, for a tension up to 16 bar and
an M-value slope of less than three. -/
@[step]
theorem compartment_ceiling_spec (line : deco_core.ceiling.FactorLine) (low high : ℕ)
    (reference surface : ℤ) (hline : LineFor line low high reference surface)
    (hlow : low ≤ 2 ^ 31) (hhigh : high ≤ 2 ^ 31)
    (tension a : deco_core.units.Bar) (b : deco_core.units.Fraction)
    (ht : tension.val ≤ 2 ^ 44) (ha : a.val < 2 ^ 45) (hb : 2 ^ 31 < 3 * b.val) :
    deco_core.ceiling.compartment_ceiling line tension a b ⦃ r =>
      r.val = DecoSpec.ceilingFx low high reference surface tension.val a.val b.val ⦄ := by
  unfold deco_core.ceiling.compartment_ceiling DecoSpec.ceilingFx
  step as ⟨T, hT⟩
  have hT31 : T.val ≤ 2 ^ 31 := by rw [hT]; unfold DecoSpec.fineUp DecoSpec.fineDown; omega
  step as ⟨A, hA⟩
  step as ⟨one, hone⟩
  replace hone : one.val = 2 ^ 31 := by rw [hone, i64_size]; rfl
  step with divide_by_share_spec as ⟨d, hd⟩
  rw [hone] at hd
  step as ⟨s, hs⟩
  have hlt := slope_lt b.val hb
  step as ⟨r, hr⟩
  have hslope : core.result.Result.unwrap_or r 0#u32 ⦃ v =>
      v.val = DecoSpec.divideByShare (2 ^ 31) b.val - 2 ^ 31 ⦄ := by
    rcases hr with ⟨h1, -, v, hv, hv'⟩ | ⟨hbad, hr⟩
    · subst hv; simp only [core.result.Result.unwrap_or, WP.spec_ok]; omega
    · subst hr; simp only [core.result.Result.unwrap_or, WP.spec_ok]
      have h0 : (0#u32 : Std.U32).val = 0 := by simp
      omega
  step with hslope as ⟨slope, hslope'⟩
  rw [← hslope'] at hlt
  rw [← hT]
  have h31 : deco_core.ceiling.ITERATIONS.val = 31 := by simp [deco_core.ceiling.ITERATIONS]
  have hloop : deco_core.ceiling.compartment_ceiling_loop
      { start := 0#u32, «end» := deco_core.ceiling.ITERATIONS } line T A slope 0#u32 T ⦃ lo hi =>
        (lo.val, hi.val) = (DecoSpec.halveFx T.val
          (DecoSpec.allowedFx low high reference surface a.val b.val))^[31] (0, T.val) ∧
        lo.val ≤ hi.val ∧ hi.val ≤ T.val ⦄ := by
    unfold deco_core.ceiling.compartment_ceiling_loop
    apply loop.spec_decr_nat (fun x => 31 - x.1.start.val)
      (fun x => x.1.end = deco_core.ceiling.ITERATIONS ∧ x.1.start.val ≤ 31 ∧
        (x.2.1.val, x.2.2.val) = (DecoSpec.halveFx T.val
          (DecoSpec.allowedFx low high reference surface a.val b.val))^[x.1.start.val] (0, T.val) ∧
        x.2.1.val ≤ x.2.2.val ∧ x.2.2.val ≤ T.val)
    · rintro ⟨⟨s, e⟩, lo, hi⟩ ⟨he, hs31, hst, hlh, hhT⟩
      simp only at he hs31 hst hlh hhT ⊢
      subst he
      unfold deco_core.ceiling.compartment_ceiling_loop.body
      step with range_next_u32 as ⟨o, it, hnext⟩
      rcases hnext with ⟨hdone, ho⟩ | ⟨hlt', n, hn, ho, hit⟩
      · subst ho
        have : s.val = 31 := by omega
        rw [this] at hst
        simp only [WP.spec_ok]
        exact ⟨hst, hlh, hhT⟩
      · subst ho hit
        simp only
        step as ⟨mid, hmid⟩
        have hrise0 : mid.val * slope.val < 2 ^ 63 :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : mid.val ≤ 2 ^ 31)) (by omega)
        step as ⟨rise, hrise⟩
        step as ⟨room, hroom⟩
        step with factor_line_at_spec line low high reference surface hline as ⟨f, hf, hf31⟩
        have hgain0 : room.val * f.val < 2 ^ 63 :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : f.val ≤ 2 ^ 31)) (by omega)
        step as ⟨gain, hgain⟩
        step as ⟨allowed, hallowed⟩
        have hall : allowed.val =
            DecoSpec.allowedFx low high reference surface a.val b.val mid.val := by
          unfold DecoSpec.allowedFx
          rw [hallowed, hgain, hroom, hrise, hf, hA, hslope']
        step as ⟨lo1, hi1, hhalf⟩
        have hflag : (allowed < T) ↔ allowed.val < T.val := by rw [UScalar.lt_equiv]
        have hnext : (lo1.val, hi1.val) = DecoSpec.halveFx T.val
            (DecoSpec.allowedFx low high reference surface a.val b.val) (lo.val, hi.val) := by
          unfold DecoSpec.halveFx
          simp only
          rw [hhalf, ← hmid, ← hall]
          simp only [hflag, decide_eq_true_eq]
        have hbound : lo1.val ≤ hi1.val ∧ hi1.val ≤ T.val := by
          split_ifs at hhalf <;> simp only [Prod.mk.injEq] at hhalf <;> omega
        refine ⟨by omega, ?_, hbound.1, hbound.2, by omega⟩
        rw [hnext, hst, hn, Function.iterate_succ_apply']
    · exact ⟨rfl, by simp, by simp, by simp, le_refl _⟩
  step with hloop as ⟨lo, hi, hres, hlh, hhT⟩
  have h1 : lo ≤ hi := by scalar_tac
  have h2 : hi ≤ T := by scalar_tac
  simp only [h1, h2, massert, ite_true]
  refine spec_ok_bind ?_
  refine spec_ok_bind ?_
  step as ⟨w, hw⟩
  step with dropped_spec as ⟨k, hk⟩
  step as ⟨res, hres'⟩
  rw [← hres]
  have hw' : w.val < 2 ^ 32 := by have := hi.bv.isLt; omega
  rw [hres', hk, i64_size, hw, Int.shiftLeft_eq]
  exact bmod_exact _ (by omega) (by omega)

end DecoLink
