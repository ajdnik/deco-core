import DecoModel.Verification.Loop

/-!
# The ceiling as a depth

`DecoModel::ceiling` turns the ceiling pressure into a depth. `ceilingOf_safe` says
the rounding is to the safe side: the pressure at that depth is no less than the
ceiling's.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

theorem round_forty (q : ℕ) : (q + 2 ^ 39) / 2 ^ 40 = q / 2 ^ 40 + q / 2 ^ 39 % 2 := by omega

theorem low_bit (q : ℕ) : q % 2 ^ 64 / 2 ^ 39 % 2 = q / 2 ^ 39 % 2 := by omega

/-- `mul_shift` by 40, where the result fits 63 bits: rounded to nearest. -/
theorem mul_shift_forty_spec (a b : Std.U64) (h : a.val * b.val < 2 ^ 103) :
    deco_core.fixed.mul_shift a b 40#u32 ⦃ r => r.val = (a.val * b.val + 2 ^ 39) / 2 ^ 40 ⦄ := by
  have h64 : core.num.U64.BITS.val = 64 := by simp [core.num.U64.BITS]
  unfold deco_core.fixed.mul_shift
  have hcontains : core.ops.range.Range.contains core.U32.Insts.CoreCmpPartialOrdU32
      core.U32.Insts.CoreCmpPartialOrdU32 core.U32.Insts.CoreCmpPartialOrdU32
      { start := 1#u32, «end» := core.num.U64.BITS } 40#u32 ⦃ r => r = true ⦄ := by
    unfold core.ops.range.Range.contains core.ops.range.bound_le core.ops.range.bound_lt
    simp [core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd, h64]
    rw [show compare 1 40 = Ordering.lt from rfl, show compare 40 64 = Ordering.lt from rfl]
    simp
  step with hcontains as ⟨b1, hb1⟩
  subst hb1
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step as ⟨high, low, hhigh, hlow⟩
  generalize a.val * b.val = q at h hhigh hlow ⊢
  have hhigh' : high.val < 2 ^ 39 := by omega
  step as ⟨i, hi⟩
  have hi0 : ¬ (i != 0#u64) = true := by
    have : i = 0#u64 := by
      apply UScalar.eq_of_val_eq; rw [hi, Nat.shiftRight_eq_div_pow]; simp; omega
    simp [this]
  simp only [hi0, Bool.false_eq_true, ite_false]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨half, hhalf⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨joined, hjoined⟩
  have h5 : i5.val = low.val / 2 ^ 40 := by rw [hi5, Nat.shiftRight_eq_div_pow]
  have h4 : i4.val = high.val * 2 ^ 24 := by
    have hs : i3.val = 24 := by rw [hi3]; simp
    rw [hi4, hs, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    omega
  have hj : joined.val = q / 2 ^ 40 := by
    rw [hjoined, or_eq_add i4 i5 24 (by rw [h4]; exact Dvd.intro_left _ rfl) (by rw [h5]; omega),
      h4, h5]
    omega
  have hh : half.val = q / 2 ^ 39 % 2 := by
    have h1 : (1#u64 : Std.U64).val = 1 := by simp
    have h39 : i1.val = 39 := by rw [hi1]
    rw [hhalf, UScalar.val_and, h1, Nat.and_one_is_mod, hi2, hlow, h39, Nat.shiftRight_eq_div_pow]
    exact low_bit q
  step as ⟨r, hr⟩
  rw [hr, hj, hh, round_forty]

/-! ### The ceiling as a depth -/

/-- The depth of water whose weight is at least `water`: to the nearest micrometre,
and one more if that weighs less. -/
def depthOver (water : ℤ) (mpb : ℕ) : ℤ :=
  let nearest : ℤ := ((water.toNat * mpb + 2 ^ 39) / 2 ^ 40 : ℕ)
  if DecoSpec.waterPressureFx nearest mpb < water then nearest + 1 else nearest

/-- `Environment::ceiling_at`. -/
def ceilingAtFx (surface : ℤ) (mpb : ℕ) (pressure : ℤ) : ℤ :=
  depthOver (max (pressure - surface) 0) mpb

theorem depthOver_nat (w m d : ℕ) (hm : 0 < m) (hd : w * m + 2 ^ 39 < 2 ^ 40 * (d + 1)) :
    w ≤ ((d + 1) * 2 ^ 41 / m + 1) / 2 := by
  have : 2 * w ≤ (d + 1) * 2 ^ 41 / m := by
    rw [Nat.le_div_iff_mul_le hm]; nlinarith
  omega

theorem waterPressureFx_nat (d m : ℕ) (hm : 0 < m) (hfit : d ≤ 2 ^ 20 * m) :
    DecoSpec.waterPressureFx d m = ((d * 2 ^ 41 / m + 1) / 2 : ℕ) := by
  unfold DecoSpec.waterPressureFx DecoSpec.divideWide
  have h1 : d * 2 ^ 41 / 2 ^ 64 < m := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; nlinarith
  rw [Int.natAbs_natCast, ite_eq_right (by omega)]
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos (by exact_mod_cast h), one_mul]

/-- The water over the ceiling's depth weighs at least what the ceiling asks for. -/
theorem depthOver_covers (water : ℤ) (mpb : ℕ) (h0 : 0 ≤ water) (h1 : water ≤ 2 ^ 44)
    (hm : 0 < mpb) : water ≤ DecoSpec.waterPressureFx (depthOver water mpb) mpb := by
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  unfold depthOver
  simp only [Int.toNat_natCast]
  set d := (w * mpb + 2 ^ 39) / 2 ^ 40 with hd
  split_ifs with h
  · have hw : w ≤ 2 ^ 44 := by exact_mod_cast h1
    have hdle : d + 1 ≤ 2 ^ 20 * mpb := by
      have : w * mpb ≤ 2 ^ 44 * mpb := Nat.mul_le_mul_right _ hw
      omega
    have := waterPressureFx_nat (d + 1) mpb hm hdle
    push_cast at this
    rw [this]
    exact_mod_cast depthOver_nat w mpb d hm (by omega)
  · omega

theorem depthOver_range (water : ℤ) (mpb : ℕ) (h1 : water ≤ 2 ^ 44) (hm : mpb < 2 ^ 32) :
    0 ≤ depthOver water mpb ∧ depthOver water mpb ≤ 2 ^ 36 + 1 := by
  have : water.toNat * mpb ≤ 2 ^ 44 * 2 ^ 32 := Nat.mul_le_mul (by omega) hm.le
  unfold depthOver
  simp only
  split_ifs <;> omega

theorem ceiling_at_spec (e : deco_core.environment.Environment) (he : EnvironmentValid e)
    (p : deco_core.units.Bar) (h0 : 0 ≤ p.val) (h1 : p.val ≤ 2 ^ 44) :
    deco_core.environment.Environment.ceiling_at e p ⦃ r =>
      r.val = ceilingAtFx e.surface_pressure.val e.meters_per_bar.val.toNat p.val ⦄ := by
  have hs0 := he.surface_pos
  have hs1 := he.surface_max
  have hm0 := he.water_pos
  have hm1 := he.water_max
  have hz : (0#i64 : Std.I64).val = 0 := by simp
  unfold deco_core.environment.Environment.ceiling_at deco_core.units.Bar.non_negative ceilingAtFx
    deco_core.environment.water_depth depthOver
  step with bar_sub_spec p e.surface_pressure (by omega) (by omega) as ⟨b, hb⟩
  step as ⟨w, hw⟩
  rw [hb] at hw
  rw [← hw]
  step as ⟨size, hsize⟩
  step as ⟨m, hm⟩
  step as ⟨per, hper⟩
  have hsize' : size.val = w.val.toNat := by omega
  have hper' : per.val = e.meters_per_bar.val.toNat := by omega
  have hprod : size.val * per.val ≤ 2 ^ 44 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  rw [show deco_core.units.BITS = 40#u32 by simp [deco_core.units.BITS]]
  step with mul_shift_forty_spec size per (by omega) as ⟨x, hx⟩
  rw [hsize', hper'] at hx hprod
  generalize hq : (w.val.toNat * e.meters_per_bar.val.toNat + 2 ^ 39) / 2 ^ 40 = q at hx ⊢
  have hq' : q ≤ 2 ^ 36 + 1 := by omega
  step as ⟨r, hr⟩
  have hnear : core.result.Result.unwrap_or r core.num.I64.MAX ⦃ v => v.val = (q : ℤ) ⦄ := by
    rcases hr with ⟨-, v, hv, hv'⟩ | ⟨hbad, -⟩
    · subst hv; simp only [core.result.Result.unwrap_or, WP.spec_ok]; omega
    · omega
  step with hnear as ⟨near, hnear'⟩
  simp only [bar_lt_eq, bind_ok, bar_zero, show ¬ w.val < 0 by omega, decide_false,
    Bool.false_eq_true, ite_false, ite_true]
  step with water_pressure_spec near e.meters_per_bar (by omega) hm0 hm1 as ⟨weigh, hweigh, hw0⟩
  rw [hnear'] at hweigh
  by_cases h : DecoSpec.waterPressureFx q e.meters_per_bar.val.toNat < w.val
  · simp only [show weigh.val < w.val by omega, h, decide_true, ite_true]
    have h1 : (1#i64 : Std.I64).val = 1 := by simp
    step as ⟨r, hr⟩
    omega
  · simp only [show ¬ weigh.val < w.val by omega, h, decide_false, Bool.false_eq_true, ite_false,
      WP.spec_ok]
    exact hnear'

theorem halveFx_le (tension : ℕ) (allowed : ℕ → ℕ) (n : ℕ) :
    let s := (DecoSpec.halveFx tension allowed)^[n] (0, tension)
    s.1 ≤ s.2 ∧ s.2 ≤ tension := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (DecoSpec.halveFx tension allowed)^[n] (0, tension) = s at ih
    unfold DecoSpec.halveFx
    simp only at ih ⊢
    split_ifs <;> simp only <;> omega

theorem ceilingFx_le (low high : ℕ) (reference surface T a : ℤ) (b : ℕ) (hT : T ≤ 2 ^ 44) :
    0 ≤ DecoSpec.ceilingFx low high reference surface T a b ∧
      DecoSpec.ceilingFx low high reference surface T a b ≤ 2 ^ 44 := by
  have h := (halveFx_le (DecoSpec.fineUp T) (DecoSpec.allowedFx low high reference surface a b) 31).2
  have : DecoSpec.fineUp T ≤ 2 ^ 31 := by unfold DecoSpec.fineUp DecoSpec.fineDown; omega
  unfold DecoSpec.ceilingFx
  omega

theorem ceilingPressureFx_range (low high : ℕ) (reference surface : ℤ) (T a : Fin 16 → ℤ)
    (b : Fin 16 → ℕ) (hT : ∀ i, T i ≤ 2 ^ 44) :
    0 ≤ ceilingPressureFx low high reference surface T a b ∧
      ceilingPressureFx low high reference surface T a b ≤ 2 ^ 44 := by
  unfold ceilingPressureFx
  constructor
  · exact (Finset.le_fold_max _).mpr (.inl le_rfl)
  · exact (Finset.fold_max_le _).mpr ⟨by norm_num, fun i _ => (ceilingFx_le _ _ _ _ _ _ _ (hT i)).2⟩

/-- The model's ceiling as an absolute pressure. -/
def ceilingPressureOf (m : deco_core.model.DecoModel) : ℤ :=
  ceilingPressureFx m.gradient_factors.low.val m.gradient_factors.high.val (referenceFx m)
    m.environment.surface_pressure.val (totalFx m.tissues) (blendedAFx m.tissues m.variant)
    (blendedBFx m.tissues m.variant)

/-- The model's ceiling as a depth, in micrometres. -/
def ceilingOf (m : deco_core.model.DecoModel) : ℤ :=
  ceilingAtFx m.environment.surface_pressure.val m.environment.meters_per_bar.val.toNat
    (ceilingPressureOf m)

/-- `DecoModel::ceiling`. -/
theorem ceiling_depth_spec (m : deco_core.model.DecoModel) (hm : ModelValid m) :
    deco_core.model.DecoModel.ceiling m ⦃ r => r.val = ceilingOf m ⦄ := by
  unfold deco_core.model.DecoModel.ceiling
  step with ceiling_spec m hm as ⟨p, hp⟩
  have hr := ceilingPressureFx_range m.gradient_factors.low.val m.gradient_factors.high.val
    (referenceFx m) m.environment.surface_pressure.val (totalFx m.tissues)
    (blendedAFx m.tissues m.variant) (blendedBFx m.tissues m.variant)
    (fun i => (hm.holds.tensions i).2.2)
  rw [← hp] at hr
  step with ceiling_at_spec m.environment hm.environment p hr.1 hr.2 as ⟨r, hr'⟩
  rw [hr', hp]; rfl

/-- At the ceiling's depth the pressure is at least the ceiling's: rounding the
depth never puts the ceiling too shallow. -/
theorem ceilingOf_safe (m : deco_core.model.DecoModel) (hm : ModelValid m) :
    0 ≤ ceilingOf m ∧ ceilingPressureOf m ≤ DecoSpec.ambientFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat (ceilingOf m) := by
  have hs0 := hm.environment.surface_pos
  have hm0 := hm.environment.water_pos
  have hm1 := hm.environment.water_max
  have hr := ceilingPressureFx_range m.gradient_factors.low.val m.gradient_factors.high.val
    (referenceFx m) m.environment.surface_pressure.val (totalFx m.tissues)
    (blendedAFx m.tissues m.variant) (blendedBFx m.tissues m.variant)
    (fun i => (hm.holds.tensions i).2.2)
  have hr' : 0 ≤ ceilingPressureOf m ∧ ceilingPressureOf m ≤ 2 ^ 44 := hr
  unfold ceilingOf ceilingAtFx DecoSpec.ambientFx
  refine ⟨(depthOver_range _ _ (by omega) (by omega)).1, ?_⟩
  have := depthOver_covers (max (ceilingPressureOf m - m.environment.surface_pressure.val) 0)
    m.environment.meters_per_bar.val.toNat (by omega) (by omega) (by omega)
  omega

end DecoLink
