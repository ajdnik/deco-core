import DecoModel.Verification.Start

/-!
# Everything the public API makes is what the theorems ask for

`record_spec`, `step_spec`, `plan_ascent_spec` and the rest start from a valid model, gas,
loop or site. This file proves that the constructors return nothing else, and that every
call that changes a model keeps it so: `ModelBuilt` holds from the model's first moment on.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### Shares, gases, gradient factors and loops -/

/-- A share as the constructors of `Fraction` make it: at most the whole. -/
def ShareValid (f : deco_core.units.Fraction) : Prop := f.val ≤ 2 ^ 31

/-- `Fraction::from_ppm`, for any number: it stops at the whole. -/
theorem from_ppm_valid (ppm : Std.U32) :
    deco_core.units.Fraction.from_ppm ppm ⦃ r => ShareValid r ⦄ := by
  by_cases h : ppm.val < 1000000
  · refine WP.spec_mono (from_ppm_spec ppm h) fun r hr => ?_
    unfold ShareValid
    rw [hr]
    omega
  · have hge : ppm ≥ 1000000#u32 := by scalar_tac
    unfold deco_core.units.Fraction.from_ppm
    simp only [hge, ite_true]
    exact WP.spec_mono fraction_one_spec fun r hr => hr.le

theorem from_percent_valid (percent : Std.U32) :
    deco_core.units.Fraction.from_percent percent ⦃ r => ShareValid r ⦄ := by
  unfold deco_core.units.Fraction.from_percent core.num.U32.saturating_mul
    rust_primitives.arithmetic.saturating_mul_u32
  exact spec_ok_bind (from_ppm_valid _)

theorem from_permille_valid (permille : Std.U32) :
    deco_core.units.Fraction.from_permille permille ⦃ r => ShareValid r ⦄ := by
  unfold deco_core.units.Fraction.from_permille core.num.U32.saturating_mul
    rust_primitives.arithmetic.saturating_mul_u32
  exact spec_ok_bind (from_ppm_valid _)

/-- `Fraction::from_bits`, for any number. -/
theorem from_bits_valid (bits : Std.U32) :
    deco_core.units.Fraction.from_bits bits ⦃ r =>
      r.val = min bits.val (2 ^ 31) ∧ ShareValid r ⦄ := by
  unfold deco_core.units.Fraction.from_bits ShareValid
  step with fraction_one_spec as ⟨one, hone⟩
  by_cases h : bits > one
  · have h' : one.val < bits.val := by scalar_tac
    simp only [h, ite_true, WP.spec_ok]
    omega
  · have h' : bits.val ≤ one.val := by scalar_tac
    simp only [h, ite_false, WP.spec_ok]
    omega

/-- `Gas::new` makes a gas whose parts are at most the whole, or refuses. The helium
loses the step by which two rounded shares can exceed it. -/
theorem gas_new_spec (o2 he : deco_core.units.Fraction) (ho : ShareValid o2) :
    deco_core.gas.Gas.new o2 he ⦃ r =>
      (∃ g, r = .Ok g ∧ GasValid g ∧ g.o2 = o2 ∧ g.he.val = min he.val (2 ^ 31 - o2.val) ∧
        o2.val + he.val ≤ 2 ^ 31 + 1) ∨
      (r = .Err .ImpossibleMix ∧ 2 ^ 31 + 1 < o2.val + he.val) ⦄ := by
  unfold ShareValid at ho
  unfold deco_core.gas.Gas.new deco_core.units.Fraction.to_bits
  simp only [bind_ok]
  step with complement_spec o2 ho as ⟨room, hroom⟩
  step as ⟨i, hi⟩
  by_cases h : he > i
  · have h' : i.val < he.val := by scalar_tac
    simp only [h, ite_true, WP.spec_ok]
    exact .inr ⟨trivial, by omega⟩
  · have h' : he.val ≤ i.val := by scalar_tac
    simp only [h, ite_false]
    step with fraction_min_spec as ⟨f, hf⟩
    exact .inl ⟨_, rfl, by unfold GasValid; simp only; omega, rfl, by simp only; omega,
      by omega⟩

theorem gas_from_percent_valid (o2 he : Std.U32) :
    deco_core.gas.Gas.from_percent o2 he ⦃ r =>
      (∃ g, r = .Ok g ∧ GasValid g) ∨ r = .Err .ImpossibleMix ⦄ := by
  unfold deco_core.gas.Gas.from_percent
  step as ⟨i, hi⟩
  split
  · exact (WP.spec_ok _).mpr (Or.inr rfl)
  step with from_percent_valid as ⟨a, ha⟩
  step with from_percent_valid as ⟨b, hb⟩
  refine WP.spec_mono (gas_new_spec a b ha) ?_
  rintro r (⟨g, hr, hg, -⟩ | ⟨hr, -⟩)
  · exact .inl ⟨g, hr, hg⟩
  · exact .inr hr

theorem air_spec : deco_core.gas.Gas.AIR ⦃ g =>
    GasValid g ∧ g.o2.val = 450971566 ∧ g.he.val = 0 ⦄ := by
  unfold deco_core.gas.Gas.AIR deco_core.units.Fraction.from_percent
  have hmul : core.num.U32.saturating_mul 21#u32 10000#u32 ⦃ r => r.val = 210000 ⦄ := by
    unfold core.num.U32.saturating_mul rust_primitives.arithmetic.saturating_mul_u32
    have h1 : (21#u32 : Std.U32).val = 21 := by simp
    have h2 : (10000#u32 : Std.U32).val = 10000 := by simp
    have hmax : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    refine (WP.spec_ok _).mpr ?_
    change (BitVec.ofNat 32 (min (UScalar.max .U32)
      ((21#u32 : Std.U32).val * (10000#u32 : Std.U32).val))).toNat = _
    rw [h1, h2, hmax, BitVec.toNat_ofNat]
    norm_num
  step with hmul as ⟨i, hi⟩
  step with from_ppm_spec i (by omega) as ⟨f, hf⟩
  have hf' : f.val = 450971566 := by rw [hf, hi]; norm_num
  have h0 : deco_core.units.Fraction.ZERO.val = 0 := by simp [deco_core.units.Fraction.ZERO]
  refine ⟨?_, hf', h0⟩
  unfold GasValid
  simp only [hf', h0]
  norm_num

/-- The other gases the crate names. -/
theorem named_gases_valid :
    deco_core.gas.Gas.OXYGEN ⦃ g => GasValid g ⦄ ∧ deco_core.gas.Gas.EAN50 ⦃ g => GasValid g ⦄ := by
  have h0 : deco_core.units.Fraction.ZERO.val = 0 := by simp [deco_core.units.Fraction.ZERO]
  constructor
  · unfold deco_core.gas.Gas.OXYGEN GasValid
    step with fraction_one_spec as ⟨f, hf⟩
    rw [hf, h0, Nat.add_zero]
  · unfold deco_core.gas.Gas.EAN50 GasValid
    step with from_percent_valid as ⟨f, hf⟩
    unfold ShareValid at hf
    rw [h0]
    exact hf

/-- Gradient factors as their constructors make them: shares of the whole. -/
def FactorsValid (g : deco_core.gradient.GradientFactors) : Prop :=
  ShareValid g.low ∧ ShareValid g.high

theorem factors_new_valid (low high : deco_core.units.Fraction) (hl : ShareValid low)
    (hh : ShareValid high) :
    deco_core.gradient.GradientFactors.new low high ⦃ r => FactorsValid r ⦄ :=
  (WP.spec_ok _).mpr ⟨hl, hh⟩

theorem factors_from_percent_valid (low high : Std.U32) :
    deco_core.gradient.GradientFactors.from_percent low high ⦃ r =>
      (∃ g, r = .Ok g ∧ FactorsValid g ∧ low.val ≤ 100 ∧ high.val ≤ 100) ∨
      ((∃ e, r = .Err e) ∧ (100 < low.val ∨ 100 < high.val)) ⦄ := by
  unfold deco_core.gradient.GradientFactors.from_percent deco_core.gradient.GradientFactors.new
  split
  · next h => exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, .inl (by scalar_tac)⟩)
  next h1 =>
  split
  · next h => exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, .inr (by scalar_tac)⟩)
  next h2 =>
  step with from_percent_valid as ⟨a, ha⟩
  step with from_percent_valid as ⟨b, hb⟩
  exact .inl ⟨_, rfl, ⟨ha, hb⟩, by scalar_tac, by scalar_tac⟩

/-- The gradient factors the crate names. -/
theorem named_factors_valid :
    deco_core.gradient.GradientFactors.RAW ⦃ r => FactorsValid r ⦄ ∧
      deco_core.gradient.GradientFactors.MODERATE ⦃ r => FactorsValid r ⦄ ∧
      deco_core.gradient.GradientFactors.CONSERVATIVE ⦃ r => FactorsValid r ⦄ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold deco_core.gradient.GradientFactors.RAW
    step with fraction_one_spec as ⟨f, hf⟩
    exact ⟨hf.le, hf.le⟩
  · unfold deco_core.gradient.GradientFactors.MODERATE
    step with from_percent_valid as ⟨f, hf⟩
    step with from_percent_valid as ⟨g, hg⟩
    exact ⟨hf, hg⟩
  · unfold deco_core.gradient.GradientFactors.CONSERVATIVE
    step with from_percent_valid as ⟨f, hf⟩
    step with from_percent_valid as ⟨g, hg⟩
    exact ⟨hf, hg⟩

/-- `Rebreather::new` makes a loop the model's theorems hold for, or refuses. -/
theorem rebreather_new_spec (setpoint : deco_core.units.Bar) (diluent : deco_core.gas.Gas)
    (hg : GasValid diluent) :
    deco_core.ccr.Rebreather.new setpoint diluent ⦃ r =>
      (∃ c, r = .Ok c ∧ LoopValid c ∧ c.setpoint = setpoint ∧ c.diluent = diluent) ∨
      ((∃ e, r = .Err e) ∧ ¬ (0 < setpoint.val ∧ setpoint.val ≤ 2 ^ 44)) ⦄ := by
  unfold deco_core.ccr.Rebreather.new
  simp only [pressure_eq, bind_ok]
  by_cases h : 0 < setpoint.val ∧ setpoint.val ≤ 2 ^ 44
  · rw [ite_eq_left h]
    simp only [result_branch_ok, bind_ok]
    exact (WP.spec_ok _).mpr (Or.inl ⟨_, rfl, ⟨h.1, h.2, hg⟩, rfl, rfl⟩)
  · rw [ite_eq_right h]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, h⟩)

theorem set_setpoint_spec (c : deco_core.ccr.Rebreather) (hc : LoopValid c)
    (setpoint : deco_core.units.Bar) :
    deco_core.ccr.Rebreather.set_setpoint c setpoint ⦃ r c' =>
      LoopValid c' ∧ ((r = .Ok () ∧ c'.setpoint = setpoint ∧ c'.diluent = c.diluent) ∨
        ((∃ e, r = .Err e) ∧ c' = c)) ⦄ := by
  unfold deco_core.ccr.Rebreather.set_setpoint
  step with rebreather_new_spec setpoint c.diluent hc.diluent as ⟨r, hr⟩
  rcases hr with ⟨d, hr, hd, h1, h2⟩ | ⟨⟨e, hr⟩, -⟩
  · subst hr
    simp only [result_branch_ok, bind_ok]
    exact (WP.spec_ok _).mpr ⟨hd, Or.inl ⟨rfl, h1, h2⟩⟩
  · subst hr
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr ⟨hc, Or.inr ⟨⟨_, rfl⟩, rfl⟩⟩

/-! ### Sites -/

/-- A site as `Environment::new` makes it: the surface pressure is above water vapour
and at most 16 bar, and there are 1 to 100 metres of water to the bar. -/
structure SiteValid (e : deco_core.environment.Environment) : Prop where
  surface_min : DecoSpec.vapourFx < e.surface_pressure.val
  surface_max : e.surface_pressure.val ≤ 2 ^ 44
  water_min : 1000000 ≤ e.meters_per_bar.val
  water_max : e.meters_per_bar.val ≤ 100000000

theorem SiteValid.valid {e : deco_core.environment.Environment} (h : SiteValid e) :
    EnvironmentValid e := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold DecoSpec.vapourFx at h1
  exact ⟨by omega, h2, by omega, by omega⟩

theorem meters_const (n : Std.I64) (h0 : 0 ≤ n.val) (h : n.val ≤ 1000000) :
    deco_core.units.Meters.new n ⦃ r => r.val = n.val * 1000000 ⦄ := by
  have h2 : (1000000#i64 : Std.I64).val = 1000000 := by simp
  unfold deco_core.units.Meters.new
  step with i64_saturating_mul_spec n 1000000#i64 (by rw [h2]; omega) (by rw [h2]; omega)
    as ⟨r, hr⟩
  rw [hr]

/-- `Environment::new` passes exactly the sites `SiteValid` describes. -/
theorem environment_new_spec (surface : deco_core.units.Bar) (water : deco_core.units.Meters) :
    deco_core.environment.Environment.new surface water ⦃ r =>
      (r = .Ok { surface_pressure := surface, meters_per_bar := water } ∧
        SiteValid { surface_pressure := surface, meters_per_bar := water }) ∨
      ((∃ e, r = .Err e) ∧
        ¬ SiteValid { surface_pressure := surface, meters_per_bar := water }) ⦄ := by
  have hmin : deco_core.environment.MIN_M_PER_BAR ⦃ r => r.val = 1000000 ⦄ := by
    unfold deco_core.environment.MIN_M_PER_BAR
    refine WP.spec_mono (meters_const 1#i64 (by decide) (by decide)) fun r hr => ?_
    rw [hr]; decide
  have hmax : deco_core.environment.MAX_M_PER_BAR ⦃ r => r.val = 100000000 ⦄ := by
    unfold deco_core.environment.MAX_M_PER_BAR
    refine WP.spec_mono (meters_const 100#i64 (by decide) (by decide)) fun r hr => ?_
    rw [hr]; decide
  unfold deco_core.environment.Environment.new
  simp only [pressure_eq, bind_ok]
  by_cases h : 0 < surface.val ∧ surface.val ≤ 2 ^ 44
  swap
  · rw [ite_eq_right h]
    simp only [result_branch_err, bind_ok, result_from_residual]
    refine (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun hs => h ?_⟩)
    have h1 := hs.surface_min
    unfold DecoSpec.vapourFx at h1
    exact ⟨by simp only at h1; omega, hs.surface_max⟩
  rw [ite_eq_left h]
  simp only [result_branch_ok, bind_ok]
  step with water_vapour_spec as ⟨v, hv⟩
  step with bar_le_spec as ⟨b, hb⟩
  by_cases h1 : surface.val ≤ v.val
  · have hb' : b = true := by rw [hb]; exact decide_eq_true h1
    simp only [hb', ite_true]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun hs => by
      have := hs.surface_min; simp only at this; omega⟩)
  have hb' : b = false := by rw [hb]; exact decide_eq_false h1
  simp only [hb', Bool.false_eq_true, ite_false]
  step with hmin as ⟨lo, hlo⟩
  simp only [meters_lt_eq, bind_ok]
  by_cases h2 : water.val < lo.val
  · simp only [h2, decide_true, ite_true]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun hs => by
      have := hs.water_min; simp only at this; omega⟩)
  simp only [h2, decide_false, Bool.false_eq_true, ite_false]
  step with hmax as ⟨hi, hhi⟩
  simp only [meters_gt_eq, bind_ok]
  by_cases h3 : hi.val < water.val
  · simp only [h3, decide_true, ite_true]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun hs => by
      have := hs.water_max; simp only at this; omega⟩)
  simp only [h3, decide_false, Bool.false_eq_true, ite_false]
  exact (WP.spec_ok _).mpr (Or.inl ⟨rfl, by simp only; omega, h.2, by simp only; omega,
    by simp only; omega⟩)

/-- The sites the crate names. -/
theorem named_sites_valid :
    deco_core.environment.Environment.SEA_LEVEL_SALT ⦃ e => SiteValid e ⦄ ∧
      deco_core.environment.Environment.SEA_LEVEL_FRESH ⦃ e => SiteValid e ⦄ := by
  have hstd : deco_core.units.Bar.STANDARD_ATMOSPHERE ⦃ r =>
      DecoSpec.vapourFx < r.val ∧ r.val ≤ 2 ^ 44 ⦄ := by
    have h1 : (1013250#i64 : Std.I64).val = 1013250 := by simp
    have h2 : (1000000#u32 : Std.U32).val = 1000000 := by simp
    unfold deco_core.units.Bar.STANDARD_ATMOSPHERE deco_core.units.Bar.from_microbar
    step with binary_spec as ⟨r, hr⟩
    rw [hr]; decide
  have hsalt : deco_core.environment.SALT_WATER_M_PER_BAR ⦃ r => r.val = 10000000 ⦄ := by
    unfold deco_core.environment.SALT_WATER_M_PER_BAR
    refine WP.spec_mono (meters_const 10#i64 (by decide) (by decide)) fun r hr => ?_
    rw [hr]; decide
  have hfresh : deco_core.environment.FRESH_WATER_M_PER_BAR ⦃ r => r.val = 10200000 ⦄ := by
    have h1 : (1020#i64 : Std.I64).val = 1020 := by simp
    have h2 : (10000#i64 : Std.I64).val = 10000 := by simp
    unfold deco_core.environment.FRESH_WATER_M_PER_BAR deco_core.units.Meters.from_cm
    step with i64_saturating_mul_spec 1020#i64 10000#i64 (by rw [h1, h2]; norm_num)
      (by rw [h1, h2]; norm_num) as ⟨r, hr⟩
    rw [hr]; norm_num
  constructor
  · unfold deco_core.environment.Environment.SEA_LEVEL_SALT
    step with hstd as ⟨p, hp0, hp1⟩
    step with hsalt as ⟨w, hw⟩
    exact ⟨hp0, hp1, by simp only; omega, by simp only; omega⟩
  · unfold deco_core.environment.Environment.SEA_LEVEL_FRESH
    step with hstd as ⟨p, hp0, hp1⟩
    step with hfresh as ⟨w, hw⟩
    exact ⟨hp0, hp1, by simp only; omega, by simp only; omega⟩

/-- `mul_shift` by 32 returns for any two numbers. -/
theorem mul_shift_returns (a b : Std.U64) :
    deco_core.fixed.mul_shift a b 32#u32 ⦃ _ => True ⦄ := by
  have h64 : core.num.U64.BITS.val = 64 := by simp [core.num.U64.BITS]
  unfold deco_core.fixed.mul_shift
  have hcontains : core.ops.range.Range.contains core.U32.Insts.CoreCmpPartialOrdU32
      core.U32.Insts.CoreCmpPartialOrdU32 core.U32.Insts.CoreCmpPartialOrdU32
      { start := 1#u32, «end» := core.num.U64.BITS } 32#u32 ⦃ r => r = true ⦄ := by
    unfold core.ops.range.Range.contains core.ops.range.bound_le core.ops.range.bound_lt
    simp [core.U32.Insts.CoreCmpPartialOrdU32, core.mkUPartialOrd, h64]
    rw [show compare 1 32 = Ordering.lt from rfl, show compare 32 64 = Ordering.lt from rfl]
    simp
  step with hcontains as ⟨b1, hb1⟩
  subst hb1
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step with mul_wide_spec as ⟨high, low, hw⟩
  step as ⟨i, hi⟩
  split
  · exact (WP.spec_ok _).mpr trivial
  step with u32_wrapping_sub_spec 32#u32 1#u32 (by decide) as ⟨i1, hi1⟩
  have hi1' : i1.val = 31 := by rw [hi1]
  step as ⟨i2, hi2⟩
  step as ⟨half, hhalf⟩
  step with u32_wrapping_sub_spec core.num.U64.BITS 32#u32 (by rw [h64]; decide) as ⟨i3, hi3⟩
  have hi3' : i3.val = 32 := by rw [hi3, UScalarTy.U64_numBits_eq]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨joined, hj⟩
  unfold core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  exact (WP.spec_ok _).mpr trivial

/-- A call that returns can be followed by anything that holds for whatever it returned. -/
theorem returns_bind {α β : Type} {x : RustM α} {k : α → RustM β} {Q : β → Prop}
    (hx : x ⦃ _ => True ⦄) (hk : ∀ a, k a ⦃ Q ⦄) : (do let a ← x; k a) ⦃ Q ⦄ := by
  obtain ⟨r, hr, -⟩ := WP.spec_imp_exists hx
  rw [hr]
  simp only [bind_ok]
  exact hk r

theorem ok_returns {α : Type} (x : α) : (ok x : RustM α) ⦃ _ => True ⦄ := (WP.spec_ok _).mpr trivial

/-- `atmospheric_pressure` returns for any altitude: nothing in it can panic. -/
theorem atmospheric_pressure_returns (altitude : deco_core.units.Meters) :
    deco_core.environment.atmospheric_pressure altitude ⦃ _ => True ⦄ := by
  have hone : (1#i64 <<< 32#i32 : RustM Std.I64) ⦃ _ => True ⦄ := by
    step as ⟨i⟩
  have height : (8#i64 <<< 56#i32 : RustM Std.I64) ⦃ i => i.val = 2 ^ 59 ⦄ := by
    step as ⟨i, hi⟩
    rw [hi, i64_size, show ((8 : ℤ) <<< 56) = 2 ^ 59 by decide,
      bmod_exact _ (by norm_num) (by norm_num)]
  unfold deco_core.environment.atmospheric_pressure
  refine returns_bind hone fun i => ?_
  refine returns_bind (WP.spec_mono (scale_spec _ _) fun _ _ => trivial) fun i1 => ?_
  refine returns_bind (ok_returns _) fun base => ?_
  have htry : core.U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from base ⦃ _ => True ⦄ := by
    unfold core.U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from
    split
    · exact ok_returns _
    · refine returns_bind (ok_returns _) fun a => ?_
      refine returns_bind (ok_returns _) fun b => ?_
      split
      · exact ok_returns _
      · exact returns_bind (ok_returns _) fun c => ok_returns _
  refine returns_bind htry fun r => ?_
  have hok : core.result.Result.ok r ⦃ _ => True ⦄ := by
    cases r <;> exact ok_returns _
  refine returns_bind hok fun o => ?_
  have hthen : core.option.Option.and_then
      deco_core.P.Insts.CoreOpsFunctionFnOnceTupleU64OptionI64 o deco_core.fixed.log2 ⦃ _ => True ⦄ := by
    unfold core.option.Option.and_then
    cases o with
    | none => exact ok_returns _
    | some x => exact WP.spec_mono (log2_spec x) fun _ _ => trivial
  refine returns_bind hthen fun log => ?_
  have hfilter : core.option.Option.filter
      deco_core.environment.atmospheric_pressure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I64Bool
      log () ⦃ _ => True ⦄ := by
    unfold core.option.Option.filter
    cases log with
    | none => exact ok_returns _
    | some x =>
      simp only [deco_core.environment.atmospheric_pressure.closure.Insts.CoreOpsFunctionFnOnceTupleShared0I64Bool.call_once]
      step with height as ⟨j, hj⟩
      step as ⟨k, hk⟩
      split <;> exact ok_returns _
  refine returns_bind hfilter fun o1 => ?_
  cases o1 with
  | none => exact ok_returns _
  | some x =>
    refine returns_bind (WP.spec_mono height fun _ _ => trivial) fun i2 => ?_
    refine returns_bind (WP.spec_mono (i64_min_spec _ _) fun _ _ => trivial) fun l => ?_
    refine returns_bind (ok_returns _) fun i3 => ?_
    refine returns_bind (WP.spec_mono (scale_spec _ _) fun _ _ => trivial) fun i4 => ?_
    refine returns_bind (ok_returns _) fun power => ?_
    have hstd : deco_core.units.Bar.STANDARD_ATMOSPHERE ⦃ _ => True ⦄ := by
      unfold deco_core.units.Bar.STANDARD_ATMOSPHERE deco_core.units.Bar.from_microbar
      have h1 : (1013250#i64 : Std.I64).val = 1013250 := by simp
      have h2 : (1000000#u32 : Std.U32).val = 1000000 := by simp
      step with binary_spec as ⟨r, hr⟩
    refine returns_bind hstd fun b => ?_
    refine returns_bind (WP.spec_mono (unsigned_abs_spec _) fun _ _ => trivial) fun standard => ?_
    refine returns_bind (WP.spec_mono (exp2_spec _) fun _ _ => trivial) fun i5 => ?_
    refine returns_bind (mul_shift_returns _ _) fun i6 => ?_
    refine returns_bind (WP.spec_mono (i64_try_from_u64_spec _) fun _ _ => trivial) fun r1 => ?_
    refine returns_bind ?_ fun i7 => ok_returns _
    cases r1 <;> exact ok_returns _

/-- `Environment::fresh_at_altitude` makes a valid site, or refuses. -/
theorem fresh_at_altitude_spec (altitude : deco_core.units.Meters) :
    deco_core.environment.Environment.fresh_at_altitude altitude ⦃ r =>
      (∃ e, r = .Ok e ∧ SiteValid e) ∨ ∃ e, r = .Err e ⦄ := by
  have hfresh : deco_core.environment.FRESH_WATER_M_PER_BAR ⦃ _ => True ⦄ := by
    unfold deco_core.environment.FRESH_WATER_M_PER_BAR deco_core.units.Meters.from_cm
      core.num.I64.saturating_mul rust_primitives.arithmetic.saturating_mul_i64
    exact spec_ok_bind ((WP.spec_ok _).mpr trivial)
  unfold deco_core.environment.Environment.fresh_at_altitude
  step with atmospheric_pressure_returns as ⟨p⟩
  step with hfresh as ⟨w⟩
  refine WP.spec_mono (environment_new_spec p w) ?_
  rintro r (⟨hr, hs⟩ | ⟨hr, -⟩)
  · exact .inl ⟨_, hr, hs⟩
  · exact .inr hr

/-! ### Models -/

/-- A model as the public API makes and leaves it: valid, at a valid site, and with a
gradient reference no shallower than the surface. -/
structure ModelBuilt (m : deco_core.model.DecoModel) : Prop where
  valid : ModelValid m
  site : SiteValid m.environment
  deep : ∀ r ∈ referenceValue m.gradient_reference, m.environment.surface_pressure.val ≤ r

/-- Everything the planner's theorems ask of a model. -/
theorem ModelBuilt.start {m : deco_core.model.DecoModel} (h : ModelBuilt m) : StartValid m :=
  ⟨h.valid.environment, h.site.water_max, h.valid.low, h.valid.high, h.valid.reference⟩

theorem ModelBuilt.factors {m : deco_core.model.DecoModel} (h : ModelBuilt m) :
    FactorsValid m.gradient_factors := ⟨h.valid.low, h.valid.high⟩

/-- A refreshed reference stays between the surface and 16 bar. -/
theorem refreshFx_between (low : ℕ) (surface : ℤ) (T a : Fin 16 → ℤ) (b : Fin 16 → ℕ)
    (owes : Bool) (old : Option ℤ) (hs : surface ≤ 2 ^ 44) (hT : ∀ i, T i ≤ 2 ^ 44)
    (hold : ∀ r ∈ old, surface ≤ r ∧ r ≤ 2 ^ 44) :
    ∀ r ∈ DecoSpec.refreshFx low surface T a b owes old, surface ≤ r ∧ r ≤ 2 ^ 44 := by
  intro x hx
  have hd := deepestFx_le low surface (2 ^ 44) T a b hs hT
  unfold DecoSpec.refreshFx at hx
  simp only at hx
  generalize DecoSpec.deepestFx _ _ _ _ _ = deepest at hx hd
  split at hx
  · split at hx
    · split at hx
      · split at hx
        · simp only [Option.mem_def, Option.some.injEq] at hx; omega
        · exact hold x hx
      · simp only [Option.mem_def, Option.some.injEq] at hx; omega
    · exact hold x hx
  · simp at hx

theorem Stepped.built {m r : deco_core.model.DecoModel} {step : ℕ → Bool → ℤ → ℤ}
    {l : List DecoSpec.Exposure} (h : Stepped m r step l) (hm : ModelBuilt m)
    (hr : ModelValid r) : ModelBuilt r := by
  refine ⟨hr, h.environment ▸ hm.site, fun x hx => ?_⟩
  rw [h.reference] at hx
  rw [h.environment]
  exact (refreshFx_between _ _ _ _ _ _ _ hm.site.surface_max
    (fun i => (hr.holds.tensions i).2.2)
    (fun r hr => ⟨hm.deep r hr, (hm.valid.reference r hr).2⟩) x hx).1

/-- Every call that records a segment of a dive keeps a model as the API makes it. -/
theorem Recorded.built {m r : deco_core.model.DecoModel} {s : DecoSpec.Segment} {Refused : Prop}
    {outcome : core.result.Result Unit deco_core.error.Error} (hm : ModelBuilt m)
    (h : Recorded m s Refused outcome r) : ModelBuilt r := by
  rcases h with ⟨-, -, hv, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h, -⟩
  · rw [h]; exact hm
  · exact Stepped.built h hm hv
  · rw [h]; exact hm

/-- The same for the calls that take a pressure. -/
theorem Outcome.built {m r : deco_core.model.DecoModel} {t : ℕ} {Refused : Prop}
    {step : ℕ → Bool → ℤ → ℤ} {l : List DecoSpec.Exposure}
    {outcome : core.result.Result Unit deco_core.error.Error} (hm : ModelBuilt m)
    (h : Outcome m (fun n => Stepped m n step l) t Refused outcome r) : ModelBuilt r := by
  rcases h with ⟨-, -, hv, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, h, -⟩
  · rw [h]; exact hm
  · exact h.built hm hv
  · rw [h]; exact hm

theorem ModelValid.rested {m : deco_core.model.DecoModel} (h : ModelValid m) :
    ModelValid { m with gradient_reference := none } :=
  ⟨h.holds, h.environment, h.low, h.high, fun r hr => by simp [referenceValue] at hr⟩

/-- `r` is `m` after a surface interval: a step, and then no gradient reference. -/
def Rested (m : deco_core.model.DecoModel) (step : ℕ → Bool → ℤ → ℤ)
    (l : List DecoSpec.Exposure) (r : deco_core.model.DecoModel) : Prop :=
  ∃ n, Stepped m n step l ∧ r = { n with gradient_reference := none }

theorem Rested.valid {m r : deco_core.model.DecoModel} {step : ℕ → Bool → ℤ → ℤ}
    {l : List DecoSpec.Exposure} (h : Rested m step l r) (hm : ModelValid m)
    (hr : Holds r.tissues r.oxygen) : ModelValid r := by
  obtain ⟨n, hn, rfl⟩ := h
  exact (hn.valid hm hr).rested

theorem Outcome.rested_built {m r : deco_core.model.DecoModel} {t : ℕ} {Refused : Prop}
    {step : ℕ → Bool → ℤ → ℤ} {l : List DecoSpec.Exposure}
    {outcome : core.result.Result Unit deco_core.error.Error} (hm : ModelBuilt m)
    (h : Outcome m (Rested m step l) t Refused outcome r) : ModelBuilt r := by
  rcases h with ⟨-, -, hv, ⟨-, h⟩ | ⟨-, n, hn, h⟩⟩ | ⟨-, h, -⟩
  · rw [h]; exact hm
  · subst h
    exact ⟨hv, hn.environment ▸ hm.site, fun r hr => by simp [referenceValue] at hr⟩
  · rw [h]; exact hm

/-- What every call that takes a pressure and a duration does, once it has a next model. -/
theorem outcome_of_next (m : deco_core.model.DecoModel) (After : deco_core.model.DecoModel → Prop)
    (t : ℕ) (Refused : Prop) (hR : ¬ Refused) (ht : 0 < t)
    (hvalid : ∀ n, After n → Holds n.tissues n.oxygen → ModelValid n)
    (n : deco_core.model.DecoModel) (hn : After n) :
    (do
      let r2 ← deco_core.model.DecoModel.validate n
      let cf2 ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), n)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
            Unit (core.convert.From.Blanket deco_core.error.Error) residual
        ok (r3, m) : RustM (core.result.Result Unit deco_core.error.Error ×
          deco_core.model.DecoModel)) ⦃ outcome r => Outcome m After t Refused outcome r ⦄ := by
  step with validate_spec n as ⟨v, hv⟩
  rcases hv with ⟨hv, hh⟩ | ⟨⟨e, hv⟩, hbad⟩
  · subst hv
    simp only [result_branch_ok, bind_ok]
    exact (WP.spec_ok _).mpr (Or.inl ⟨rfl, hR, hvalid n hn hh, .inr ⟨ht, hn⟩⟩)
  · subst hv
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inr ⟨n, hn, hbad⟩⟩)

/-- `DecoModel::record_pressure`: a stay at an absolute pressure. -/
theorem record_pressure_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (t : deco_core.units.Minutes) (g : deco_core.gas.Gas)
    (hg : GasValid g) (x : ℝ) :
    deco_core.model.DecoModel.record_pressure m p t g ⦃ outcome r =>
      Outcome m (fun r => Stepped m r (fun h helium T =>
            let inspired := DecoSpec.inspiredFx p.val (DecoSpec.gasShare helium g.o2.val g.he.val)
            DecoSpec.fxStep T inspired inspired t.val.toNat h)
          [⟨DecoSpec.openPpo2Fx g.o2.val p.val, x, t.val.toNat⟩])
        t.val.toNat (¬ (0 < p.val ∧ p.val ≤ 2 ^ 44) ∨ t.val < 0) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.record_pressure
  simp only [pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · rw [ite_eq_right hp]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (.inl hp)⟩)
  rw [ite_eq_left hp]
  simp only [result_branch_ok, nonnegative_eq, bind_ok]
  by_cases ht : 0 ≤ t.val
  swap
  · rw [ite_eq_right ht]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (by omega))⟩)
  rw [ite_eq_left ht]
  simp only [result_branch_ok, minutes_eq_zero, bind_ok]
  have hR : ¬ (¬ (0 < p.val ∧ p.val ≤ 2 ^ 44) ∨ t.val < 0) := by
    rintro (h | h)
    · exact h hp
    · omega
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true]
    refine (WP.spec_ok _).mpr (Or.inl ⟨rfl, ?_, hm, .inl ⟨by simp, rfl⟩⟩)
    rintro (h | h)
    · exact h hp
    · omega
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step as ⟨c, hc⟩
  have hc' : c = true := by rw [hc, hz]; simp; omega
  subst hc'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step with hold_spec m hm p t g hg hp.1.le hp.2 x as ⟨n, hn⟩
  exact outcome_of_next m (fun r => Stepped m r _ _) _ _ hR (by omega)
    (fun n hn hh => Stepped.valid hn hm hh) n hn

/-- `DecoModel::record_transit_pressure`: a move between two absolute pressures. -/
theorem record_transit_pressure_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p q : deco_core.units.Bar) (t : deco_core.units.Minutes) (g : deco_core.gas.Gas)
    (hg : GasValid g) (htop : t.val ≤ 2 ^ 50) (G : ℝ → ℝ) (x y : ℝ) :
    deco_core.model.DecoModel.record_transit_pressure m p q t g ⦃ outcome r =>
      Outcome m (fun r => Stepped m r (fun h helium T =>
            DecoSpec.fxStep T (DecoSpec.inspiredFx p.val (DecoSpec.gasShare helium g.o2.val g.he.val))
              (DecoSpec.inspiredFx q.val (DecoSpec.gasShare helium g.o2.val g.he.val)) t.val.toNat h)
          (DecoSpec.sliceExposures (DecoSpec.openPpo2Fx g.o2.val) G p.val q.val x y t.val.toNat))
        t.val.toNat (¬ (0 < p.val ∧ p.val ≤ 2 ^ 44) ∨ ¬ (0 < q.val ∧ q.val ≤ 2 ^ 44) ∨ t.val < 0 ∨
          (t.val = 0 ∧ p.val ≠ q.val)) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.record_transit_pressure
  simp only [pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · rw [ite_eq_right hp]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (.inl hp)⟩)
  rw [ite_eq_left hp]
  simp only [result_branch_ok, bind_ok]
  by_cases hq : 0 < q.val ∧ q.val ≤ 2 ^ 44
  swap
  · rw [ite_eq_right hq]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inl hq))⟩)
  rw [ite_eq_left hq]
  simp only [result_branch_ok, nonnegative_eq, bind_ok]
  by_cases ht : 0 ≤ t.val
  swap
  · rw [ite_eq_right ht]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inl (by omega))))⟩)
  rw [ite_eq_left ht]
  simp only [result_branch_ok, minutes_eq_zero, bar_eq, bind_ok]
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true]
    by_cases hs : p.val = q.val
    · simp only [hs, decide_true, ite_true]
      refine (WP.spec_ok _).mpr (Or.inl ⟨rfl, ?_, hm, .inl ⟨by simp, rfl⟩⟩)
      rintro (h | h | h | ⟨-, h⟩)
      · exact h (hs ▸ hp)
      · exact h hq
      · omega
      · exact h rfl
    · simp only [hs, decide_false, Bool.false_eq_true, ite_false]
      exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (.inr (.inr ⟨trivial, hs⟩)))⟩)
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step as ⟨c, hc⟩
  have hc' : c = true := by rw [hc, hz]; simp; omega
  subst hc'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step with ramp_spec m hm p q t g hg hp.1.le hp.2 hq.1.le hq.2 ht htop G x y as ⟨n, hn⟩
  refine outcome_of_next m (fun r => Stepped m r _ _) _ _ ?_ (by omega)
    (fun n hn hh => Stepped.valid hn hm hh) n hn
  rintro (h | h | h | ⟨h, -⟩)
  · exact h hp
  · exact h hq
  · omega
  · exact h

/-- `DecoModel::surface_interval_at`: a stay at an absolute pressure, after which there
is no gradient reference. -/
theorem surface_interval_at_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (t : deco_core.units.Minutes) (g : deco_core.gas.Gas)
    (hg : GasValid g) (x : ℝ) :
    deco_core.model.DecoModel.surface_interval_at m p t g ⦃ outcome r =>
      Outcome m (Rested m (fun h helium T =>
            let inspired := DecoSpec.inspiredFx p.val (DecoSpec.gasShare helium g.o2.val g.he.val)
            DecoSpec.fxStep T inspired inspired t.val.toNat h)
          [⟨DecoSpec.openPpo2Fx g.o2.val p.val, x, t.val.toNat⟩])
        t.val.toNat (¬ (0 < p.val ∧ p.val ≤ 2 ^ 44) ∨ t.val < 0) outcome r ⦄ := by
  have hz : deco_core.units.Minutes.ZERO.val = 0 := by simp [deco_core.units.Minutes.ZERO]
  unfold deco_core.model.DecoModel.surface_interval_at
  simp only [pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · rw [ite_eq_right hp]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (.inl hp)⟩)
  rw [ite_eq_left hp]
  simp only [result_branch_ok, nonnegative_eq, bind_ok]
  by_cases ht : 0 ≤ t.val
  swap
  · rw [ite_eq_right ht]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (.inr (by omega))⟩)
  rw [ite_eq_left ht]
  simp only [result_branch_ok, minutes_eq_zero, bind_ok]
  have hR : ¬ (¬ (0 < p.val ∧ p.val ≤ 2 ^ 44) ∨ t.val < 0) := by
    rintro (h | h)
    · exact h hp
    · omega
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true]
    refine (WP.spec_ok _).mpr (Or.inl ⟨rfl, ?_, hm, .inl ⟨by simp, rfl⟩⟩)
    rintro (h | h)
    · exact h hp
    · omega
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  step as ⟨c, hc⟩
  have hc' : c = true := by rw [hc, hz]; simp; omega
  subst hc'
  simp only [massert, ite_true]
  refine spec_ok_bind ?_
  step with hold_spec m hm p t g hg hp.1.le hp.2 x as ⟨n, hn⟩
  unfold deco_core.model.DecoModel.reset_gradient_reference
  refine spec_ok_bind ?_
  exact outcome_of_next m (Rested m _ _) _ _ hR (by omega)
    (fun n hn hh => Rested.valid hn hm hh) _ ⟨n, hn, rfl⟩

/-- `DecoModel::surface_interval_on`: the same at the site's surface pressure. -/
theorem surface_interval_on_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (t : deco_core.units.Minutes) (g : deco_core.gas.Gas) (hg : GasValid g) (x : ℝ) :
    deco_core.model.DecoModel.surface_interval_on m t g ⦃ outcome r =>
      Outcome m (Rested m (fun h helium T =>
            let inspired := DecoSpec.inspiredFx m.environment.surface_pressure.val
              (DecoSpec.gasShare helium g.o2.val g.he.val)
            DecoSpec.fxStep T inspired inspired t.val.toNat h)
          [⟨DecoSpec.openPpo2Fx g.o2.val m.environment.surface_pressure.val, x, t.val.toNat⟩])
        t.val.toNat (¬ (0 < m.environment.surface_pressure.val ∧
          m.environment.surface_pressure.val ≤ 2 ^ 44) ∨ t.val < 0) outcome r ⦄ := by
  unfold deco_core.model.DecoModel.surface_interval_on
    deco_core.environment.Environment.impl.surface_pressure
  exact spec_ok_bind (surface_interval_at_spec m hm _ t g hg x)

/-- `DecoModel::surface_interval`: a stay at the surface on air. It fails only for a
negative duration or tensions the model's check does not pass. -/
theorem surface_interval_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (t : deco_core.units.Minutes) (x : ℝ) :
    deco_core.model.DecoModel.surface_interval m t ⦃ outcome r =>
      Outcome m (Rested m (fun h helium T =>
            let inspired := DecoSpec.inspiredFx m.environment.surface_pressure.val
              (DecoSpec.gasShare helium 450971566 0)
            DecoSpec.fxStep T inspired inspired t.val.toNat h)
          [⟨DecoSpec.openPpo2Fx 450971566 m.environment.surface_pressure.val, x, t.val.toNat⟩])
        t.val.toNat (t.val < 0) outcome r ⦄ := by
  have hd0 : deco_core.units.Meters.ZERO.val = 0 := meters_zero
  have hs0 := hm.environment.surface_pos
  have hs1 := hm.environment.surface_max
  unfold deco_core.model.DecoModel.surface_interval
  simp only [nonnegative_eq, bind_ok]
  by_cases ht : 0 ≤ t.val
  swap
  · rw [ite_eq_right ht]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, rfl, .inl (by omega)⟩)
  rw [ite_eq_left ht]
  simp only [result_branch_ok, minutes_eq_zero, bind_ok]
  by_cases ht0 : t.val = 0
  · simp only [ht0, decide_true, ite_true]
    exact (WP.spec_ok _).mpr (Or.inl ⟨rfl, by omega, hm, .inl ⟨by simp, rfl⟩⟩)
  simp only [ht0, decide_false, Bool.false_eq_true, ite_false]
  have hnext : deco_core.model.DecoModel.surface_interval_unchecked m t ⦃ r =>
      Rested m (fun h helium T =>
            let inspired := DecoSpec.inspiredFx m.environment.surface_pressure.val
              (DecoSpec.gasShare helium 450971566 0)
            DecoSpec.fxStep T inspired inspired t.val.toNat h)
          [⟨DecoSpec.openPpo2Fx 450971566 m.environment.surface_pressure.val, x, t.val.toNat⟩] r ⦄ := by
    unfold deco_core.model.DecoModel.surface_interval_unchecked
      deco_core.model.DecoModel.record_unchecked deco_core.model.DecoModel.reset_gradient_reference
    step with air_spec as ⟨g, hg, ho, hh⟩
    step with ambient_at_spec m.environment deco_core.units.Meters.ZERO hm.environment hd0.ge
      as ⟨P, hP, hP0⟩
    have hP' : P.val = m.environment.surface_pressure.val := by
      rw [hP, hd0]
      unfold DecoSpec.ambientFx DecoSpec.waterPressureFx
      simp only [Int.sign_zero, zero_mul, add_zero]
      omega
    step with hold_spec m hm P t g hg hP0 (by omega) x as ⟨n, hn⟩
    rw [hP', ho, hh] at hn
    exact ⟨n, hn, rfl⟩
  step with hnext as ⟨n, hn⟩
  exact outcome_of_next m (Rested m _ _) _ _ (by omega) (by omega)
    (fun n hn hh => Rested.valid hn hm hh) n hn

/-! ### Making a model -/

theorem repeat_eq {α : Type} (inst : core.clone.Clone α) (x : α) (h : ∀ y, inst.clone y = ok y) :
    core.array.repeat 16#usize inst x = ok (Array.repeat 16#usize x) := by
  obtain ⟨r, hr, he⟩ := triple_iff_exists_ok.1 (core.array.repeat_spec 16#usize inst
    (fun y => triple_iff_exists_ok.2 ⟨y, h y, rfl⟩) x)
  rw [hr, he]

theorem entryAt_repeat {α : Type} (x : α) (i : Fin 16) : entryAt (Array.repeat 16#usize x) i = x := by
  fin_cases i <;> rfl

/-- A diver at rest on air holds what the model accepts, at any pressure above water
vapour and up to 16 bar. -/
theorem equilibrated_spec (p : deco_core.units.Bar) (g : deco_core.gas.Gas) (hg : GasValid g)
    (hh : g.he.val = 0) (h0 : DecoSpec.vapourFx < p.val) (h1 : p.val ≤ 2 ^ 44) :
    deco_core.tissue.Tissues.equilibrated_internal p g ⦃ t =>
      ∀ i, 0 ≤ (entryAt t.n2 i).val ∧ 0 ≤ (entryAt t.he i).val ∧ totalFx t i ≤ 2 ^ 44 ∧
        (entryAt t.n2 i).val = DecoSpec.inspiredFx p.val (2 ^ 31 - g.o2.val) ∧
        (entryAt t.he i).val = 0 ⦄ := by
  have hv : (0 : ℤ) < DecoSpec.vapourFx := by unfold DecoSpec.vapourFx; norm_num
  unfold deco_core.tissue.Tissues.equilibrated_internal
  step with inspired_spec p g (by rw [abs_le]; omega) hg as ⟨n2, he, hn, hhe⟩
  rw [repeat_eq _ _ (fun _ => rfl), repeat_eq _ _ (fun _ => rfl)]
  simp only [bind_ok]
  refine (WP.spec_ok _).mpr fun i => ?_
  have hr := portionFx_range (p.val - DecoSpec.vapourFx) (2 ^ 31 - g.o2.val - g.he.val) (by omega)
    (by omega)
  have hzero : he.val = 0 := by
    rw [hhe, hh]
    unfold DecoSpec.inspiredFx DecoSpec.portionFx DecoSpec.scaleFx
    simp
  unfold DecoSpec.inspiredFx at hn
  unfold totalFx
  simp only [entryAt_repeat, hzero, hn]
  rw [hh, Nat.sub_zero] at hr ⊢
  refine ⟨hr.1, le_rfl, by omega, rfl, trivial⟩

theorem fresh_clocks : deco_core.oxygen.OxygenExposure.new ⦃ o =>
    o.cns_fraction.val = 0 ∧ o.otu.val = 0 ⦄ := by
  unfold deco_core.oxygen.OxygenExposure.new
  exact (WP.spec_ok _).mpr ⟨by simp [deco_core.units.Scalar.ZERO], by simp [deco_core.units.Scalar.ZERO]⟩

/-- `DecoModel::new` returns a model as the API keeps it, at the site and with the
settings it was given. -/
theorem model_new_spec (e : deco_core.environment.Environment) (he : SiteValid e)
    (v : deco_core.tables.Variant) (f : deco_core.gradient.GradientFactors) (hf : FactorsValid f) :
    deco_core.model.DecoModel.new e v f ⦃ m =>
      ModelBuilt m ∧ m.environment = e ∧ m.variant = v ∧ m.gradient_factors = f ∧
        m.gradient_reference = none ∧ m.oxygen.cns_fraction.val = 0 ∧ m.oxygen.otu.val = 0 ∧
        ∀ i, (entryAt m.tissues.n2 i).val =
            DecoSpec.inspiredFx e.surface_pressure.val (2 ^ 31 - 450971566) ∧
          (entryAt m.tissues.he i).val = 0 ⦄ := by
  unfold deco_core.model.DecoModel.new deco_core.environment.Environment.impl.surface_pressure
  refine spec_ok_bind ?_
  step with air_spec as ⟨g, hg, ho, hh⟩
  step with equilibrated_spec e.surface_pressure g hg hh he.surface_min he.surface_max as ⟨t, ht⟩
  step with fresh_clocks as ⟨o, hc, hu⟩
  refine ⟨⟨⟨⟨fun i => ⟨(ht i).1, (ht i).2.1, (ht i).2.2.1⟩, hc.ge, hu.ge⟩, he.valid, hf.1, hf.2,
    fun r hr => by simp [referenceValue] at hr⟩, he, fun r hr => by simp [referenceValue] at hr⟩,
    hc, hu, fun i => ⟨?_, (ht i).2.2.2.2⟩⟩
  rw [← ho]; exact (ht i).2.2.2.1

/-- `DecoModel::arrived_from` returns such a model too, or an error. -/
theorem arrived_from_spec (e : deco_core.environment.Environment) (he : SiteValid e)
    (v : deco_core.tables.Variant) (f : deco_core.gradient.GradientFactors) (hf : FactorsValid f)
    (p : deco_core.units.Bar) (t : deco_core.units.Minutes) :
    deco_core.model.DecoModel.arrived_from e v f p t ⦃ r =>
      (∃ m, r = .Ok m ∧ ModelBuilt m ∧ m.environment = e ∧ m.variant = v ∧
        m.gradient_factors = f ∧ m.gradient_reference = none) ∨ ∃ err, r = .Err err ⦄ := by
  have hw : DecoSpec.vapourFx = 68939379062 := rfl
  unfold deco_core.model.DecoModel.arrived_from deco_core.tissue.Tissues.equilibrated
    deco_core.tissue.breathable
  step with air_spec as ⟨g, hg, ho, hh⟩
  simp only [pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · rw [ite_eq_right hp]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨_, rfl⟩)
  rw [ite_eq_left hp]
  simp only [result_branch_ok, bind_ok]
  step with water_vapour_spec as ⟨w, hwv⟩
  step with bar_sub_spec p w (by omega) (by omega) as ⟨d, hd⟩
  simp only [positive_eq, bind_ok]
  by_cases hpos : 0 < d.val
  swap
  · rw [ite_eq_right hpos]
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨_, rfl⟩)
  rw [ite_eq_left hpos]
  simp only [result_branch_ok, bind_ok]
  step with equilibrated_spec p g hg hh (by omega) hp.2 as ⟨ts, hts⟩
  have hgood : ∀ i, 0 ≤ (entryAt ts.n2 i).val ∧ 0 ≤ (entryAt ts.he i).val ∧ totalFx ts i ≤ 2 ^ 44 :=
    fun i => ⟨(hts i).1, (hts i).2.1, (hts i).2.2.1⟩
  have hcheck : deco_core.tissue.Tissues.validate ts ⦃ r => r = .Ok () ⦄ := by
    unfold deco_core.tissue.Tissues.validate deco_core.tissue.Tissues.from_tensions
    step with check_tensions_spec as ⟨r, hr⟩
    rcases hr with ⟨hr, -⟩ | ⟨-, hbad⟩
    · subst hr
      simp only [result_branch_ok, bind_ok, core.result.Result.map,
        deco_core.tissue.Tissues.validate.closure.Insts.CoreOpsFunctionFnOnceTupleTissuesTuple.call_once,
        WP.spec_ok]
    · exact absurd hgood hbad
  step with hcheck as ⟨r, hr⟩
  subst hr
  simp only [result_branch_ok, bind_ok]
  step with fresh_clocks as ⟨o, hc, hu⟩
  have h0 : ModelBuilt
      { tissues := ts, oxygen := o, environment := e, variant := v, gradient_factors := f,
        gradient_reference := none } :=
    ⟨⟨⟨hgood, hc.ge, hu.ge⟩, he.valid, hf.1, hf.2, fun r hr => by simp [referenceValue] at hr⟩, he,
      fun r hr => by simp [referenceValue] at hr⟩
  step with surface_interval_spec _ h0.valid t 0 as ⟨out, m, hm⟩
  have hb := hm.rested_built h0
  have hkeep : m.environment = e ∧ m.variant = v ∧ m.gradient_factors = f ∧
      m.gradient_reference = none := by
    rcases hm with ⟨-, -, -, ⟨-, h⟩ | ⟨-, n, hn, h⟩⟩ | ⟨-, h, -⟩
    · subst h; exact ⟨rfl, rfl, rfl, rfl⟩
    · subst h; exact ⟨hn.environment, hn.variant, hn.factors, rfl⟩
    · subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  cases out with
  | Err err =>
    simp only [result_branch_err, bind_ok, result_from_residual]
    exact (WP.spec_ok _).mpr (Or.inr ⟨_, rfl⟩)
  | Ok u =>
  simp only [result_branch_ok, bind_ok]
  step with validate_spec m as ⟨r, hr⟩
  rcases hr with ⟨hr, -⟩ | ⟨-, hbad⟩
  swap
  · exact absurd hb.valid.holds hbad
  subst hr
  simp only [result_branch_ok, bind_ok, hkeep.2.2.2, core.option.Option.is_none,
    core.option.Option.is_some, decide_true, massert, ite_true]
  exact (WP.spec_ok _).mpr (Or.inl ⟨m, rfl, hb, hkeep⟩)

/-! ### Changing one -/

/-- `DecoModel::set_environment` never refuses a model the API made. It keeps the tissues
and the clocks, and works the reference out afresh. -/
theorem set_environment_spec (m : deco_core.model.DecoModel) (hm : ModelBuilt m)
    (e : deco_core.environment.Environment) (he : SiteValid e) :
    deco_core.model.DecoModel.set_environment m e ⦃ outcome r =>
      outcome = .Ok () ∧ ModelBuilt r ∧
        ∃ g, r = { m with environment := e, gradient_reference := g } ⦄ := by
  unfold deco_core.model.DecoModel.set_environment
  step with refresh_spec { m with environment := e, gradient_reference := none }
    hm.valid.holds.bounded hm.valid.low hm.valid.high he.valid.surface_pos he.surface_max
    as ⟨n, g, hn, href⟩
  have hrange := refreshFx_between m.gradient_factors.low.val e.surface_pressure.val
    (totalFx m.tissues) (blendedAFx m.tissues m.variant) (blendedBFx m.tissues m.variant)
    (owesFx e.surface_pressure.val m.gradient_factors.high.val (totalFx m.tissues)
      (blendedAFx m.tissues m.variant) (blendedBFx m.tissues m.variant)) none he.surface_max
    (fun i => (hm.valid.holds.tensions i).2.2) (fun r hr => by simp at hr)
  have hg : ∀ r ∈ referenceValue g, e.surface_pressure.val ≤ r ∧ r ≤ 2 ^ 44 := by
    intro r hr
    rw [href] at hr
    exact hrange r hr
  have hs := he.valid.surface_pos
  have hb : ModelBuilt n := by
    subst hn
    exact ⟨⟨hm.valid.holds, he.valid, hm.valid.low, hm.valid.high,
      fun r hr => by have := hg r hr; omega⟩, he, fun r hr => (hg r hr).1⟩
  step with validate_spec n as ⟨r, hr⟩
  rcases hr with ⟨hr, -⟩ | ⟨-, hbad⟩
  swap
  · exact absurd hb.valid.holds hbad
  subst hr
  simp only [result_branch_ok, bind_ok]
  have hdeep : core.option.Option.is_none_or
      deco_core.model.DecoModel.set_environment.closure.Insts.CoreOpsFunctionFnOnceTupleBarBool
      n.gradient_reference e ⦃ b => b = true ⦄ := by
    unfold core.option.Option.is_none_or
    have hng : n.gradient_reference = g := by rw [hn]
    rw [hng]
    cases hgv : g with
    | none => exact (WP.spec_ok _).mpr rfl
    | some x =>
      have hx := (hg x.val (by rw [hgv]; simp [referenceValue])).1
      simp only [deco_core.model.DecoModel.set_environment.closure.Insts.CoreOpsFunctionFnOnceTupleBarBool.call_once,
        deco_core.environment.Environment.impl.surface_pressure, bind_ok]
      refine WP.spec_mono (bar_ge_spec _ _) fun b hb => ?_
      rw [hb]; exact decide_eq_true hx
  step with hdeep as ⟨b, hb'⟩
  subst hb'
  simp only [massert, ite_true, bind_ok]
  exact (WP.spec_ok _).mpr ⟨rfl, hb, g, hn⟩

theorem set_gradient_factors_built (m : deco_core.model.DecoModel) (hm : ModelBuilt m)
    (f : deco_core.gradient.GradientFactors) (hf : FactorsValid f) :
    deco_core.model.DecoModel.set_gradient_factors m f ⦃ r =>
      r = { m with gradient_factors := f } ∧ ModelBuilt r ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, ⟨⟨hm.valid.holds, hm.valid.environment, hf.1, hf.2, hm.valid.reference⟩,
    hm.site, hm.deep⟩⟩

theorem reset_gradient_reference_built (m : deco_core.model.DecoModel) (hm : ModelBuilt m) :
    deco_core.model.DecoModel.reset_gradient_reference m ⦃ r =>
      r = { m with gradient_reference := none } ∧ ModelBuilt r ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, ⟨hm.valid.rested, hm.site, fun r hr => by simp [referenceValue] at hr⟩⟩

theorem reset_otu_built (m : deco_core.model.DecoModel) (hm : ModelBuilt m) :
    deco_core.model.DecoModel.reset_otu m ⦃ r => r.oxygen.otu.val = 0 ∧ ModelBuilt r ⦄ := by
  have h0 : deco_core.units.Scalar.ZERO.val = 0 := by simp [deco_core.units.Scalar.ZERO]
  unfold deco_core.model.DecoModel.reset_otu deco_core.oxygen.OxygenExposure.reset_otu
  refine spec_ok_bind ((WP.spec_ok _).mpr ⟨h0, ⟨⟨⟨hm.valid.holds.tensions, hm.valid.holds.cns,
    h0.ge⟩, hm.valid.environment, hm.valid.low, hm.valid.high, hm.valid.reference⟩, hm.site,
    hm.deep⟩⟩)

/-! ### Storing one -/

/-- The model a snapshot stands for. -/
def modelOf (s : deco_core.model.ModelSnapshot) : deco_core.model.DecoModel :=
  { tissues := s.tissues, oxygen := s.oxygen, environment := s.environment, variant := s.variant,
    gradient_factors := s.gradient_factors, gradient_reference := s.gradient_reference }

/-- `DecoModel::restore`, for a snapshot of any version, tissues, clocks and reference:
it returns the model the snapshot stands for exactly when that is one the API could have
left, and an error otherwise. The site and the gradient factors are valid by their types. -/
theorem restore_spec (s : deco_core.model.ModelSnapshot) (he : SiteValid s.environment)
    (hf : FactorsValid s.gradient_factors) :
    deco_core.model.DecoModel.restore s ⦃ r =>
      (r = .Ok (modelOf s) ∧ s.version.val = 2 ∧ ModelBuilt (modelOf s)) ∨
      ((∃ e, r = .Err e) ∧ ¬ (s.version.val = 2 ∧ ModelBuilt (modelOf s))) ⦄ := by
  have hver : deco_core.model.SNAPSHOT_VERSION.val = 2 := by simp [deco_core.model.SNAPSHOT_VERSION]
  have hw := he.surface_min
  unfold DecoSpec.vapourFx at hw
  unfold deco_core.model.DecoModel.restore
  by_cases hv : s.version = deco_core.model.SNAPSHOT_VERSION
  swap
  · have hne : (s.version != deco_core.model.SNAPSHOT_VERSION) = true := by simpa using hv
    rw [ite_eq_left hne]
    refine (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun h => hv ?_⟩)
    exact UScalar.eq_of_val_eq (by rw [h.1, hver])
  have hne : ¬ (s.version != deco_core.model.SNAPSHOT_VERSION) = true := by simp [hv]
  rw [ite_eq_right hne]
  have hv2 : s.version.val = 2 := by rw [hv, hver]
  cases hg : s.gradient_reference with
  | none =>
    simp only [core.option.Option.is_none_or, bind_ok, massert, ite_true]
    step with validate_spec as ⟨r, hr⟩
    have hm : modelOf s =
        { tissues := s.tissues, oxygen := s.oxygen, environment := s.environment,
          variant := s.variant, gradient_factors := s.gradient_factors,
          gradient_reference := none } := by
      unfold modelOf; rw [hg]
    rcases hr with ⟨hr, hh⟩ | ⟨⟨e, hr⟩, hbad⟩
    · subst hr
      simp only [result_branch_ok, bind_ok]
      rw [hm]
      exact (WP.spec_ok _).mpr (Or.inl ⟨rfl, hv2, ⟨⟨hh, he.valid, hf.1, hf.2,
        fun r hr => by simp [referenceValue] at hr⟩, he, fun r hr => by simp [referenceValue] at hr⟩⟩)
    · subst hr
      simp only [result_branch_err, bind_ok, result_from_residual]
      exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun h => hbad h.2.valid.holds⟩)
  | some p =>
    have hmem : p.val ∈ referenceValue (modelOf s).gradient_reference := by
      unfold modelOf; rw [hg]; simp [referenceValue]
    simp only [pressure_eq, deco_core.environment.Environment.impl.surface_pressure, bar_lt_eq, bind_ok]
    by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
    swap
    · rw [ite_eq_right hp]
      simp only [result_branch_err, bind_ok, result_from_residual]
      refine (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun h => hp ?_⟩)
      have h1 := h.2.deep _ hmem
      have h2 := h.2.valid.reference _ hmem
      change s.environment.surface_pressure.val ≤ p.val at h1
      omega
    rw [ite_eq_left hp]
    simp only [result_branch_ok, bind_ok]
    by_cases hs : p.val < s.environment.surface_pressure.val
    · simp only [hs, decide_true, ite_true]
      refine (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun h => ?_⟩)
      have h1 := h.2.deep _ hmem
      change s.environment.surface_pressure.val ≤ p.val at h1
      omega
    simp only [hs, decide_false, Bool.false_eq_true, ite_false, core.option.Option.is_none_or,
      deco_core.model.DecoModel.restore.closure.Insts.CoreOpsFunctionFnOnceTupleBarBool.call_once,
      deco_core.environment.Environment.impl.surface_pressure, bind_ok]
    step with bar_ge_spec as ⟨b, hb⟩
    have hb' : b = true := by rw [hb]; exact decide_eq_true (by omega)
    subst hb'
    simp only [massert, ite_true, bind_ok]
    step with validate_spec as ⟨r, hr⟩
    have hm : modelOf s =
        { tissues := s.tissues, oxygen := s.oxygen, environment := s.environment,
          variant := s.variant, gradient_factors := s.gradient_factors,
          gradient_reference := some p } := by
      unfold modelOf; rw [hg]
    rcases hr with ⟨hr, hh⟩ | ⟨⟨e, hr⟩, hbad⟩
    · subst hr
      simp only [result_branch_ok, bind_ok]
      rw [hm]
      refine (WP.spec_ok _).mpr (Or.inl ⟨rfl, hv2, ⟨⟨hh, he.valid, hf.1, hf.2, ?_⟩, he, ?_⟩⟩)
      · intro r hr
        simp [referenceValue] at hr
        omega
      · intro r hr
        simp [referenceValue] at hr
        simp only; omega
    · subst hr
      simp only [result_branch_err, bind_ok, result_from_residual]
      exact (WP.spec_ok _).mpr (Or.inr ⟨⟨_, rfl⟩, fun h => hbad h.2.valid.holds⟩)

/-- A stored model always comes back, and as it was. -/
theorem restore_snapshot (m : deco_core.model.DecoModel) (hm : ModelBuilt m) :
    (do
      let s ← deco_core.model.DecoModel.snapshot m
      deco_core.model.DecoModel.restore s) ⦃ r => r = .Ok m ⦄ := by
  unfold deco_core.model.DecoModel.snapshot
  refine spec_ok_bind ?_
  refine WP.spec_mono (restore_spec _ hm.site hm.factors) ?_
  rintro r (⟨hr, -, -⟩ | ⟨-, hbad⟩)
  · exact hr
  · exact absurd ⟨by simp [deco_core.model.SNAPSHOT_VERSION], hm⟩ hbad

end DecoLink
