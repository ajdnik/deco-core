import DecoModel.Verification.Dives
import DecoModel.Verification.Mixes

/-!
# The gas for a whole dive

`dive_gas` follows the dive that `plan_dive` plans and adds up what is breathed. The dive is
cut into stretches, each on one gas at a steady rate between two depths, and `gas_used` says
what each takes. `dive_gas_spec` says that the volumes are the sums over those stretches, gas
by gas, and `dive_gas_plan` that the stretches are those of the very dive `plan_dive` gives.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### What a stretch takes -/

/-- A stretch of a dive with what is breathed on it. -/
abbrev Cost := deco_core.dive.Stretch × deco_core.units.Liters

/-- The volume is what `gas_used` gives for the time of the stretch, at the pressure
halfway. -/
def Costs (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (x : Cost) : Prop :=
  ∃ p : deco_core.units.Bar,
    p.val = min (DecoSpec.ambientFx e.surface_pressure.val e.meters_per_bar.val.toNat
      ((min (x.1.from.val + x.1.to.val) (2 ^ 63 - 1)) / 2)) (2 ^ 63 - 1) ∧
    deco_core.gas.gas_used rate p x.1.duration = ok x.2

/-- What the stretches on the `i`th gas take. A gas counts where it comes first in the
list. -/
def usedOf (gases : List deco_core.gas.Gas) (i : ℕ) : List Cost → ℤ
  | [] => 0
  | x :: rest => (if gases.idxOf x.1.gas = i then x.2.val else 0) + usedOf gases i rest

/-- `used'` is `used` with the stretches added, held at `i64::MAX`. -/
structure Charged (gases : List deco_core.gas.Gas) (used used' : Slice deco_core.units.Liters)
    (costs : List Cost) : Prop where
  length : used'.val.length = used.val.length
  listed : ∀ x ∈ costs, x.1.gas ∈ gases ∧ 0 ≤ x.2.val
  sums : ∀ i u, used.val[i]? = some u → ∃ u', used'.val[i]? = some u' ∧
    u'.val = min (u.val + usedOf gases i costs) (2 ^ 63 - 1)

theorem usedOf_append (gases : List deco_core.gas.Gas) (i : ℕ) (a b : List Cost) :
    usedOf gases i (a ++ b) = usedOf gases i a + usedOf gases i b := by
  induction a with
  | nil => simp [usedOf]
  | cons x rest ih => simp only [List.cons_append, usedOf, ih]; omega

theorem usedOf_nonneg {gases : List deco_core.gas.Gas} {costs : List Cost}
    (h : ∀ x ∈ costs, x.1.gas ∈ gases ∧ 0 ≤ x.2.val) (i : ℕ) : 0 ≤ usedOf gases i costs := by
  induction costs with
  | nil => simp [usedOf]
  | cons x rest ih =>
    have h1 := (h x (by simp)).2
    have h2 := ih fun y hy => h y (by simp [hy])
    unfold usedOf
    split_ifs <;> omega

theorem usedOf_past {gases : List deco_core.gas.Gas} {costs : List Cost}
    (h : ∀ x ∈ costs, x.1.gas ∈ gases ∧ 0 ≤ x.2.val) {i : ℕ} (hi : gases.length ≤ i) :
    usedOf gases i costs = 0 := by
  induction costs with
  | nil => rfl
  | cons x rest ih =>
    have h1 := List.idxOf_lt_length_of_mem (h x (by simp)).1
    have h2 := ih fun y hy => h y (by simp [hy])
    unfold usedOf
    rw [ite_eq_right (by omega), h2, add_zero]

theorem Charged.none (gases : List deco_core.gas.Gas) (used : Slice deco_core.units.Liters) :
    Charged gases used used [] where
  length := rfl
  listed := by simp
  sums := fun i u hu => ⟨u, hu, by
    have : u.val < 2 ^ 63 := by scalar_tac
    simp only [usedOf]
    omega⟩

theorem Charged.trans {gases : List deco_core.gas.Gas} {a b c : Slice deco_core.units.Liters}
    {x y : List Cost} (h1 : Charged gases a b x) (h2 : Charged gases b c y) :
    Charged gases a c (x ++ y) where
  length := h2.length.trans h1.length
  listed := fun z hz => by
    rcases List.mem_append.mp hz with h | h
    · exact h1.listed z h
    · exact h2.listed z h
  sums := fun i u hu => by
    obtain ⟨v, hv, hv'⟩ := h1.sums i u hu
    obtain ⟨w, hw, hw'⟩ := h2.sums i v hv
    have := usedOf_nonneg h2.listed i
    refine ⟨w, hw, ?_⟩
    rw [hw', hv', usedOf_append]
    omega

/-! ### One stretch -/

theorem mul_shift_forty_returns (a b : Std.U64) :
    deco_core.fixed.mul_shift a b 40#u32 ⦃ _ => True ⦄ := by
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
  step with mul_wide_spec as ⟨high, low, hw⟩
  step as ⟨i, hi⟩
  split
  · exact (WP.spec_ok _).mpr trivial
  step with u32_wrapping_sub_spec 40#u32 1#u32 (by decide) as ⟨i1, hi1⟩
  have hi1' : i1.val = 39 := by rw [hi1]
  step as ⟨i2, hi2⟩
  step as ⟨half, hhalf⟩
  step with u32_wrapping_sub_spec core.num.U64.BITS 40#u32 (by rw [h64]; decide) as ⟨i3, hi3⟩
  have hi3' : i3.val = 24 := by rw [hi3, UScalarTy.U64_numBits_eq]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨joined, hj⟩
  unfold core.num.U64.saturating_add rust_primitives.arithmetic.saturating_add_u64
  exact (WP.spec_ok _).mpr trivial

/-- `gas_used` returns for any input, and never less than nothing. -/
theorem gas_used_returns (rate : deco_core.units.Liters) (p : deco_core.units.Bar)
    (t : deco_core.units.Minutes) : deco_core.gas.gas_used rate p t ⦃ r => 0 ≤ r.val ⦄ := by
  have size : ∀ x : Std.I64,
      deco_core.gas.gas_used.closure.Insts.CoreOpsFunctionFnTupleI64U64.call () x ⦃ _ =>
        True ⦄ := by
    intro x
    unfold deco_core.gas.gas_used.closure.Insts.CoreOpsFunctionFnTupleI64U64.call
    step as ⟨m, hm⟩
    step as ⟨r, hr⟩
  unfold deco_core.gas.gas_used
  step with size rate as ⟨v⟩
  step with size p as ⟨a⟩
  rw [show deco_core.units.BITS = 40#u32 by simp [deco_core.units.BITS]]
  step with mul_shift_forty_returns v a as ⟨m⟩
  step with elapsed_spec t as ⟨e, he⟩
  have hmul : core.num.U64.checked_mul m e ⦃ _ => True ⦄ := by
    unfold core.num.U64.checked_mul core.num.U64.overflowing_mul
      rust_primitives.arithmetic.overflowing_mul_u64
    simp only [bind_ok]
    generalize uoverflowing_mul m e = x
    obtain ⟨y, over⟩ := x
    cases over <;> simp
  step with hmul as ⟨o⟩
  have hused : core.option.Option.map_or
      deco_core.gas.gas_used.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64 o
      core.num.U64.MAX () ⦃ _ => True ⦄ := by
    cases o with
    | none => simp only [core.option.Option.map_or, WP.spec_ok]
    | some x =>
      simp only [core.option.Option.map_or,
        deco_core.gas.gas_used.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once,
        core.num.U64.saturating_add, rust_primitives.arithmetic.saturating_add_u64, bind_ok]
      step as ⟨u, hu⟩
  step with hused as ⟨u⟩
  step as ⟨r, hr⟩
  rcases hr with ⟨-, z, hz, hz'⟩ | ⟨-, hz⟩
  · subst hz; simp only [core.result.Result.unwrap_or, bind_ok, WP.spec_ok]; omega
  · subst hz
    simp only [core.result.Result.unwrap_or, bind_ok, WP.spec_ok]
    simp [core.num.I64.MAX, I64.rMax]

/-- What `Costs` comes to for the rates and times of a dive: `gasUsedFx`. -/
theorem Costs.volume {e : deco_core.environment.Environment} {rate : deco_core.units.Liters}
    {x : Cost} (h : Costs e rate x) (hrate : rate.val ≤ 2 ^ 32)
    (htime : x.1.duration.val ≤ 2 ^ 27)
    (hp : DecoSpec.ambientFx e.surface_pressure.val e.meters_per_bar.val.toNat
      ((min (x.1.from.val + x.1.to.val) (2 ^ 63 - 1)) / 2) ≤ 2 ^ 44) :
    (x.2.val : ℤ) = gasUsedFx rate.val (DecoSpec.ambientFx e.surface_pressure.val
      e.meters_per_bar.val.toNat ((min (x.1.from.val + x.1.to.val) (2 ^ 63 - 1)) / 2))
      x.1.duration.val.toNat := by
  obtain ⟨p, hpv, hx⟩ := h
  rw [min_eq_left (by omega)] at hpv
  rw [← hpv] at hp ⊢
  have h1 : rate.val.toNat * p.val.toNat ≤ 2 ^ 32 * 2 ^ 44 :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : perMinuteFx rate.val p.val ≤ 2 ^ 36 := by unfold perMinuteFx; omega
  have h3 : perMinuteFx rate.val p.val * x.1.duration.val.toNat ≤ 2 ^ 36 * 2 ^ 27 :=
    Nat.mul_le_mul h2 (by omega)
  obtain ⟨r, hr, hv⟩ := WP.spec_imp_exists (gas_used_spec rate p x.1.duration (by omega) (by omega))
  rw [hx] at hr
  cases RustM.ok_injective hr
  exact hv

theorem liters_ge_eq (x y : deco_core.units.Liters) :
    core.cmp.PartialOrd.ge.default deco_core.units.Liters.Insts.CoreCmpPartialOrdLiters x y =
      ok (decide (y.val ≤ x.val)) := by
  simp only [core.cmp.PartialOrd.ge.default,
    deco_core.units.Liters.Insts.CoreCmpPartialOrdLiters.partial_cmp,
    deco_core.units.Liters.Insts.CoreCmpOrd.cmp, i64_cmp_eq, bind_ok]
  split_ifs <;> simp <;> omega

theorem usize_saturating_succ_spec (n : Std.Usize) (h : n.val + 1 ≤ Usize.max) :
    core.num.Usize.saturating_add n 1#usize ⦃ k => k.val = n.val + 1 ⦄ := by
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  have hsum : n.val + 1 ≤ UScalar.max .Usize := by
    have : UScalar.max .Usize = Usize.max := by scalar_tac
    omega
  unfold core.num.Usize.saturating_add rust_primitives.arithmetic.saturating_add_usize
    UScalar.saturating_add
  refine (WP.spec_ok _).mpr ?_
  rw [h1, min_eq_right hsum]
  change (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [UScalar.max]
  omega

/-- `get_mut` on an entry, and past the end. -/
theorem entry_eq (used : Slice deco_core.units.Liters) (n : Std.Usize) :
    (∃ (h : n.val < used.val.length) (back : _), core.slice.Slice.get_mut
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT deco_core.units.Liters) used n =
          ok (some used.val[n.val], back) ∧ ∀ x, back (some x) = Slice.set used n x) ∨
      (used.val.length ≤ n.val ∧ ∃ back, core.slice.Slice.get_mut
        (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT deco_core.units.Liters) used n =
          ok (none, back)) := by
  have hn : (Slice.len used).val = used.val.length := by simp
  simp only [core.slice.Slice.get_mut, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_index_mut, bind_ok]
  by_cases h : n.val < used.val.length
  · have hlt : n < Slice.len used := by rw [UScalar.lt_equiv, hn]; exact h
    have hback : Slice.index_mut_usize used n = ok (used.val[n.val], Slice.set used n) := by
      unfold Slice.index_mut_usize Slice.index_usize
      simp [h]
      rfl
    simp only [hlt, ite_true, hback, uncurry_apply_pair, bind_ok]
    exact .inl ⟨h, _, rfl, fun _ => rfl⟩
  · have hge : ¬ n < Slice.len used := by rw [UScalar.lt_equiv, hn]; exact h
    simp only [hge, ite_false]
    exact .inr ⟨not_lt.mp h, _, rfl⟩

/-- `listed_at`. -/
theorem listed_at_spec (gases : Slice deco_core.gas.Gas) (g : deco_core.gas.Gas) :
    deco_core.dive.listed_at gases g ⦃ r =>
      (g ∈ gases.val ∧ ∃ n : Std.Usize, r = .Ok n ∧ n.val = gases.val.idxOf g) ∨
        ∃ e, r = .Err e ⦄ := by
  have hlen : gases.val.length ≤ Usize.max := gases.property
  unfold deco_core.dive.listed_at
  step with slice_iter_spec gases as ⟨it, hit⟩
  unfold deco_core.dive.listed_at_loop
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => z.2.val + (ahead z.1).length = gases.val.length ∧
      (g ∈ ahead z.1 → g ∈ gases.val) ∧
      (g ∈ ahead z.1 → z.2.val + (ahead z.1).idxOf g = gases.val.idxOf g))
  · rintro ⟨it, n⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    unfold deco_core.dive.listed_at_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨-, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
    · subst ho
      rw [hcons] at h1 h2 h3
      simp only [List.length_cons] at h1
      simp only [gas_eq, bind_ok]
      by_cases hx : x = g
      · subst hx
        simp only [decide_true, ite_true, WP.spec_ok]
        exact .inl ⟨h2 (by simp), n, rfl, by simpa using h3 (by simp)⟩
      · simp only [hx, decide_false, Bool.false_eq_true, ite_false]
        have hadd : core.num.Usize.saturating_add n 1#usize ⦃ k => k.val = n.val + 1 ⦄ :=
          usize_saturating_succ_spec n (by omega)
        step with hadd as ⟨k, hk⟩
        refine ⟨by omega, fun h => h2 (by simp [h]), fun h => ?_, by rw [hcons]; simp⟩
        rw [← h3 (by simp [h]), List.idxOf_cons_ne _ hx]
        omega
  · simp only [hit]
    simp

/-- `Stretch::charge`: it adds what the stretch takes to the entry of its gas. -/
theorem charge_spec (s : deco_core.dive.Stretch) (gases : Slice deco_core.gas.Gas)
    (rate : deco_core.units.Liters) (e : deco_core.environment.Environment)
    (he : EnvironmentValid e) (h1 : 0 ≤ s.from.val) (h2 : 0 ≤ s.to.val)
    (used : Slice deco_core.units.Liters) :
    deco_core.dive.Stretch.charge s gases rate e used ⦃ o used' =>
      (o = .Ok () ∧ ∃ v, Costs e rate (s, v) ∧ Charged gases.val used used' [(s, v)]) ∨
        ∃ x, o = .Err x ⦄ := by
  unfold deco_core.dive.Stretch.charge
  step with meters_add_spec s.from s.to h2 as ⟨sum, hsum⟩
  have hhalf : (sum / 2#i64 : RustM Std.I64) ⦃ r => r.val = sum.val / 2 ⦄ := by
    step as ⟨r, hr⟩
    rw [hr, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  step with hhalf as ⟨half, hhalf⟩
  step with ambient_at_spec e half he (by omega) as ⟨p, hp, _hp0⟩
  obtain ⟨v, hv, hv0⟩ := WP.spec_imp_exists (gas_used_returns rate p s.duration)
  simp only [hv, bind_ok]
  step with listed_at_spec gases s.gas as ⟨r, hr⟩
  rcases hr with ⟨hmem, n, hr, hn⟩ | ⟨x, hr⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  rcases entry_eq used n with ⟨hlt, back, hget, hback⟩ | ⟨hge, back, hget⟩
  swap
  · simp only [hget, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hget, bind_ok, uncurry_apply_pair,
    deco_core.units.Liters.Insts.CoreOpsArithAddLitersLiters.add]
  step with i64_saturating_add_top_spec used.val[n.val] v hv0 as ⟨w, hw⟩
  have hmax : (used.val[n.val] : Std.I64).val < 2 ^ 63 := by scalar_tac
  have hge : core.cmp.PartialOrd.ge.default
      deco_core.units.Liters.Insts.CoreCmpPartialOrdLiters w used.val[n.val] = ok true := by
    rw [liters_ge_eq, decide_eq_true (by omega)]
  simp only [hge, massert, ite_true, bind_ok, WP.spec_ok, hback]
  refine .inl ⟨rfl, v, ⟨p, by rw [hp, hhalf, hsum], hv⟩, by simp, ?_, ?_⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨hmem, hv0⟩
  · intro i u hu
    simp only [usedOf, add_zero, Slice.set_val_eq, List.getElem?_set]
    by_cases hi : n.val = i
    · subst hi
      rw [List.getElem?_eq_getElem hlt] at hu
      cases hu
      refine ⟨w, by simp [hlt], ?_⟩
      rw [ite_eq_left hn.symm]
      exact hw
    · refine ⟨u, by simp [hi, hu], ?_⟩
      have : u.val < 2 ^ 63 := by scalar_tac
      rw [ite_eq_right (by omega)]
      omega

/-! ### The levels -/

/-- What going from the level `a` to the level `b` and staying there takes. The time at the
level includes the travel, and the switch is made at the shallower end. -/
def LevelCost (c : deco_core.dive.DiveConfig) (e : deco_core.environment.Environment)
    (rate : deco_core.units.Liters) (a b : deco_core.dive.Level) (costs : List Cost) : Prop :=
  ∃ way stay : Cost, costs = [way, stay] ∧ Costs e rate way ∧ Costs e rate stay ∧
    way.1.gas = (if a.depth.val < b.depth.val then b.gas else a.gas) ∧
    way.1.from = a.depth ∧ way.1.to = b.depth ∧
    way.1.duration.val = travelTime c (openStay a) (openStay b) ∧
    stay.1.gas = b.gas ∧ stay.1.from = b.depth ∧ stay.1.to = b.depth ∧
    stay.1.duration.val = b.duration.val - travelTime c (openStay a) (openStay b)

/-- What the levels take, one after the other. -/
inductive LevelCosts (c : deco_core.dive.DiveConfig) (e : deco_core.environment.Environment)
    (rate : deco_core.units.Liters) :
    deco_core.dive.Level → List deco_core.dive.Level → List Cost → Prop
  | none (a) : LevelCosts c e rate a [] []
  | level {a b rest x y} : LevelCost c e rate a b x → LevelCosts c e rate b rest y →
      LevelCosts c e rate a (b :: rest) (x ++ y)

/-- `charge_level`: `go_to`, and what it takes. -/
theorem charge_level_spec (c : deco_core.dive.DiveConfig) (hc : DiveAccepted c)
    (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (hw : m.environment.meters_per_bar.val ≤ 100000000) (a b : deco_core.dive.Level)
    (ha0 : 0 ≤ a.depth.val) (ha1 : a.depth.val ≤ 2 ^ 31) (hag : GasValid a.gas)
    (hbg : GasValid b.gas) (gases : Slice deco_core.gas.Gas) (rate : deco_core.units.Liters)
    (used : Slice deco_core.units.Liters) :
    deco_core.dive.DecoModel.charge_level m a b gases c rate used ⦃ o r used' =>
      (o = .Ok () ∧ deco_core.dive.DecoModel.go_to m (openStay a) (openStay b) c =
          ok (.Ok (openStay b), r) ∧ Moved c m (openStay a) (openStay b) r ∧ ModelValid r ∧
        r.environment = m.environment ∧ ∃ costs, LevelCost c m.environment rate a b costs ∧
          Charged gases.val used used' costs) ∨ ∃ e, o = .Err e ⦄ := by
  have he := hm.environment
  obtain ⟨⟨r, m1⟩, hgo, h⟩ := WP.spec_imp_exists
    (go_to_spec c hc m hm hw (openStay a) (openStay b) ha0 ha1 hag hbg)
  unfold deco_core.dive.DecoModel.charge_level
  have ha : deco_core.dive.Stay.open a = ok (openStay a) := rfl
  have hb : deco_core.dive.Stay.open b = ok (openStay b) := rfl
  simp only [ha, hb, hgo, bind_ok, uncurry_apply_pair, deco_core.dive.Stretch.new,
    deco_core.model.DecoModel.impl.environment]
  rcases h with ⟨hr, hmove, hm1, he1⟩ | ⟨x, hr⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  subst hr
  obtain ⟨hb0, hb1, hacc, -, -, hfit, -⟩ := id hmove
  have hb2 : b.depth.val ≤ 2 ^ 31 :=
    accepted_depth _ _ _ he.surface_pos hb0 he.water_pos hw hacc.2
  obtain ⟨t, htime, hval, ht0, ht1⟩ := WP.spec_imp_exists
    (time_to_spec c hc.1 hc.2.1 (openStay a) (openStay b) ha0 ha1 hb0 hb2)
  have hgas : (if decide (a.depth.val < b.depth.val) = true then ok b.gas else ok a.gas :
      RustM deco_core.gas.Gas) = ok (if a.depth.val < b.depth.val then b.gas else a.gas) := by
    by_cases h : a.depth.val < b.depth.val <;> simp [h]
  simp only [result_branch_ok, bind_ok, htime, meters_gt_eq, hgas]
  have hfit' : t.val ≤ b.duration.val := by rw [hval]; exact hfit
  step with minutes_le_spec t b.duration as ⟨fits, hfits⟩
  rw [decide_eq_true hfit'] at hfits
  simp only [hfits, massert, ite_true, bind_ok]
  step with charge_spec (.mk (if a.depth.val < b.depth.val then b.gas else a.gas)
    a.depth b.depth t) gases rate m.environment he ha0 hb0 used
    as ⟨o1, used1, h1⟩
  rcases h1 with ⟨ho1, v, hv, hcharged⟩ | ⟨x, ho1⟩
  swap
  · simp only [ho1, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [ho1, result_branch_ok, bind_ok]
  have hbmax : b.duration.val < 2 ^ 63 := by scalar_tac
  step with minutes_sub_spec b.duration t (by omega) (by omega) as ⟨rest, hrest⟩
  step with charge_spec (.mk b.gas b.depth b.depth rest)
    gases rate m.environment he hb0 hb0 used1 as ⟨o2, used2, h2⟩
  rcases h2 with ⟨ho2, w, hw', hcharged'⟩ | ⟨x, ho2⟩
  swap
  · exact .inr ⟨x, ho2⟩
  exact .inl ⟨ho2, hmove, hm1, he1, _, ⟨(_, v), (_, w), rfl, hv, hw', rfl, rfl, rfl, hval,
    rfl, rfl, rfl, by rw [hrest, hval]⟩, hcharged.trans hcharged'⟩

/-- `charge_levels`: every level in order, and what they take. -/
theorem charge_levels_spec (c : deco_core.dive.DiveConfig) (hc : DiveAccepted c)
    (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (hw : m.environment.meters_per_bar.val ≤ 100000000) (first : deco_core.gas.Gas)
    (hfirst : GasValid first) (levels : Slice deco_core.dive.Level)
    (hl : ∀ l ∈ levels.val, GasValid l.gas) (gases : Slice deco_core.gas.Gas)
    (rate : deco_core.units.Liters) (used : Slice deco_core.units.Liters) :
    deco_core.dive.DecoModel.charge_levels m first levels gases c rate used ⦃ o r used' =>
      (∃ last costs, o = .Ok last.depth ∧ ModelValid r ∧ r.environment = m.environment ∧
        0 ≤ last.depth.val ∧
        Dived c m (openStay ⟨deco_core.units.Meters.ZERO, deco_core.units.Minutes.ZERO, first⟩)
          (levels.val.map openStay) r last ∧
        LevelCosts c m.environment rate
          ⟨deco_core.units.Meters.ZERO, deco_core.units.Minutes.ZERO, first⟩ levels.val costs ∧
        Charged gases.val used used' costs) ∨ ∃ e, o = .Err e ⦄ := by
  unfold deco_core.dive.DecoModel.charge_levels
  simp only [deco_core.dive.Level.new, bind_ok]
  step with slice_iter_spec levels as ⟨it, hit⟩
  unfold deco_core.dive.DecoModel.charge_levels_loop
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => ModelValid z.2.1 ∧ z.2.1.environment = m.environment ∧ 0 ≤ z.2.2.2.depth.val ∧
      z.2.2.2.depth.val ≤ 2 ^ 31 ∧ GasValid z.2.2.2.gas ∧ (∀ l ∈ ahead z.1, GasValid l.gas) ∧
      ∀ r last costs used', Dived c z.2.1 (openStay z.2.2.2) ((ahead z.1).map openStay) r last →
        LevelCosts c m.environment rate z.2.2.2 (ahead z.1) costs →
        Charged gases.val z.2.2.1 used' costs →
        Dived c m (openStay ⟨deco_core.units.Meters.ZERO, deco_core.units.Minutes.ZERO, first⟩)
          (levels.val.map openStay) r last ∧ ∃ all, LevelCosts c m.environment rate
            ⟨deco_core.units.Meters.ZERO, deco_core.units.Minutes.ZERO, first⟩ levels.val all ∧
          Charged gases.val used used' all)
  · rintro ⟨it, diver, spent, at_⟩ ⟨hv, henv, h0, h1, hgas, hcoming, hall⟩
    simp only at hv henv h0 h1 hgas hcoming hall ⊢
    unfold deco_core.dive.DecoModel.charge_levels_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil] at hall
      simp only [meters_ge_eq, meters_zero, h0, decide_true, massert, ite_true, bind_ok,
        WP.spec_ok]
      obtain ⟨hd, all, hcosts, hcharged⟩ :=
        hall diver (openStay at_) [] spent (.arrived _ _) (.none _) (.none _ _)
      exact .inl ⟨openStay at_, all, rfl, hv, henv, h0, hd, hcosts, hcharged⟩
    · subst ho
      rw [hcons] at hall hcoming
      simp only
      step with charge_level_spec c hc diver hv (henv ▸ hw) at_ x h0 h1 hgas
        (hcoming x (by simp)) gases rate spent as ⟨o, diver1, spent1, h⟩
      rcases h with ⟨ho, hgo, hmove, hv1, he1, costs, hcost, hcharged⟩ | ⟨e, ho⟩
      swap
      · simp only [ho, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
        exact .inr ⟨_, rfl⟩
      simp only [ho, result_branch_ok, bind_ok, WP.spec_ok]
      rw [henv] at hcost
      have hx : x.depth.val ≤ 2 ^ 31 :=
        accepted_depth _ _ _ hv.environment.surface_pos hmove.1 hv.environment.water_pos
          (henv ▸ hw) hmove.2.2.1.2
      refine ⟨hv1, he1.trans henv, hmove.1, hx, hcoming x (by simp),
        fun l hl => hcoming l (by simp [hl]), fun r last costs' used' hd hcs hch => ?_,
        by rw [hcons]; simp⟩
      exact hall r last _ used' (.level hgo hmove hd) (.level hcost hcs) (hcharged.trans hch)
  · simp only [hit]
    exact ⟨hm, trivial, by simp [meters_zero], by simp [meters_zero], hfirst, hl,
      fun r last costs used' hd hcs hch => ⟨hd, costs, hcs, hch⟩⟩

/-! ### The ascent -/

/-- What the leg of one step takes, from the planner `p` to the planner `q`. Only travel
has a leg. It is the leg that the step takes: it ends where the step leaves the diver, and
its time is what the step adds. -/
def LegCost (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (gases : List deco_core.gas.Gas) (p q : deco_core.plan.AscentPlanner)
    (costs : List Cost) : Prop :=
  match p.phase with
  | .Travel => ∃ (leg : deco_core.plan.Leg) (x : Cost), costs = [x] ∧ Costs e rate x ∧
      x.1 = { gas := leg.gas, «from» := p.depth, «to» := leg.to, duration := leg.duration } ∧
      LegPlanned p gases leg ∧ q.depth = leg.to ∧
      q.travel_time.val = min (p.travel_time.val + leg.duration.val) (2 ^ 63 - 1)
  | _ => costs = []

/-- What a stop takes: the stop gas, and the break gas for the breaks. -/
def StopCost (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (stop : deco_core.plan.Stop) (costs : List Cost) : Prop :=
  ∃ x : Cost, Costs e rate x ∧ x.1.gas = stop.gas ∧ x.1.from = stop.depth ∧
    x.1.to = stop.depth ∧ x.1.duration.val = stop.duration.val - stop.break_minutes.val ∧
    match stop.break_gas with
    | none => costs = [x]
    | some g => ∃ y : Cost, Costs e rate y ∧ costs = [x, y] ∧
        y.1 = { gas := g, «from» := stop.depth, «to» := stop.depth,
                duration := stop.break_minutes }

/-- What the ascent takes, calling `step` until it surfaces. -/
inductive AscentCosts (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (gases : Slice deco_core.gas.Gas) : deco_core.plan.AscentPlanner → List Cost → Prop
  | surfaced {p q t x} : deco_core.plan.AscentPlanner.step p gases = ok (.Ok (.Surfaced t), q) →
      LegCost e rate gases.val p q x → AscentCosts e rate gases p x
  | working {p q x rest} : deco_core.plan.AscentPlanner.step p gases = ok (.Ok .Working, q) →
      LegCost e rate gases.val p q x → AscentCosts e rate gases q rest →
      AscentCosts e rate gases p (x ++ rest)
  | stop {p q s x y rest} : deco_core.plan.AscentPlanner.step p gases = ok (.Ok (.Stop s), q) →
      LegCost e rate gases.val p q x → StopCost e rate s y → AscentCosts e rate gases q rest →
      AscentCosts e rate gases p (x ++ (y ++ rest))

theorem Settled.keeps {p q : deco_core.plan.AscentPlanner} {breath : deco_core.model.Breath}
    {n : ℕ} {s : deco_core.plan.AscentStep} (h : Settled p breath n (.Ok s) q) :
    q.depth = p.depth ∧ q.travel_time = p.travel_time ∧ q.ccr = p.ccr ∧
      ∃ stop, s = .Stop stop ∧ stop.depth = p.depth ∧ 0 ≤ stop.duration.val ∧
        0 ≤ stop.break_minutes.val := by
  rcases h with ⟨stop, after, time, ho, rfl, -, -, -, hd, ht, -, hb, -⟩ | ⟨⟨e, h⟩, -⟩
  · cases ho
    exact ⟨rfl, rfl, rfl, stop, rfl, hd, by omega, by omega⟩
  · cases h

/-- What a step leaves alone, and what it says of a stop. -/
def StepKept (p q : deco_core.plan.AscentPlanner) (s : deco_core.plan.AscentStep) : Prop :=
  q.ccr = p.ccr ∧ ∀ stop, s = .Stop stop →
    stop.depth = q.depth ∧ 0 ≤ stop.duration.val ∧ 0 ≤ stop.break_minutes.val

theorem TravelledOn.keeps {p q : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {leg : deco_core.plan.Leg} {s : deco_core.plan.AscentStep}
    (h : TravelledOn p gases leg (.Ok s) q) :
    StepKept p q s ∧ LegPlanned p gases leg ∧ q.depth = leg.to ∧
      q.travel_time.val = min (p.travel_time.val + leg.duration.val) (2 ^ 63 - 1) := by
  obtain ⟨after, time, hleg, -, htime, h⟩ := h
  rcases h with ⟨-, -, totals, ho, rfl, -⟩ |
    ⟨-, g, breath, u, floor, -, -, -, -, ⟨-, ho, search, -, rfl⟩ | ⟨-, -, -, ho, rfl⟩ |
      ⟨-, -, -, h⟩⟩
  · cases ho
    exact ⟨⟨rfl, fun _ h => by cases h⟩, hleg, rfl, htime⟩
  · cases ho
    exact ⟨⟨rfl, fun _ h => by cases h⟩, hleg, rfl, htime⟩
  · cases ho
    exact ⟨⟨rfl, fun _ h => by cases h⟩, hleg, rfl, htime⟩
  · obtain ⟨h1, h2, h3, stop, hs, h4, h5, h6⟩ := h.keeps
    refine ⟨⟨h3, fun stop' h => ?_⟩, hleg, h1, by rw [h2]; exact htime⟩
    rw [hs] at h
    cases h
    exact ⟨h4.trans h1.symm, h5, h6⟩

/-- A step that is not travel. -/
theorem StepTaken.keeps {p q : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {s : deco_core.plan.AscentStep} (h : StepTaken p gases (.Ok s) q)
    (hphase : p.phase ≠ .Travel) : StepKept p q s := by
  unfold StepTaken at h
  cases hp : p.phase with
  | Travel => exact absurd hp hphase
  | Hold breath nextUp floor search =>
    rw [hp] at h
    simp only at h
    rcases h with ⟨after, -, -, h⟩ | ⟨⟨e, h⟩, -⟩
    · split at h
      · cases h.1
      · obtain ⟨search', -, -, ho, rfl⟩ := h
        cases ho
        exact ⟨rfl, fun _ h => by cases h⟩
      · obtain ⟨h1, h2, h3, stop, hs, h4, h5, h6⟩ := h.keeps
        refine ⟨h3, fun stop' h => ?_⟩
        rw [hs] at h
        cases h
        exact ⟨h4.trans h1.symm, h5, h6⟩
    · cases h
  | Surfaced totals =>
    rw [hp] at h
    obtain ⟨ho, rfl⟩ := h
    cases ho
    exact ⟨rfl, fun _ h => by cases h⟩

/-- `next_leg` gives the leg that `step` goes on to take. -/
theorem next_leg_step_spec (p : deco_core.plan.AscentPlanner) (hp : PlannerValid p)
    (hccr : p.ccr = none) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) :
    (∃ e, deco_core.plan.AscentPlanner.next_leg p gases = ok (.Err e)) ∨
      ∃ o q, deco_core.plan.AscentPlanner.step p gases = ok (o, q) ∧ PlannerValid q ∧
        ((p.phase ≠ .Travel ∧ deco_core.plan.AscentPlanner.next_leg p gases = ok (.Ok none) ∧
            ∀ s, o = .Ok s → StepKept p q s) ∨
          (p.phase = .Travel ∧ ∃ leg,
            deco_core.plan.AscentPlanner.next_leg p gases = ok (.Ok (some leg)) ∧
            LegPlanned p gases.val leg ∧
            ∀ s, o = .Ok s → StepKept p q s ∧ LegPlanned p gases.val leg ∧ q.depth = leg.to ∧
              q.travel_time.val = min (p.travel_time.val + leg.duration.val) (2 ^ 63 - 1))) := by
  obtain ⟨⟨o, q⟩, hstep, htaken, hq, -⟩ := WP.spec_imp_exists (step_spec p hp gases hg)
  by_cases hphase : p.phase = .Travel
  swap
  · refine .inr ⟨o, q, hstep, hq, .inl ⟨hphase, ?_, fun s hs => ?_⟩⟩
    · unfold deco_core.plan.AscentPlanner.next_leg
      cases h : p.phase with
      | Travel => exact absurd h hphase
      | Hold _ _ _ _ => rfl
      | Surfaced _ => rfl
    · subst hs
      exact StepTaken.keeps htaken hphase
  obtain ⟨r, hr, hleg⟩ := WP.spec_imp_exists
    (plan_leg_spec p hp.probe hp.config hp.below_surface hp.depth gases hg)
  rcases hleg with ⟨leg, rfl, hleg, -⟩ | ⟨e, rfl⟩
  swap
  · refine .inl ⟨e, ?_⟩
    unfold deco_core.plan.AscentPlanner.next_leg
    simp only [hphase, deco_core.model.DecoModel.impl.environment, bind_ok, hr,
      result_branch_err, result_from_residual]
  refine .inr ⟨o, q, hstep, hq, .inr ⟨hphase, leg, ?_, hleg, fun s hs => ?_⟩⟩
  · unfold deco_core.plan.AscentPlanner.next_leg
    simp only [hphase, deco_core.model.DecoModel.impl.environment, bind_ok, hr,
      result_branch_ok]
  · subst hs
    obtain ⟨⟨o', q'⟩, htravel, h⟩ := WP.spec_imp_exists (travel_leg_spec p hp gases hg)
    have hsame : deco_core.plan.AscentPlanner.step p gases = ok (o', q') := by
      unfold deco_core.plan.AscentPlanner.step
      simp only [hphase, hccr]
      exact htravel
    rw [hstep] at hsame
    cases RustM.ok_injective hsame
    rcases h with ⟨leg', hleg', h⟩ | ⟨⟨e, h⟩, -⟩
    · rw [hr] at hleg'
      cases RustM.ok_injective hleg'
      exact h.keeps
    · cases h

/-- `charge_stop`. -/
theorem charge_stop_spec (stop : deco_core.plan.Stop) (hd : 0 ≤ stop.depth.val)
    (ht : 0 ≤ stop.duration.val) (hb : 0 ≤ stop.break_minutes.val)
    (gases : Slice deco_core.gas.Gas) (rate : deco_core.units.Liters)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e)
    (used : Slice deco_core.units.Liters) :
    deco_core.dive.charge_stop stop gases rate e used ⦃ o used' =>
      (o = .Ok () ∧ ∃ costs, StopCost e rate stop costs ∧ Charged gases.val used used' costs) ∨
        ∃ x, o = .Err x ⦄ := by
  have h1 : stop.duration.val < 2 ^ 63 := by scalar_tac
  have h2 : stop.break_minutes.val < 2 ^ 63 := by scalar_tac
  unfold deco_core.dive.charge_stop
  step with minutes_sub_spec stop.duration stop.break_minutes (by omega) (by omega) as ⟨t, ht'⟩
  simp only [deco_core.dive.Stretch.new, bind_ok]
  step with charge_spec (.mk stop.gas stop.depth stop.depth t) gases rate e he hd hd used as ⟨o1, used1, h⟩
  rcases h with ⟨ho1, v, hv, hcharged⟩ | ⟨x, ho1⟩
  swap
  · simp only [ho1, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [ho1, result_branch_ok, bind_ok]
  cases hgas : stop.break_gas with
  | none =>
    simp only [WP.spec_ok]
    exact .inl ⟨rfl, _, ⟨(_, v), hv, rfl, rfl, rfl, ht', by rw [hgas]⟩, hcharged⟩
  | some g =>
    simp only
    refine WP.spec_mono (charge_spec (.mk g stop.depth stop.depth stop.break_minutes) gases rate e he hd hd used1) ?_
    rintro ⟨o2, used2⟩ (⟨ho2, w, hw, hcharged'⟩ | h)
    · refine .inl ⟨ho2, _, ⟨(_, v), hv, rfl, rfl, rfl, ht', ?_⟩, hcharged.trans hcharged'⟩
      rw [hgas]
      exact ⟨(_, w), hw, rfl, rfl⟩
    · exact .inr h

/-- `charge_ascent`: the planner stepped to the surface, and what that takes. -/
theorem charge_ascent_spec (p₀ : deco_core.plan.AscentPlanner) (hp₀ : PlannerValid p₀)
    (hccr₀ : p₀.ccr = none) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) (rate : deco_core.units.Liters)
    (used₀ : Slice deco_core.units.Liters) :
    deco_core.dive.charge_ascent p₀ gases rate used₀ ⦃ o used' =>
      (o = .Ok () ∧ ∃ costs t q, AscentCosts p₀.probe.environment rate gases p₀ costs ∧
        Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p₀ t q ∧
        Charged gases.val used₀ used' costs) ∨ ∃ e, o = .Err e ⦄ := by
  have he := hp₀.probe.environment
  unfold deco_core.dive.charge_ascent deco_core.dive.charge_ascent_loop
  simp only [deco_core.plan.AscentPlanner.model, deco_core.model.DecoModel.impl.environment,
    deco_core.plan.AscentPlanner.budget, bind_ok]
  apply loop.spec_decr_nat (fun z => z.2.2.val)
    (fun z => PlannerValid z.1 ∧ z.1.ccr = none ∧ ∀ costs t q used',
      AscentCosts p₀.probe.environment rate gases z.1 costs →
      Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) z.1 t q →
      Charged gases.val z.2.1 used' costs →
      ∃ all, AscentCosts p₀.probe.environment rate gases p₀ all ∧
        Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p₀ t q ∧
        Charged gases.val used₀ used' all)
  swap
  · exact ⟨hp₀, hccr₀, fun costs t q used' h1 h2 h3 => ⟨costs, h1, h2, h3⟩⟩
  rintro ⟨p, used, b⟩ ⟨hp, hccr, hall⟩
  simp only at hp hccr hall ⊢
  unfold deco_core.dive.charge_ascent_loop.body
  rcases spend_iteration_eq b with ⟨-, hs⟩ | ⟨b', hb', hs⟩
  · simp only [hs, bind_ok, uncurry_apply_pair, result_branch_err, result_from_residual,
      WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hs, bind_ok, uncurry_apply_pair, result_branch_ok,
    deco_core.plan.AscentPlanner.impl.depth]
  rcases next_leg_step_spec p hp hccr gases hg with ⟨e, hnext⟩ | ⟨o, q, hstep, hq, h⟩
  · simp only [hnext, bind_ok, result_branch_err, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  -- What is left once the leg is charged.
  have after : ∀ (s : deco_core.plan.AscentStep) (spent : Slice deco_core.units.Liters)
      (x : List Cost), o = .Ok s → StepKept p q s →
      LegCost p₀.probe.environment rate gases.val p q x → Charged gases.val used spent x →
      (match s with
        | .Working => ok (.cont (q, spent, b'))
        | .Stop stop => do
          let (r, spent') ← deco_core.dive.charge_stop stop gases rate p₀.probe.environment spent
          let cf ← core.result.Result.Insts.CoreOpsTry_traitTry.branch r
          match cf with
          | .Continue _ => ok (.cont (q, spent', b'))
          | .Break residual => do
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
              Unit (core.convert.From.Blanket deco_core.error.PlanError) residual
            ok (.done (r, spent'))
        | .Surfaced _ => ok (.done (.Ok (), spent)) :
          RustM (ControlFlow (deco_core.plan.AscentPlanner × Slice deco_core.units.Liters ×
            Std.U32) (core.result.Result Unit deco_core.error.PlanError ×
            Slice deco_core.units.Liters))) ⦃ r =>
        match r with
        | .done y => (y.1 = .Ok () ∧ ∃ costs t q,
            AscentCosts p₀.probe.environment rate gases p₀ costs ∧
            Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p₀ t q ∧
            Charged gases.val used₀ y.2 costs) ∨ ∃ e, y.1 = .Err e
        | .cont z => (PlannerValid z.1 ∧ z.1.ccr = none ∧ ∀ costs t q used',
            AscentCosts p₀.probe.environment rate gases z.1 costs →
            Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) z.1 t q →
            Charged gases.val z.2.1 used' costs →
            ∃ all, AscentCosts p₀.probe.environment rate gases p₀ all ∧
              Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p₀ t q ∧
              Charged gases.val used₀ used' all) ∧ z.2.2.val < b.val ⦄ := by
    rintro s spent x rfl ⟨hsame, hstop⟩ hleg hcharged
    cases s with
    | Working =>
      refine (WP.spec_ok _).mpr ⟨⟨hq, hsame.trans hccr, fun costs t r used' h1 h2 h3 => ?_⟩, ?_⟩
      · obtain ⟨z, hz, hz'⟩ := h2
        exact hall _ t r used' (.working hstep hleg h1)
          ⟨z, .step hstep (.inl rfl) hz, hz'⟩ (hcharged.trans h3)
      · simp only; omega
    | Surfaced t =>
      refine (WP.spec_ok _).mpr (.inl ⟨rfl, ?_⟩)
      obtain ⟨all, h1, h2, h3⟩ := hall x t q spent (.surfaced hstep hleg)
        ⟨p, .here p, hstep⟩ hcharged
      exact ⟨all, t, q, h1, h2, h3⟩
    | Stop stop =>
      obtain ⟨hs1, hs2, hs3⟩ := hstop stop rfl
      simp only
      step with charge_stop_spec stop (by rw [hs1]; exact hq.below_surface) hs2 hs3 gases rate
        p₀.probe.environment he spent as ⟨r, spent', h⟩
      rcases h with ⟨hr, costs', hcost, hcharged'⟩ | ⟨e, hr⟩
      swap
      · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
        exact .inr ⟨_, rfl⟩
      simp only [hr, result_branch_ok, bind_ok]
      refine (WP.spec_ok _).mpr ⟨hq, hsame.trans hccr, fun costs t r used' h1 h2 h3 => ?_, ?_⟩
      · obtain ⟨z, hz, hz'⟩ := h2
        exact hall _ t r used' (.stop hstep hleg hcost h1)
          ⟨z, .step hstep (.inr ⟨stop, rfl⟩) hz, hz'⟩
          (hcharged.trans (hcharged'.trans h3))
      · simp only; omega
  rcases h with ⟨hphase, hnext, hkept⟩ | ⟨hphase, leg, hnext, hplanned, hkept⟩
  · simp only [hnext, hstep, bind_ok, uncurry_apply_pair, result_branch_ok]
    cases o with
    | Err e =>
      simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
    | Ok s =>
      simp only [result_branch_ok, bind_ok]
      have hleg : LegCost p₀.probe.environment rate gases.val p q [] := by
        unfold LegCost
        cases h : p.phase with
        | Travel => exact absurd h hphase
        | Hold _ _ _ _ => rfl
        | Surfaced _ => rfl
      cases s <;>
        refine WP.spec_mono (after _ used [] rfl (hkept _ rfl) hleg (.none _ _)) ?_ <;>
        rintro (z | y) h <;> first | exact h | simpa only [and_assoc] using h
  · simp only [hnext, hstep, bind_ok, uncurry_apply_pair, result_branch_ok]
    cases o with
    | Err e =>
      simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
    | Ok s =>
      obtain ⟨hk, -, hto, htime⟩ := hkept s rfl
      simp only [result_branch_ok, bind_ok, meters_le_eq, hplanned.2.1, decide_true, massert,
        ite_true, deco_core.dive.Stretch.of_leg, deco_core.dive.Stretch.new]
      step with charge_spec (.mk leg.gas p.depth leg.to leg.duration) gases rate p₀.probe.environment he hp.below_surface
        (by rw [← hto]; exact hq.below_surface) used as ⟨r, spent, h⟩
      rcases h with ⟨hr, v, hv, hcharged⟩ | ⟨e, hr⟩
      swap
      · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
        exact .inr ⟨_, rfl⟩
      simp only [hr, result_branch_ok, bind_ok]
      have hleg : LegCost p₀.probe.environment rate gases.val p q
          [(.mk leg.gas p.depth leg.to leg.duration, v)] := by
        unfold LegCost
        rw [hphase]
        exact ⟨leg, _, rfl, hv, rfl, hplanned, hto, htime⟩
      cases s <;>
        refine WP.spec_mono (after _ spent _ rfl hk hleg hcharged) ?_ <;>
        rintro (z | y) h <;> first | exact h | simpa only [and_assoc] using h

/-! ### The whole dive -/

/-- What the way back down takes, for a diver at `start` whose ceiling is deeper. `p` is the
planner that starts there, so its depth is the first stop. -/
def WayBackCost (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (gases : List deco_core.gas.Gas) (start : deco_core.units.Meters)
    (p : deco_core.plan.AscentPlanner) (costs : List Cost) : Prop :=
  (p.depth.val ≤ start.val ∧ costs = []) ∨
    (start.val < p.depth.val ∧ ∃ (g : deco_core.gas.Gas) (x : Cost), costs = [x] ∧
      Costs e rate x ∧ bestGas p.config p.probe.environment gases p.depth.val start.val = some g ∧
      x.1 = { gas := g, «from» := start, «to» := p.depth, duration := p.travel_time })

/-- `clear`. -/
theorem clear_spec (used : Slice deco_core.units.Liters) (n : Std.Usize) :
    deco_core.dive.clear used n ⦃ o used' =>
      (o = .Ok () ∧ n.val ≤ used.val.length ∧ used'.val.length = used.val.length ∧
        (∀ i < n.val, used'.val[i]? = some deco_core.units.Liters.ZERO) ∧
        ∀ i, n.val ≤ i → used'.val[i]? = used.val[i]?) ∨ ∃ e, o = .Err e ⦄ := by
  unfold deco_core.dive.clear deco_core.dive.clear_loop
  apply loop.spec_decr_nat (fun z => n.val - z.1.start.val)
    (fun z => z.1.end = n ∧ z.1.start.val ≤ n.val ∧ z.1.start.val ≤ used.val.length ∧
      z.2.val.length = used.val.length ∧
      (∀ i < z.1.start.val, z.2.val[i]? = some deco_core.units.Liters.ZERO) ∧
      ∀ i, z.1.start.val ≤ i → z.2.val[i]? = used.val[i]?)
  · rintro ⟨⟨s, e⟩, u⟩ ⟨he, h1, h2, h3, h4, h5⟩
    simp only at he h1 h2 h3 h4 h5 ⊢
    subst he
    unfold deco_core.dive.clear_loop.body
    step with range_next as ⟨o, it, hnext⟩
    rcases hnext with ⟨hend, ho⟩ | ⟨hlt, k, hk, ho, hit⟩
    · subst ho
      have hs : s.val = e.val := by omega
      rw [hs] at h2 h4 h5
      exact (WP.spec_ok _).mpr (.inl ⟨rfl, h2, h3, h4, h5⟩)
    · subst ho hit
      simp only
      rcases entry_eq u s with ⟨hin, back, hget, hback⟩ | ⟨hge, back, hget⟩
      swap
      · simp only [hget, bind_ok, uncurry_apply_pair, WP.spec_ok]
        exact .inr ⟨_, rfl⟩
      simp only [hget, bind_ok, uncurry_apply_pair, WP.spec_ok, hback]
      refine ⟨trivial, by omega, by omega, by simpa using h3, fun i hi => ?_, fun i hi => ?_,
        by omega⟩
      · simp only [Slice.set_val_eq, List.getElem?_set]
        by_cases his : s.val = i
        · subst his; simp [hin]
        · simp only [his, if_false]; exact h4 i (by omega)
      · simp only [Slice.set_val_eq, List.getElem?_set]
        rw [ite_eq_right (by omega)]
        exact h5 i (by omega)
  · exact ⟨rfl, by simp, by simp, rfl, fun i hi => by simp at hi, fun i _ => rfl⟩

/-- `used'` holds the gas for the dive that ends at the last level as `diver`, with the
planner `p` for the ascent: the sum over the levels, the way back down if there is one, and
the ascent, for each gas in the list. The rest of `used` is as it was. -/
def GasCounted (c : deco_core.dive.DiveConfig) (m : deco_core.model.DecoModel)
    (first : deco_core.dive.Level) (levels : List deco_core.dive.Level)
    (gases : Slice deco_core.gas.Gas) (rates : deco_core.dive.BreathingRates)
    (start : deco_core.units.Meters) (p : deco_core.plan.AscentPlanner)
    (used used' : Slice deco_core.units.Liters) : Prop :=
  ∃ bottom back up,
    LevelCosts c m.environment rates.bottom
      ⟨deco_core.units.Meters.ZERO, deco_core.units.Minutes.ZERO, first.gas⟩ levels bottom ∧
    WayBackCost m.environment rates.ascent gases.val start p back ∧
    AscentCosts m.environment rates.ascent gases p up ∧
    gases.val.length ≤ used.val.length ∧ used'.val.length = used.val.length ∧
    (∀ i < gases.val.length, ∃ u, used'.val[i]? = some u ∧
      u.val = min (usedOf gases.val i (bottom ++ (back ++ up))) (2 ^ 63 - 1)) ∧
    ∀ i, gases.val.length ≤ i → used'.val[i]? = used.val[i]?

/-- `DecoModel::dive_gas`. It never panics. -/
theorem dive_gas_spec (m : deco_core.model.DecoModel) (hv : StartValid m)
    (levels : Slice deco_core.dive.Level) (hl : ∀ l ∈ levels.val, GasValid l.gas)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g)
    (c : deco_core.dive.DiveConfig) (rates : deco_core.dive.BreathingRates)
    (used : Slice deco_core.units.Liters) :
    deco_core.dive.DecoModel.dive_gas m levels gases c rates used ⦃ o used' =>
      (o = .Ok () ∧ ∃ first diver last p t q, levels.val.head? = some first ∧
        Dived c m (surfaceBefore (openStay first)) (levels.val.map openStay) diver last ∧
        deco_core.plan.DecoModel.ascent_planner diver last.depth gases c.ascent = ok (.Ok p) ∧
        Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p t q ∧
        GasCounted c m first levels.val gases rates last.depth p used used') ∨
      ∃ e, o = .Err e ⦄ := by
  unfold deco_core.dive.DecoModel.dive_gas
  step with dive_config_spec c as ⟨r, hr⟩
  rcases hr with ⟨hr, hc⟩ | ⟨⟨e, hr⟩, -⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr, result_branch_ok, bind_ok]
  step with validate_spec m as ⟨r1, hr1⟩
  rcases hr1 with ⟨hr1, hholds⟩ | ⟨⟨f, hr1⟩, -⟩
  swap
  · simp only [hr1, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr1, result_branch_ok, bind_ok]
  have hm : ModelValid m := ⟨hholds, hv.environment, hv.low, hv.high, hv.reference⟩
  step with slice_first_eq levels as ⟨o, ho⟩
  cases o with
  | none => exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
  | some first =>
  have hfirst : GasValid first.gas := hl first (List.mem_of_head? ho.symm)
  have hlen : (Slice.len gases).val = gases.val.length := by simp
  simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, bind_ok]
  step with clear_spec used (Slice.len gases) as ⟨r2, used1, h⟩
  rcases h with ⟨hr2, hn, hlen1, hzero, hrest⟩ | ⟨e, hr2⟩
  swap
  · simp only [hr2, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  rw [hlen] at hn hzero hrest
  simp only [hr2, result_branch_ok, bind_ok]
  step with charge_levels_spec c hc m hm hv.water first.gas hfirst levels hl gases rates.bottom
    used1 as ⟨r3, diver, used2, h⟩
  rcases h with ⟨last, bottom, hr3, hd, hde, hd0, hdived, hbottom, hcharged⟩ | ⟨e, hr3⟩
  swap
  · simp only [hr3, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr3, result_branch_ok, bind_ok]
  have hstart : StartValid diver := ⟨hde ▸ hv.environment, hde ▸ hv.water, hd.low, hd.high,
    hd.reference⟩
  obtain ⟨r4, hr4, hp⟩ :=
    WP.spec_imp_exists (ascent_planner_spec diver last.depth gases hg c.ascent hstart)
  simp only [hr4, bind_ok]
  rcases hp with ⟨p, rfl, hstarted, hvalid⟩ | ⟨e, rfl⟩
  swap
  · simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  obtain ⟨-, -, -, -, -, -, hccr, -, -, -, hreturned⟩ := hstarted
  have hpe : p.probe.environment = m.environment := by
    rcases hreturned with ⟨-, -, -, h⟩ | ⟨-, -, -, g, -, h⟩
    · rw [h, hde]
    · rw [h.environment, hde]
  have hlen2 : (Slice.len used2).val = used2.val.length := by simp
  have henough : (Slice.len used2) ≥ (Slice.len gases) := by
    rw [ge_iff_le, UScalar.le_equiv, hlen, hlen2, hcharged.length, hlen1]
    exact hn
  simp only [result_branch_ok, bind_ok, henough, decide_true, massert, ite_true]
  -- What is left once the way back is charged.
  have after : ∀ (used3 : Slice deco_core.units.Liters) (back : List Cost),
      WayBackCost m.environment rates.ascent gases.val last.depth p back →
      Charged gases.val used2 used3 back →
      deco_core.dive.charge_ascent p gases rates.ascent used3 ⦃ o used' =>
        (o = .Ok () ∧ ∃ first diver last p t q, levels.val.head? = some first ∧
          Dived c m (surfaceBefore (openStay first)) (levels.val.map openStay) diver last ∧
          deco_core.plan.DecoModel.ascent_planner diver last.depth gases c.ascent = ok (.Ok p) ∧
          Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p t q ∧
          GasCounted c m first levels.val gases rates last.depth p used used') ∨
        ∃ e, o = .Err e ⦄ := by
    intro used3 back hback hcharged3
    refine WP.spec_mono (charge_ascent_spec p hvalid hccr gases hg rates.ascent used3) ?_
    rintro ⟨o, used'⟩ (⟨ho', up, t, q, hup, hsurf, hcharged4⟩ | h)
    swap
    · exact .inr h
    rw [hpe] at hup
    have hsum := hcharged.trans (hcharged3.trans hcharged4)
    refine .inl ⟨ho', first, diver, last, p, t, q, ho.symm, hdived, hr4, hsurf, bottom, back, up,
      hbottom, hback, hup, hn, hsum.length.trans hlen1, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨u, hu, hu'⟩ := hsum.sums i _ (hzero i hi)
      refine ⟨u, hu, ?_⟩
      rw [hu', show deco_core.units.Liters.ZERO.val = 0 by simp [deco_core.units.Liters.ZERO],
        zero_add]
    · rw [← hrest i hi]
      cases hu : used1.val[i]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at hu ⊢
        rw [hsum.length]
        exact hu
      | some u =>
        obtain ⟨u', hu1, hu2⟩ := hsum.sums i u hu
        rw [usedOf_past hsum.listed hi] at hu2
        have : u.val < 2 ^ 63 := by scalar_tac
        rw [hu1, show u' = u from IScalar.eq_of_val_eq (by omega)]
  unfold deco_core.plan.AscentPlanner.way_back
  simp only [meters_le_eq, bind_ok, deco_core.model.DecoModel.impl.environment]
  by_cases hdown : p.depth.val ≤ last.depth.val
  · simp only [hdown, decide_true, ite_true, bind_ok, result_branch_ok]
    exact after used2 [] (.inl ⟨hdown, rfl⟩) (.none _ _)
  simp only [hdown, decide_false, Bool.false_eq_true, ite_false]
  obtain ⟨r5, hr5, h⟩ := WP.spec_imp_exists (usable_gas_spec p.config hvalid.config
    p.probe.environment hvalid.probe.environment gases hg p.depth last.depth hd0)
  simp only [hr5, bind_ok]
  cases r5 with
  | Err e =>
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  | Ok g =>
  have hbest := chooseFx_ok h.symm
  simp only [result_branch_ok, bind_ok, deco_core.dive.Stretch.of_leg,
    deco_core.dive.Stretch.new]
  step with charge_spec (.mk g last.depth p.depth p.travel_time) gases rates.ascent m.environment hv.environment hd0
    hvalid.below_surface used2 as ⟨r6, used3, h⟩
  rcases h with ⟨hr6, v, hv', hcharged3⟩ | ⟨e, hr6⟩
  swap
  · simp only [hr6, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr6, result_branch_ok, bind_ok]
  exact after used3 _ (.inr ⟨not_le.mp hdown, g, _, rfl, hv', hbest, rfl⟩) hcharged3

/-- The dive that `dive_gas` counts is the one `plan_dive` gives for the same arguments: the
planner whose steps are counted is the one that gave its ascent and the model it returns. -/
theorem dive_gas_plan (m : deco_core.model.DecoModel) (hv : StartValid m)
    (levels : Slice deco_core.dive.Level) (hl : ∀ l ∈ levels.val, GasValid l.gas)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g)
    (c : deco_core.dive.DiveConfig) (rates : deco_core.dive.BreathingRates)
    (used used' : Slice deco_core.units.Liters) (out out' : Slice deco_core.plan.Stop)
    (s : deco_core.dive.DiveSummary)
    (hplan : deco_core.dive.DecoModel.plan_dive m levels gases c out = ok (.Ok s, out'))
    (hgas : deco_core.dive.DecoModel.dive_gas m levels gases c rates used = ok (.Ok (), used')) :
    ∃ (first : deco_core.dive.Level) (diver : deco_core.model.DecoModel)
      (last : deco_core.dive.Stay) (p : deco_core.plan.AscentPlanner)
      (t : deco_core.plan.AscentTotals) (q : deco_core.plan.AscentPlanner),
      levels.val.head? = some first ∧
      deco_core.plan.DecoModel.ascent_planner diver last.depth gases c.ascent = ok (.Ok p) ∧
      deco_core.plan.DecoModel.plan_ascent diver last.depth gases c.ascent out =
        ok (.Ok s.ascent, out') ∧
      Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p t q ∧ s.after = q.probe ∧
      GasCounted c m first levels.val gases rates last.depth p used used' := by
  obtain ⟨x, hx, h1⟩ := WP.spec_imp_exists (plan_dive_spec m hv levels hl gases hg c out)
  rw [hplan] at hx
  cases RustM.ok_injective hx
  obtain ⟨y, hy, h2⟩ := WP.spec_imp_exists (dive_gas_spec m hv levels hl gases hg c rates used)
  rw [hgas] at hy
  cases RustM.ok_injective hy
  rcases h1 with ⟨s', hs, -, first, diver, last, hfirst, hd, hascent, ⟨p, t, q, hp, hsurf, -, hafter⟩,
    -⟩ | ⟨e, h⟩
  swap
  · cases h
  cases hs
  rcases h2 with ⟨-, first', diver', last', p', t', q', hfirst', hd', hp', -, hcounted⟩ | ⟨e, h⟩
  swap
  · cases h
  rw [List.head?_map, hfirst'] at hfirst
  cases hfirst
  obtain ⟨rfl, rfl⟩ := hd.unique hd'
  rw [hp] at hp'
  cases RustM.ok_injective hp'
  exact ⟨first', diver, last, p, t, q, hfirst', hp, hascent, hsurf, hafter, hcounted⟩

end DecoLink
