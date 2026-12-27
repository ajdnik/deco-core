import DecoModel.Verification.Route

/-!
# The planner's choice of gas

Which gas to travel on or stop on, which one to take breaks on, and the depths where
the choice may change. `bestGas_spec` says what the choice comes to: a gas that is
carried, that may be breathed over the whole range asked about, and that no other
such gas is richer than.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### Depths a gas allows -/

/-- `water_depth`: the depth whose water weighs `water`, to the nearest micrometre. -/
def waterDepthFx (water : ℤ) (mpb : ℕ) : ℤ :=
  if water < 0 then -(((water.natAbs * mpb + 2 ^ 39) / 2 ^ 40 : ℕ) : ℤ)
  else ((water.natAbs * mpb + 2 ^ 39) / 2 ^ 40 : ℕ)

theorem water_depth_spec (w : deco_core.units.Bar) (mpb : deco_core.units.Meters)
    (h0 : 0 < mpb.val) (h1 : mpb.val < 2 ^ 32) :
    deco_core.environment.water_depth w mpb false ⦃ r =>
      r.val = waterDepthFx w.val mpb.val.toNat ∧ |r.val| ≤ 2 ^ 56 ⦄ := by
  have hw : -2 ^ 63 ≤ w.val ∧ w.val < 2 ^ 63 := by constructor <;> scalar_tac
  have hz : (0#i64 : Std.I64).val = 0 := by simp
  unfold deco_core.environment.water_depth waterDepthFx
  step as ⟨size, hsize⟩
  step as ⟨m, hm⟩
  step as ⟨per, hper⟩
  have hsize' : size.val = w.val.natAbs := by omega
  have hper' : per.val = mpb.val.toNat := by omega
  have hprod : size.val * per.val ≤ 2 ^ 63 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  rw [show deco_core.units.BITS = 40#u32 by simp [deco_core.units.BITS]]
  step with mul_shift_forty_spec size per (by omega) as ⟨x, hx⟩
  rw [hsize', hper'] at hx hprod
  generalize hq : (w.val.natAbs * mpb.val.toNat + 2 ^ 39) / 2 ^ 40 = q at hx ⊢
  have hq' : q ≤ 2 ^ 55 + 1 := by omega
  step as ⟨r, hr⟩
  have hnear : core.result.Result.unwrap_or r core.num.I64.MAX ⦃ v => v.val = (q : ℤ) ⦄ := by
    rcases hr with ⟨-, v, hv, hv'⟩ | ⟨hbad, -⟩
    · subst hv; simp only [core.result.Result.unwrap_or, WP.spec_ok]; omega
    · omega
  step with hnear as ⟨near, hnear'⟩
  simp only [bar_lt_eq, bind_ok, bar_zero]
  by_cases h : w.val < 0
  · simp only [h, decide_true, ite_true, Bool.false_eq_true, ite_false,
      core.num.I64.saturating_neg]
    step with i64_saturating_sub_spec 0#i64 near (by rw [hz]; omega) (by rw [hz]; omega)
      as ⟨v, hv⟩
    rw [abs_le]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, bind_ok, WP.spec_ok]
    rw [abs_le]; omega

/-- `Gas::max_operating_depth` of a gas with oxygen in it: where its oxygen reaches the
limit. -/
def operatingDepthFx (limit : ℤ) (mpb o2 : ℕ) : ℤ :=
  max (waterDepthFx (min (DecoSpec.divideByShare limit o2 : ℤ) (2 ^ 63 - 1) - 2 ^ 40) mpb) 0

theorem millibar_spec : deco_core.units.Bar.from_millibar 1000#i64 ⦃ r => r.val = 2 ^ 40 ⦄ := by
  have h1 : (1000#i64 : Std.I64).val = 1000 := by simp
  have h2 : (1000#u32 : Std.U32).val = 1000 := by simp
  unfold deco_core.units.Bar.from_millibar
  step with binary_spec 1000#i64 1000#u32 (by omega) (by omega) (by omega) (by omega) as ⟨r, hr⟩
  rw [hr]; norm_num

theorem flat_surface_spec : deco_core.gas.FLAT_SURFACE ⦃ r => r.val = 2 ^ 40 ⦄ := by
  unfold deco_core.gas.FLAT_SURFACE
  exact millibar_spec

theorem operating_depth_spec (g : deco_core.gas.Gas) (limit : deco_core.units.Bar)
    (mpb : deco_core.units.Meters) (h0 : 0 < mpb.val) (h1 : mpb.val < 2 ^ 32) :
    deco_core.gas.Gas.max_operating_depth g limit mpb ⦃ r =>
      (g.o2.val = 0 ∧ r = none) ∨ (g.o2.val ≠ 0 ∧ ∃ d, r = some d ∧ 0 ≤ d.val ∧
        d.val = operatingDepthFx limit.val mpb.val.toNat g.o2.val) ⦄ := by
  have hz : (0#i64 : Std.I64).val = 0 := by simp
  unfold deco_core.gas.Gas.max_operating_depth operatingDepthFx
  simp only [fraction_eq_zero, bind_ok]
  by_cases h : g.o2.val = 0
  · simp only [h, decide_true, ite_true, WP.spec_ok]; exact .inl ⟨by trivial, by trivial⟩
  simp only [h, decide_false, Bool.false_eq_true, ite_false]
  step with divide_by_share_spec limit g.o2 as ⟨i, hi⟩
  step with flat_surface_spec as ⟨b, hb⟩
  step with bar_sub_spec i b (by omega) (by omega) as ⟨w, hw⟩
  step with water_depth_spec w mpb h0 h1 as ⟨d, hd, _hd1⟩
  unfold deco_core.units.Meters.non_negative
  step as ⟨r, hr⟩
  refine .inr ⟨by trivial, r, rfl, by omega, ?_⟩
  rw [hr, hd, hw, hb, hi]

/-! ### Which gas to breathe -/

/-- Within its operating depth, give or take what the settings tolerate. -/
def WithinLimit (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep : ℤ) (g : deco_core.gas.Gas) : Prop :=
  g.o2.val = 0 ∨ deep ≤ operatingDepthFx c.max_ppo2.val e.meters_per_bar.val.toNat g.o2.val +
    c.gas_switch_tolerance.val

/-- Enough oxygen to breathe, give or take the rounding of the mix. -/
def Breathable (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (shallow : ℤ) (g : deco_core.gas.Gas) : Prop :=
  c.min_ppo2.val ≤ DecoSpec.openPpo2Fx g.o2.val (min (DecoSpec.ambientFx e.surface_pressure.val
    e.meters_per_bar.val.toNat shallow) (2 ^ 63 - 1)) + 2 ^ 12

/-- A gas that may be breathed from `deep` up to `shallow`. -/
def Usable (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep shallow : ℤ) (g : deco_core.gas.Gas) : Prop :=
  WithinLimit c e deep g ∧ Breathable c e shallow g

instance (c e deep g) : Decidable (WithinLimit c e deep g) := by
  unfold WithinLimit; infer_instance
instance (c e shallow g) : Decidable (Breathable c e shallow g) := by
  unfold Breathable; infer_instance
instance (c e deep shallow g) : Decidable (Usable c e deep shallow g) := by
  unfold Usable; infer_instance

/-- The richer of two usable gases, the first where they are as rich. -/
def richer (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep shallow : ℤ) (best : Option deco_core.gas.Gas) (g : deco_core.gas.Gas) :
    Option deco_core.gas.Gas :=
  if Usable c e deep shallow g then
    match best with
    | none => some g
    | some b => if g.o2.val ≤ b.o2.val then some b else some g
  else best

/-- The richest gas that may be breathed from `deep` up to `shallow`. -/
def bestGas (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) (deep shallow : ℤ) : Option deco_core.gas.Gas :=
  gases.foldl (richer c e deep shallow) none

/-- `usable_gas`: the richest usable gas, or why there is none. -/
def chooseFx (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) (deep shallow : ℤ) :
    core.result.Result deco_core.gas.Gas deco_core.error.PlanError :=
  match bestGas c e gases deep shallow with
  | some g => .Ok g
  | none => .Err (if ∃ g ∈ gases, WithinLimit c e deep g then .NoBreathableGas else .NoGasWithinMod)

theorem richer_spec (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep shallow : ℤ) (l : List deco_core.gas.Gas) : ∀ best,
    match l.foldl (richer c e deep shallow) best with
    | none => best = none ∧ ∀ g ∈ l, ¬ Usable c e deep shallow g
    | some r => (best = some r ∨ (r ∈ l ∧ Usable c e deep shallow r)) ∧
        (∀ b, best = some b → b.o2.val ≤ r.o2.val) ∧
        ∀ g ∈ l, Usable c e deep shallow g → g.o2.val ≤ r.o2.val := by
  induction l with
  | nil => intro best; cases best <;> simp
  | cons x l ih =>
    intro best
    have h := ih (richer c e deep shallow best x)
    rw [List.foldl_cons]
    have hx : (Usable c e deep shallow x ∧ (richer c e deep shallow best x = some x ∨
          richer c e deep shallow best x = best) ∧ ∃ r, richer c e deep shallow best x = some r ∧
          x.o2.val ≤ r.o2.val ∧ ∀ b, best = some b → b.o2.val ≤ r.o2.val) ∨
        (¬ Usable c e deep shallow x ∧ richer c e deep shallow best x = best) := by
      unfold richer
      by_cases hu : Usable c e deep shallow x
      · refine .inl ⟨hu, ?_⟩
        rw [ite_eq_left hu]
        cases best with
        | none => simp
        | some b => simp only; split_ifs with h' <;> simp <;> omega
      · exact .inr ⟨hu, ite_eq_right hu⟩
    split at h
    · next hr =>
      rcases hx with ⟨-, -, r, hr', -⟩ | ⟨hu, hb⟩
      · rw [h.1] at hr'; cases hr'
      · refine ⟨hb ▸ h.1, ?_⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hu
        · exact h.2 g hg
    · next r hr =>
      obtain ⟨h1, h2, h3⟩ := h
      rcases hx with ⟨hu, hpick, r', hr', hle, hbest⟩ | ⟨hu, hb⟩
      · refine ⟨?_, fun b hb => (hbest b hb).trans (h2 r' hr'), ?_⟩
        · rcases h1 with h1 | ⟨h1, h1'⟩
          · rcases hpick with hp | hp
            · rw [hp] at h1; cases h1; exact .inr ⟨by simp, hu⟩
            · exact .inl (hp ▸ h1)
          · exact .inr ⟨by simp [h1], h1'⟩
        · intro g hg hug
          rcases List.mem_cons.mp hg with rfl | hg
          · exact hle.trans (h2 r' hr')
          · exact h3 g hg hug
      · rw [hb] at h1 h2
        refine ⟨?_, h2, ?_⟩
        · rcases h1 with h1 | ⟨h1, h1'⟩
          · exact .inl h1
          · exact .inr ⟨by simp [h1], h1'⟩
        · intro g hg hug
          rcases List.mem_cons.mp hg with rfl | hg
          · exact absurd hug hu
          · exact h3 g hg hug

/-- The gas chosen is one carried, may be breathed over the whole range, and none that
may be is richer. -/
theorem bestGas_spec {c : deco_core.plan.AscentConfig} {e : deco_core.environment.Environment}
    {gases : List deco_core.gas.Gas} {deep shallow : ℤ} {g : deco_core.gas.Gas}
    (h : bestGas c e gases deep shallow = some g) : g ∈ gases ∧ Usable c e deep shallow g ∧
      ∀ g' ∈ gases, Usable c e deep shallow g' → g'.o2.val ≤ g.o2.val := by
  have := richer_spec c e deep shallow gases none
  unfold bestGas at h
  rw [h] at this
  obtain ⟨h1, -, h3⟩ := this
  rcases h1 with h1 | h1
  · cases h1
  · exact ⟨h1.1, h1.2, h3⟩

theorem chooseFx_ok {c : deco_core.plan.AscentConfig} {e : deco_core.environment.Environment}
    {gases : List deco_core.gas.Gas} {deep shallow : ℤ} {g : deco_core.gas.Gas}
    (h : chooseFx c e gases deep shallow = .Ok g) : bestGas c e gases deep shallow = some g := by
  unfold chooseFx at h
  cases hb : bestGas c e gases deep shallow with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; rfl

instance : DecidableEq deco_core.gas.Gas := fun a b =>
  decidable_of_iff (a.o2 = b.o2 ∧ a.he = b.he)
    ⟨fun h => by cases a; cases b; simp_all, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩

theorem gas_eq (a b : deco_core.gas.Gas) :
    deco_core.gas.Gas.Insts.CoreCmpPartialEqGas.eq a b = ok (decide (a = b)) := by
  obtain ⟨o1, h1⟩ := a
  obtain ⟨o2, h2⟩ := b
  unfold deco_core.gas.Gas.Insts.CoreCmpPartialEqGas.eq
    deco_core.units.Fraction.Insts.CoreCmpPartialEqFraction.eq
  simp only [bind_ok]
  by_cases h : o1 = o2 <;> by_cases h' : h1 = h2 <;> simp [h, h']

theorem contains_gas (g : deco_core.gas.Gas) : ∀ l : List deco_core.gas.Gas, g ∈ l →
    rust_primitives.slice.slice_contains_go deco_core.gas.Gas.Insts.CoreCmpPartialEqGas g l =
      ok true := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x l ih =>
    intro h
    unfold rust_primitives.slice.slice_contains_go
    simp only [gas_eq, bind_ok]
    by_cases hx : x = g
    · simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm hx))

theorem slack_spec : deco_core.plan.PRESSURE_SLACK ⦃ r => r.val = 2 ^ 12 ⦄ := by
  unfold deco_core.plan.PRESSURE_SLACK deco_core.units.Bar.from_bits
  step as ⟨r, hr⟩
  rw [hr, i64_size, show ((1 : ℤ) <<< 12) = 4096 by decide, bmod_exact _ (by norm_num) (by norm_num)]
  norm_num

theorem within_limit_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e)
    (deep : deco_core.units.Meters) (g : deco_core.gas.Gas) :
    deco_core.gas.Gas.is_within_mod g deep c.max_ppo2 e.meters_per_bar c.gas_switch_tolerance ⦃ r =>
      r = decide (WithinLimit c e deep.val g) ⦄ := by
  have hd : deep.val < 2 ^ 63 := by scalar_tac
  unfold deco_core.gas.Gas.is_within_mod WithinLimit
  step with operating_depth_spec g c.max_ppo2 e.meters_per_bar he.water_pos he.water_max
    as ⟨o, ho⟩
  rcases ho with ⟨h0, ho⟩ | ⟨h0, d, ho, _hd0, hdv⟩
  · subst ho; simp [h0]
  · subst ho
    simp only
    step with meters_add_spec d c.gas_switch_tolerance hc.tolerance as ⟨m, hm⟩
    simp only [meters_le_eq, WP.spec_ok, h0, false_or]
    rw [decide_eq_decide, hm, hdv]
    omega

/-- `usable_gas`. -/
theorem usable_gas_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) (deep shallow : deco_core.units.Meters)
    (hs : 0 ≤ shallow.val) :
    deco_core.plan.usable_gas gases deep shallow c e ⦃ r =>
      r = chooseFx c e gases.val deep.val shallow.val ⦄ := by
  unfold deco_core.plan.usable_gas
  step with slice_iter_spec as ⟨it, hit⟩
  have hloop : deco_core.plan.usable_gas_loop it deep shallow c e false none ⦃ within_ best =>
      (within_ = true ↔ ∃ g ∈ gases.val, WithinLimit c e deep.val g) ∧
        best = bestGas c e gases.val deep.val shallow.val ⦄ := by
    unfold deco_core.plan.usable_gas_loop
    apply loop.spec_decr_nat (fun z => (ahead z.1).length)
      (fun z => (∀ g ∈ ahead z.1, GasValid g) ∧
        ((z.2.1 = true ∨ ∃ g ∈ ahead z.1, WithinLimit c e deep.val g) ↔
          ∃ g ∈ gases.val, WithinLimit c e deep.val g) ∧
        (ahead z.1).foldl (richer c e deep.val shallow.val) z.2.2 =
          bestGas c e gases.val deep.val shallow.val)
    · rintro ⟨it, w, best⟩ ⟨hval, hw, hbest⟩
      simp only at hval hw hbest ⊢
      unfold deco_core.plan.usable_gas_loop.body
      step with slice_next it as ⟨o, it1, ho⟩
      rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
      · subst ho
        rw [hnil] at hw hbest
        refine (WP.spec_ok _).mpr ⟨?_, hbest⟩
        rw [← hw]; simp
      subst ho
      rw [hcons, List.foldl_cons] at hbest
      rw [hcons] at hw hval
      have hshort : (ahead it1).length < (ahead it).length := by rw [hcons]; simp
      have hval1 : ∀ g ∈ ahead it1, GasValid g := fun g h => hval g (by simp [h])
      simp only [deco_core.environment.Environment.impl.meters_per_bar, bind_ok]
      step with within_limit_spec c hc e he deep x as ⟨b, hb⟩
      by_cases hin : WithinLimit c e deep.val x
      · have hw1 : ((true = true ∨ ∃ g ∈ ahead it1, WithinLimit c e deep.val g) ↔
            ∃ g ∈ gases.val, WithinLimit c e deep.val g) := by
          rw [← hw]; simp only [true_or, true_iff]; exact .inr ⟨x, by simp, hin⟩
        simp only [hb, hin, decide_true, ite_true]
        have hx := hval x (by simp)
        unfold GasValid at hx
        have hmin := hc.oxygen_order
        have hmax := hc.oxygen_max
        step with ambient_at_spec e shallow he hs as ⟨a, ha, _ha0⟩
        step with ppo2_spec x a (by omega) as ⟨p, hp⟩
        step with slack_spec as ⟨s, hs'⟩
        unfold deco_core.units.Bar.Insts.CoreOpsArithAddBarBar.add
        step with i64_saturating_add_top_spec p s (by omega) as ⟨q, hq⟩
        have hbr : q.val < c.min_ppo2.val ↔ ¬ Breathable c e shallow.val x := by
          unfold Breathable; rw [hq, hs', hp, ha]; omega
        simp only [bar_lt_eq, bind_ok, hbr]
        by_cases hbre : Breathable c e shallow.val x
        · have hu : Usable c e deep.val shallow.val x := ⟨hin, hbre⟩
          simp only [hbre, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
          unfold richer at hbest
          rw [ite_eq_left hu] at hbest
          cases best with
          | none => exact (WP.spec_ok _).mpr ⟨hval1, hw1, hbest, hshort⟩
          | some cur =>
            simp only [deco_core.gas.Gas.impl.o2, bind_ok] at hbest ⊢
            step with fraction_ge_spec cur.o2 x.o2 as ⟨b6, hb6⟩
            by_cases hle : x.o2.val ≤ cur.o2.val
            · simp only [hb6, hle, decide_true, ite_true] at hbest ⊢
              exact (WP.spec_ok _).mpr ⟨hval1, hw1, hbest, hshort⟩
            · simp only [hb6, hle, decide_false, Bool.false_eq_true, ite_false] at hbest ⊢
              exact (WP.spec_ok _).mpr ⟨hval1, hw1, hbest, hshort⟩
        · have hu : ¬ Usable c e deep.val shallow.val x := fun h => hbre h.2
          simp only [hbre, not_false_eq_true, decide_true, ite_true]
          unfold richer at hbest
          rw [ite_eq_right hu] at hbest
          exact (WP.spec_ok _).mpr ⟨hval1, hw1, hbest, hshort⟩
      · have hu : ¬ Usable c e deep.val shallow.val x := fun h => hin h.1
        simp only [hb, hin, decide_false, Bool.false_eq_true, ite_false]
        unfold richer at hbest
        rw [ite_eq_right hu] at hbest
        refine (WP.spec_ok _).mpr ⟨hval1, ?_, hbest, hshort⟩
        rw [← hw]; simp [hin]
    · simp only [hit]
      exact ⟨hg, by simp, rfl⟩
  step with hloop as ⟨w, best, hw, hbest⟩
  have hcontains : core.option.Option.is_none_or
      deco_core.plan.usable_gas.closure.Insts.CoreOpsFunctionFnOnceTupleGasBool best gases =
        ok true := by
    unfold core.option.Option.is_none_or
    cases hb : best with
    | none => rfl
    | some b =>
      have hmem := (bestGas_spec (hbest.symm.trans hb)).1
      exact contains_gas b gases.val hmem
  simp only [hcontains, bind_ok, massert, ite_true]
  unfold chooseFx core.option.Option.ok_or
  rw [← hbest]
  cases best with
  | some b => cases w <;> simp
  | none =>
    cases w with
    | true => simp [hw.mp rfl]
    | false =>
      have : ¬ ∃ g ∈ gases.val, WithinLimit c e deep.val g := fun h => by simpa using hw.mpr h
      simp [this]

/-- `travel_gas`: the gas for the leg up from a depth, good for that depth and the next
stop up. -/
theorem travel_gas_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) (d : deco_core.units.Meters) (hd : 0 < d.val) :
    deco_core.plan.travel_gas gases d c e ⦃ r => r = chooseFx c e gases.val d.val
      (nextUpFx c.stop_interval.val c.last_stop.val d.val) ⦄ := by
  unfold deco_core.plan.travel_gas
  step with next_up_spec d c hc.interval hd as ⟨r, u, hr, hu⟩
  subst hr
  simp only [result_branch_ok, bind_ok]
  rw [← hu]
  exact usable_gas_spec c hc e he gases hg d u
    (by rw [hu]; exact (nextUpFx_range _ _ _ hc.interval hd).1)

/-! ### Breaks from oxygen -/

/-- The leaner of two gases a break could be on, the first where they are as lean. -/
def leaner (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (depth : ℤ) (stopGas : deco_core.gas.Gas) (best : Option deco_core.gas.Gas)
    (g : deco_core.gas.Gas) : Option deco_core.gas.Gas :=
  if g.o2.val < stopGas.o2.val ∧ Usable c e depth depth g then
    match best with
    | none => some g
    | some b => if b.o2.val ≤ g.o2.val then some b else some g
  else best

/-- The break gas for a stop: the leanest one that is leaner than the stop's and may be
breathed there; none where the settings ask for no breaks or the stop's oxygen is
below where they start. -/
def breakGasFx (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) (depth : ℤ) (stopGas : deco_core.gas.Gas) :
    Option deco_core.gas.Gas :=
  if c.break_on_minutes.val = 0 ∨ DecoSpec.openPpo2Fx stopGas.o2.val (min (DecoSpec.ambientFx
      e.surface_pressure.val e.meters_per_bar.val.toNat depth) (2 ^ 63 - 1)) <
        c.break_above_ppo2.val then none
  else gases.foldl (leaner c e depth stopGas) none

theorem leaner_mem (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (depth : ℤ) (s : deco_core.gas.Gas) (l : List deco_core.gas.Gas) : ∀ best g,
    l.foldl (leaner c e depth s) best = some g → best = some g ∨
      (g ∈ l ∧ g.o2.val < s.o2.val ∧ Usable c e depth depth g) := by
  induction l with
  | nil => intro best g h; exact .inl h
  | cons x l ih =>
    intro best g h
    rw [List.foldl_cons] at h
    rcases ih _ _ h with h | ⟨h1, h2⟩
    · unfold leaner at h
      split_ifs at h with hu
      · cases best with
        | none => cases h; exact .inr ⟨by simp, hu⟩
        | some b =>
          simp only at h
          split_ifs at h
          · exact .inl h
          · cases h; exact .inr ⟨by simp, hu⟩
      · exact .inl h
    · exact .inr ⟨by simp [h1], h2⟩

/-- `breaks_at`. -/
theorem breaks_at_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) (d : deco_core.units.Meters) (hd : 0 ≤ d.val)
    (s : deco_core.gas.Gas) (hs : GasValid s) :
    deco_core.plan.breaks_at gases d s c e ⦃ r =>
      match breakGasFx c e gases.val d.val s with
      | none => r = none
      | some g => ∃ on off, r = some { on := on, off := off, gas := g } ∧
          on.val = 60000 * c.break_on_minutes.val ∧ off.val = 60000 * c.break_off_minutes.val ∧
          60000 ≤ on.val ∧ 60000 ≤ off.val ⦄ := by
  have hz : (0#u32 : Std.U32).val = 0 := by simp
  unfold deco_core.plan.breaks_at deco_core.plan.AscentConfig.oxygen_breaks breakGasFx
  by_cases hon : c.break_on_minutes = 0#u32
  · have : c.break_on_minutes.val = 0 := by rw [hon]; simp
    simp only [ite_eq_left hon, bind_ok, option_branch_none, option_from_residual, WP.spec_ok, this,
      true_or, ite_true]
  have hon' : c.break_on_minutes.val ≠ 0 := fun h => hon (UScalar.eq_of_val_eq (by rw [h, hz]))
  have hoff' : c.break_off_minutes.val ≠ 0 := fun h => hon' (hc.breaks.mpr h)
  have hon1 : c.break_on_minutes > 0#u32 := by scalar_tac
  have hoff1 : c.break_off_minutes > 0#u32 := by scalar_tac
  simp only [hon, ite_false, bind_ok, option_branch_some]
  step as ⟨a, ha, _ha0⟩
  unfold GasValid at hs
  step with ppo2_spec s a (by omega) as ⟨p, hp⟩
  rw [ha] at hp
  simp only [bar_lt_eq, bind_ok]
  rw [← hp]
  by_cases hlow : p.val < c.break_above_ppo2.val
  · simp [hlow]
  simp only [hlow, hon', decide_false, Bool.false_eq_true, ite_false, or_self]
  step with slice_iter_spec as ⟨it, hit⟩
  have hloop : deco_core.plan.breaks_at_loop it d s c.max_iterations
      c.max_stop_minutes c.stop_interval c.ascent_rate c.max_ppo2 c.last_stop
      c.gas_switch_tolerance c.surfacing_rate c.rate_zones c.rate_zone_count c.min_ppo2
      c.gas_switch_minutes c.require_below_ceiling c.setpoint_changes c.setpoint_change_count
      c.break_on_minutes c.break_off_minutes c.break_above_ppo2 e none ⦃ r =>
      r = gases.val.foldl (leaner c e d.val s) none ⦄ := by
    unfold deco_core.plan.breaks_at_loop
    apply loop.spec_decr_nat (fun z => (ahead z.1).length)
      (fun z => (∀ g ∈ ahead z.1, GasValid g) ∧ (ahead z.1).foldl (leaner c e d.val s) z.2 =
        gases.val.foldl (leaner c e d.val s) none)
    · rintro ⟨it, best⟩ ⟨hval, hbest⟩
      simp only at hval hbest ⊢
      unfold deco_core.plan.breaks_at_loop.body
      step with slice_next it as ⟨o, it1, ho⟩
      rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
      · subst ho
        rw [hnil] at hbest
        exact (WP.spec_ok _).mpr hbest
      subst ho
      rw [hcons, List.foldl_cons] at hbest
      rw [hcons] at hval
      have hshort : (ahead it1).length < (ahead it).length := by rw [hcons]; simp
      have hval1 : ∀ g ∈ ahead it1, GasValid g := fun g h => hval g (by simp [h])
      simp only [deco_core.gas.Gas.impl.o2, bind_ok, fraction_lt_eq]
      unfold leaner at hbest
      by_cases hl : x.o2.val < s.o2.val
      · simp only [hl, decide_true, ite_true, core.array.Array.as_slice,
          rust_primitives.slice.array_as_slice, bind_ok, true_and] at hbest ⊢
        have hone : (Array.to_slice (Array.make 1#usize [x])).val = [x] := by simp [Array.to_slice]
        step with usable_gas_spec c hc e he (Array.to_slice (Array.make 1#usize [x]))
          (by rw [hone]; simpa using hval x (by simp)) d d hd as ⟨r, hr⟩
        have hok : core.result.Result.is_ok r = ok (decide (Usable c e d.val d.val x)) := by
          rw [hr, hone]
          unfold chooseFx bestGas
          simp only [List.foldl_cons, List.foldl_nil, richer]
          by_cases hu : Usable c e d.val d.val x <;>
            simp [hu, core.result.Result.is_ok]
        simp only [hok, bind_ok]
        by_cases hu : Usable c e d.val d.val x
        · simp only [hu, decide_true, ite_true] at hbest ⊢
          cases best with
          | none => exact (WP.spec_ok _).mpr ⟨hval1, hbest, hshort⟩
          | some cur =>
            simp only [fraction_le_eq, bind_ok] at hbest ⊢
            by_cases hle : cur.o2.val ≤ x.o2.val
            · simp only [hle, decide_true, ite_true] at hbest ⊢
              exact (WP.spec_ok _).mpr ⟨hval1, hbest, hshort⟩
            · simp only [hle, decide_false, Bool.false_eq_true, ite_false] at hbest ⊢
              exact (WP.spec_ok _).mpr ⟨hval1, hbest, hshort⟩
        · simp only [hu, decide_false, Bool.false_eq_true, ite_false] at hbest ⊢
          exact (WP.spec_ok _).mpr ⟨hval1, hbest, hshort⟩
      · simp only [hl, decide_false, Bool.false_eq_true, ite_false, false_and] at hbest ⊢
        exact (WP.spec_ok _).mpr ⟨hval1, hbest, hshort⟩
    · simp only [hit]; exact ⟨hg, by trivial⟩
  step with hloop as ⟨best, hbest⟩
  simp only [hon1, hoff1, massert, ite_true, bind_ok]
  rw [← hbest]
  unfold core.option.Option.map
  cases best with
  | none => simp
  | some g =>
    simp only [deco_core.plan.breaks_at.closure.Insts.CoreOpsFunctionFnOnceTupleGasBreaks.call_once]
    step as ⟨i, hi⟩
    step with minutes_new_spec _ i hi as ⟨on, hon2⟩
    step as ⟨j, hj⟩
    step with minutes_new_spec _ j hj as ⟨off, hoff2⟩
    exact ⟨on, off, rfl, hon2, hoff2, by omega, by omega⟩

/-! ### Where the gas for a leg changes -/

/-- `switch_depth` of a gas with oxygen in it: the deepest stop it may be breathed at. -/
def switchFx (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (g : deco_core.gas.Gas) : ℤ :=
  min (operatingDepthFx c.max_ppo2.val e.meters_per_bar.val.toNat g.o2.val +
    c.gas_switch_tolerance.val) (2 ^ 63 - 1) / c.stop_interval.val * c.stop_interval.val

/-- `hypoxic_depth` of a gas with oxygen in it: the shallowest stop it may be breathed at. -/
def hypoxicFx (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (g : deco_core.gas.Gas) : ℤ :=
  nextStopFx (waterDepthFx (min (DecoSpec.divideByShare c.min_ppo2.val g.o2.val : ℤ) (2 ^ 63 - 1) -
    e.surface_pressure.val) e.meters_per_bar.val.toNat) c.stop_interval.val

theorem switch_depth_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e) (g : deco_core.gas.Gas) :
    deco_core.plan.switch_depth g c e ⦃ r => (g.o2.val = 0 ∧ r = none) ∨
      (g.o2.val ≠ 0 ∧ ∃ d, r = some d ∧ d.val = switchFx c e g) ⦄ := by
  have ht := hc.tolerance
  unfold deco_core.plan.switch_depth switchFx
  simp only [deco_core.environment.Environment.impl.meters_per_bar, bind_ok]
  step with operating_depth_spec g c.max_ppo2 e.meters_per_bar he.water_pos he.water_max
    as ⟨o, ho⟩
  rcases ho with ⟨h0, ho⟩ | ⟨h0, d, ho, hd0, hd⟩
  · subst ho
    simp only [option_branch_none, option_from_residual, bind_ok, WP.spec_ok]
    exact .inl ⟨h0, by trivial⟩
  subst ho
  simp only [option_branch_some, bind_ok]
  step with meters_add_spec d c.gas_switch_tolerance ht as ⟨m, hm⟩
  step with stop_depth_above_spec m c.stop_interval (by omega) hc.interval as ⟨r, hr⟩
  rw [hd] at hm
  generalize min (operatingDepthFx c.max_ppo2.val e.meters_per_bar.val.toNat g.o2.val +
    c.gas_switch_tolerance.val) (2 ^ 63 - 1) = z at hm ⊢
  exact .inr ⟨h0, r, rfl, by rw [hr, hm]⟩

theorem hypoxic_depth_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e) (g : deco_core.gas.Gas) :
    deco_core.plan.hypoxic_depth g c e ⦃ r => (g.o2.val = 0 ∧ r = none) ∨
      (g.o2.val ≠ 0 ∧ ∃ d, r = some d ∧ d.val = hypoxicFx c e g) ⦄ := by
  have hs0 := he.surface_pos
  have hs1 := he.surface_max
  unfold deco_core.plan.hypoxic_depth hypoxicFx deco_core.environment.Environment.depth_at
  simp only [deco_core.gas.Gas.impl.o2, fraction_eq_zero, bind_ok]
  by_cases h0 : g.o2.val = 0
  · simp only [h0, decide_true, ite_true, WP.spec_ok]
    exact .inl ⟨by trivial, by trivial⟩
  simp only [h0, decide_false, Bool.false_eq_true, ite_false]
  step with divide_by_share_spec c.min_ppo2 g.o2 as ⟨i, hi⟩
  step with bar_sub_spec i e.surface_pressure (by omega) (by omega) as ⟨w, hw⟩
  step with water_depth_spec w e.meters_per_bar he.water_pos he.water_max as ⟨d, hd, _hd1⟩
  step with next_stop_depth_spec d c.stop_interval hc.interval as ⟨r, hr, _hr0, _hr1⟩
  exact .inr ⟨by trivial, r, rfl, by rw [hr, hd, hw, hi]⟩

/-- At this depth the gas for the leg up is no longer `g`. -/
def GasChanges (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) (g : deco_core.gas.Gas) (d : ℤ) : Prop :=
  chooseFx c e gases d (nextUpFx c.stop_interval.val c.last_stop.val d) ≠ .Ok g

/-- The depths where the gas may change: where some gas comes within its limit or stops
being breathable. -/
def changeDepths (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) : List ℤ :=
  gases.flatMap fun g => if g.o2.val = 0 then [] else [switchFx c e g, hypoxicFx c e g]

/-- `leg_end`: how far up a leg from `depth` on `g` towards `target` goes before the gas
or the ascent rate changes. -/
noncomputable def legEndFx (c : deco_core.plan.AscentConfig)
    (e : deco_core.environment.Environment) (gases : List deco_core.gas.Gas)
    (g : deco_core.gas.Gas) (depth target : ℤ) : ℤ :=
  rateEnd c depth (lastBefore (GasChanges c e gases g) depth
    (changeDepths c e gases ++ [c.last_stop.val]) target)

theorem result_gas_ne (r : core.result.Result deco_core.gas.Gas deco_core.error.PlanError)
    (g : deco_core.gas.Gas) :
    core.cmp.PartialEq.ne.default (core.result.Result.Insts.CoreCmpPartialEqResult
      deco_core.gas.Gas.Insts.CoreCmpPartialEqGas
      deco_core.error.PlanError.Insts.CoreCmpPartialEqPlanError) r (.Ok g) ⦃ b =>
        b = true ↔ r ≠ .Ok g ⦄ := by
  simp only [core.cmp.PartialEq.ne.default,
    core.result.Result.Insts.CoreCmpPartialEqResult.eq]
  cases r with
  | Ok a =>
    simp only [gas_eq, bind_ok, WP.spec_ok]
    by_cases h : a = g <;> simp [h]
  | Err x => simp

theorem gas_change_at_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) (g : deco_core.gas.Gas)
    (b d f : deco_core.units.Meters) (hf : 0 ≤ f.val) (hfd : f.val ≤ d.val) :
    deco_core.plan.gas_change_at gases g b d f c e ⦃ r => r.val =
      lastBefore (GasChanges c e gases.val g) d.val [b.val] f.val ⦄ := by
  unfold deco_core.plan.gas_change_at
  simp only [meters_le_eq, meters_gt_eq, meters_lt_eq, bind_ok, hfd, decide_true, massert, ite_true]
  by_cases h1 : f.val < b.val
  · by_cases h2 : b.val < d.val
    · simp only [h1, h2, decide_true, ite_true, bind_ok]
      step with travel_gas_spec c hc e he gases hg b (by omega) as ⟨r, hr⟩
      step with result_gas_ne r g as ⟨x, hx⟩
      rw [hr] at hx
      cases x with
      | true =>
        simp only [ite_true, WP.spec_ok]
        rw [lastBefore_takes ⟨h1, h2, hx.mp rfl⟩]
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        rw [lastBefore_skips fun h => by simpa using hx.mpr h.2.2]
    · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, WP.spec_ok]
      rw [lastBefore_skips fun h => h2 h.2.1]
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false, bind_ok, WP.spec_ok]
    rw [lastBefore_skips fun h => h1 h.1]

theorem leg_end_loop_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) (g : deco_core.gas.Gas)
    (d f : deco_core.units.Meters) (hf : 0 ≤ f.val) (hfd : f.val ≤ d.val)
    (it : core.slice.iter.Iter deco_core.gas.Gas) (hit : ahead it = gases.val) :
    deco_core.plan.leg_end_loop it gases g d c e f ⦃ r => r.val =
      lastBefore (GasChanges c e gases.val g) d.val (changeDepths c e gases.val) f.val ⦄ := by
  unfold deco_core.plan.leg_end_loop
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => 0 ≤ z.2.val ∧ z.2.val ≤ d.val ∧
      lastBefore (GasChanges c e gases.val g) d.val (changeDepths c e gases.val) f.val =
      lastBefore (GasChanges c e gases.val g) d.val (changeDepths c e (ahead z.1)) z.2.val)
  · rintro ⟨it, f'⟩ ⟨h0, h1, hinv⟩
    simp only at h0 h1 hinv ⊢
    unfold deco_core.plan.leg_end_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil] at hinv
      exact (WP.spec_ok _).mpr hinv.symm
    subst ho
    simp only
    have hshort : (ahead it1).length < (ahead it).length := by rw [hcons]; simp
    have hsame : ∀ v : ℤ, lastBefore (GasChanges c e gases.val g) d.val [v] v = v :=
      fun v => lastBefore_skips fun h => lt_irrefl _ h.1
    have hrange : ∀ b v : ℤ, 0 ≤ v → v ≤ d.val →
        0 ≤ lastBefore (GasChanges c e gases.val g) d.val [b] v ∧
          lastBefore (GasChanges c e gases.val g) d.val [b] v ≤ d.val := fun b v hv hvd => by
      have := lastBefore_spec (GasChanges c e gases.val g) d.val [b] v hvd
      exact ⟨hv.trans this.1, this.2.1⟩
    have hone : ∀ (o : core.option.Option deco_core.units.Meters) (v : deco_core.units.Meters),
        0 ≤ v.val → v.val ≤ d.val → (do
          let b ← core.option.Option.unwrap_or o v
          deco_core.plan.gas_change_at gases g b d v c e) ⦃ r => 0 ≤ r.val ∧ r.val ≤ d.val ∧
            r.val = match o with
              | none => v.val
              | some b => lastBefore (GasChanges c e gases.val g) d.val [b.val] v.val ⦄ := by
      intro o v hv hvd
      cases o with
      | none =>
        simp only [core.option.Option.unwrap_or, bind_ok]
        step with gas_change_at_spec c hc e he gases hg g v d v hv hvd as ⟨r, hr⟩
        rw [hsame] at hr
        exact ⟨by omega, by omega, hr⟩
      | some b =>
        simp only [core.option.Option.unwrap_or, bind_ok]
        step with gas_change_at_spec c hc e he gases hg g b d v hv hvd as ⟨r, hr⟩
        have := hrange b.val v.val hv hvd
        rw [← hr] at this
        exact ⟨this.1, this.2, hr⟩
    step with switch_depth_spec c hc e he x as ⟨o1, ho1⟩
    have h1' := hone o1 f' h0 h1
    have hun : ∀ (o : core.option.Option deco_core.units.Meters) (v : deco_core.units.Meters),
        core.option.Option.unwrap_or o v = ok (o.getD v) := fun o v => by cases o <;> rfl
    simp only [hun, bind_ok] at h1' hone ⊢
    step with h1' as ⟨f1, h2, h3, hf1⟩
    step with hypoxic_depth_spec c hc e he x as ⟨o2, ho2⟩
    step with hone o2 f1 h2 h3 as ⟨f2, h4, h5, hf2⟩
    refine ⟨h4, h5, ?_, hshort⟩
    rw [hinv, hcons]
    unfold changeDepths
    rw [List.flatMap_cons]
    rcases ho1 with ⟨hz, ho1⟩ | ⟨hz, b1, ho1, hb1⟩
    · rcases ho2 with ⟨-, ho2⟩ | ⟨hz', -⟩
      · subst ho1 ho2
        rw [ite_eq_left hz, List.nil_append, hf2, hf1]
      · exact absurd hz hz'
    · rcases ho2 with ⟨hz', -⟩ | ⟨-, b2, ho2, hb2⟩
      · exact absurd hz' hz
      · subst ho1 ho2
        rw [ite_eq_right hz, lastBefore_append, hf2, hf1, ← hb1, ← hb2, lastBefore_cons _ _ b1.val]
  · refine ⟨hf, hfd, ?_⟩
    rw [hit]

/-- `leg_end`. -/
theorem leg_end_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e) (gases : Slice deco_core.gas.Gas)
    (hg : ∀ g ∈ gases.val, GasValid g) (g : deco_core.gas.Gas)
    (d f : deco_core.units.Meters) (hf : 0 ≤ f.val) (hfd : f.val ≤ d.val) :
    deco_core.plan.leg_end gases g d f c e ⦃ r =>
      r.val = legEndFx c e gases.val g d.val f.val ∧ f.val ≤ r.val ∧ r.val ≤ d.val ⦄ := by
  unfold deco_core.plan.leg_end legEndFx
  step with slice_iter_spec as ⟨it, hit⟩
  step with leg_end_loop_spec c hc e he gases hg g d f hf hfd it hit as ⟨f1, hf1⟩
  have h1 := lastBefore_spec (GasChanges c e gases.val g) d.val (changeDepths c e gases.val) f.val hfd
  rw [← hf1] at h1
  step with gas_change_at_spec c hc e he gases hg g c.last_stop d f1 (by omega) h1.2.1 as ⟨f2, hf2⟩
  have h2 := lastBefore_spec (GasChanges c e gases.val g) d.val [c.last_stop.val] f1.val h1.2.1
  rw [← hf2] at h2
  step with rate_change_between_spec c hc d f2 h2.2.1 as ⟨f3, hf3⟩
  have h3 := lastBefore_spec (fun b => rateAt c b ≠ rateAt c d.val) d.val
    ((zonesOf c).map (fun z => nextStopFx z.depth.val c.stop_interval.val) ++ [c.last_stop.val])
    f2.val h2.2.1
  have hr : f3.val = lastBefore (fun b => rateAt c b ≠ rateAt c d.val) d.val
    ((zonesOf c).map (fun z => nextStopFx z.depth.val c.stop_interval.val) ++ [c.last_stop.val])
    f2.val := hf3
  rw [← hr] at h3
  have hlo : f.val ≤ f3.val := by omega
  simp only [meters_ge_eq, meters_le_eq, bind_ok, hlo, h3.2.1, decide_true, massert, ite_true,
    WP.spec_ok]
  refine ⟨?_, by trivial, by trivial⟩
  rw [hf3, lastBefore_append, ← hf1, ← hf2]

end DecoLink
