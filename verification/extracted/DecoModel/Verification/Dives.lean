import DecoModel.Verification.NoStop

/-!
# Planning a whole dive

`plan_dive` and `plan_loop_dive` take the diver through a list of levels and hand the
ascent to the planner. `plan_dive_spec` says that a plan is just that: each level in order,
recorded as `record_transit` and `record` would, and then the `plan_ascent` of whoever that
leaves at the last level. What is proved of those calls therefore holds for a whole dive.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### What is breathed -/

/-- A supply that may be breathed from `deep` up to `shallow`. A loop is judged at the deep
end, where it holds the most oxygen. -/
def SupplyAllowed (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep shallow : ℤ) : deco_core.model.Supply → Prop
  | .Open g => Usable c e deep shallow g
  | .Loop l => LoopBreathable c e l deep

/-- The change of depth `DecoSpec` works out for a supply. -/
def travelSegment (a b : ℤ) (t : ℕ) : deco_core.model.Supply → DecoSpec.Segment
  | .Open g => .move a b g.o2.val g.he.val t
  | .Loop l => .loopMove a b l.setpoint.val l.diluent.o2.val l.diluent.he.val t

/-- The stay `DecoSpec` works out for a supply. -/
def staySegment (d : ℤ) (t : ℕ) : deco_core.model.Supply → DecoSpec.Segment
  | .Open g => .stay d g.o2.val g.he.val t
  | .Loop l => .loopStay d l.setpoint.val l.diluent.o2.val l.diluent.he.val t

/-- `r` is `m` after a segment, which may take no time. -/
def Took (m : deco_core.model.DecoModel) (s : DecoSpec.Segment)
    (r : deco_core.model.DecoModel) : Prop :=
  (s.duration = 0 ∧ r = m) ∨ (0 < s.duration ∧ AfterSegment m r s)

/-! ### One level -/

/-- `AscentConfig::at_levels`: the limits before the ascent. The oxygen limit is the one
for the levels, a depth is met exactly, and no setpoint changes. -/
def limitsOf (c : deco_core.dive.DiveConfig) : deco_core.plan.AscentConfig :=
  { c.ascent with
    max_ppo2 := c.max_ppo2
    gas_switch_tolerance := deco_core.units.Meters.ZERO
    setpoint_change_count := 0#u8 }

/-- What `DiveConfig::validate` accepts. -/
def DiveAccepted (c : deco_core.dive.DiveConfig) : Prop :=
  ConfigAccepted c.ascent ∧ 0 < c.descent_rate.val ∧ ConfigAccepted (limitsOf c)

/-- What is breathed from one level to the next: the switch is made at the shallower end. -/
def onTheWay (a b : deco_core.dive.Stay) : deco_core.model.Supply :=
  if a.depth.val < b.depth.val then b.supply else a.supply

/-- How long it takes from one level to the next, in milliseconds. -/
def travelTime (c : deco_core.dive.DiveConfig) (a b : deco_core.dive.Stay) : ℤ :=
  if a.depth.val < b.depth.val then timeForFx (b.depth.val - a.depth.val) c.descent_rate.val
  else timeForFx (a.depth.val - b.depth.val) c.ascent.ascent_rate.val

/-- The diver `m` at the level `a` goes to the level `b` and stays there, which leaves `r`.
Everything breathed is within the limits, there is time to get there, and the ceiling is no
deeper than the level on arrival. -/
def Moved (c : deco_core.dive.DiveConfig) (m : deco_core.model.DecoModel)
    (a b : deco_core.dive.Stay) (r : deco_core.model.DecoModel) : Prop :=
  0 ≤ b.depth.val ∧ 0 < b.duration.val ∧ Accepted m b.depth ∧
    SupplyAllowed (limitsOf c) m.environment (max a.depth.val b.depth.val)
      (min a.depth.val b.depth.val) (onTheWay a b) ∧
    SupplyAllowed (limitsOf c) m.environment b.depth.val b.depth.val b.supply ∧
    travelTime c a b ≤ b.duration.val ∧
    ∃ arrived,
      Took m (travelSegment a.depth.val b.depth.val (travelTime c a b).toNat (onTheWay a b))
        arrived ∧
      ceilingOf arrived ≤ b.depth.val ∧
      Took arrived (staySegment b.depth.val (b.duration.val - travelTime c a b).toNat b.supply) r

/-- The diver goes from one level to the next, to the end of the list. -/
inductive Dived (c : deco_core.dive.DiveConfig) :
    deco_core.model.DecoModel → deco_core.dive.Stay → List deco_core.dive.Stay →
      deco_core.model.DecoModel → deco_core.dive.Stay → Prop
  | arrived (m a) : Dived c m a [] m a
  | level {m m' r a b last rest} : deco_core.dive.DecoModel.go_to m a b c = ok (.Ok b, m') →
      Moved c m a b m' → Dived c m' b rest r last → Dived c m a (b :: rest) r last

/-- There is only one way through a list of levels. -/
theorem Dived.unique {c : deco_core.dive.DiveConfig} {m r r' : deco_core.model.DecoModel}
    {a last last' : deco_core.dive.Stay} {levels : List deco_core.dive.Stay}
    (h : Dived c m a levels r last) (h' : Dived c m a levels r' last') :
    r = r' ∧ last = last' := by
  induction h with
  | arrived => cases h'; exact ⟨rfl, rfl⟩
  | level hgo _ _ ih =>
    cases h' with
    | level hgo' _ hrest =>
      rw [hgo] at hgo'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (RustM.ok_injective hgo')
      exact ih hrest

theorem took_of {m : deco_core.model.DecoModel} {s : DecoSpec.Segment} {P : Prop}
    {o : core.result.Result Unit deco_core.error.Error} {r : deco_core.model.DecoModel}
    (h : Recorded m s P o r) :
    (o = .Ok () ∧ Took m s r ∧ ModelValid r ∧ r.environment = m.environment) ∨
      ∃ e, o = .Err e := by
  rcases h with ⟨ho, -, hv, hs⟩ | ⟨he, -⟩
  · refine .inl ⟨ho, hs, hv, ?_⟩
    rcases hs with ⟨-, rfl⟩ | ⟨-, h⟩
    · rfl
    · exact h.environment
  · exact .inr he

theorem record_travel_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (a b : deco_core.units.Meters) (t : deco_core.units.Minutes) (htop : t.val ≤ 2 ^ 50)
    (s : deco_core.model.Supply) (hs : SupplyValid s) :
    deco_core.dive.DecoModel.record_travel m a b t s ⦃ o r =>
      (o = .Ok () ∧ Took m (travelSegment a.val b.val t.val.toNat s) r ∧ ModelValid r ∧
        r.environment = m.environment) ∨ ∃ e, o = .Err e ⦄ := by
  unfold deco_core.dive.DecoModel.record_travel
  cases s with
  | Open g =>
    refine WP.spec_mono (record_transit_spec m hm a b t g hs htop) ?_
    rintro ⟨o, r⟩ h
    exact took_of h
  | Loop l =>
    refine WP.spec_mono (record_loop_transit_spec m hm a b t l hs htop) ?_
    rintro ⟨o, r⟩ h
    exact took_of h

theorem record_stay_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (t : deco_core.units.Minutes) (s : deco_core.model.Supply)
    (hs : SupplyValid s) :
    deco_core.dive.DecoModel.record_stay m d t s ⦃ o r =>
      (o = .Ok () ∧ Took m (staySegment d.val t.val.toNat s) r ∧ ModelValid r ∧
        r.environment = m.environment) ∨ ∃ e, o = .Err e ⦄ := by
  unfold deco_core.dive.DecoModel.record_stay
  cases s with
  | Open g =>
    refine WP.spec_mono (record_spec m hm d t g hs) ?_
    rintro ⟨o, r⟩ h
    exact took_of h
  | Loop l =>
    refine WP.spec_mono (record_loop_spec m hm d t l hs) ?_
    rintro ⟨o, r⟩ h
    exact took_of h

/-- `check_supply` passes only a supply that is `SupplyAllowed`. -/
theorem check_supply_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (e : deco_core.environment.Environment) (he : EnvironmentValid e)
    (s : deco_core.model.Supply) (hs : SupplyValid s) (deep shallow : deco_core.units.Meters)
    (h0 : 0 ≤ shallow.val) (h1 : 0 ≤ deep.val) :
    deco_core.dive.check_supply s deep shallow c e ⦃ r =>
      (r = .Ok () ∧ SupplyAllowed c e deep.val shallow.val s) ∨ ∃ x, r = .Err x ⦄ := by
  unfold deco_core.dive.check_supply
  cases s with
  | Open g =>
    simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice, bind_ok]
    have hval : (Array.to_slice (Array.make 1#usize [g])).val = [g] := by
      simp [Array.to_slice, Array.make]
    have hgs : ∀ x ∈ (Array.to_slice (Array.make 1#usize [g])).val, GasValid x := by
      rw [hval]
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hs
    step with usable_gas_spec c hc e he _ hgs deep shallow h0
      as ⟨r, hr⟩
    rw [hval] at hr
    have hbest : bestGas c e [g] deep.val shallow.val =
        if Usable c e deep.val shallow.val g then some g else none := by
      simp [bestGas, richer]
    unfold chooseFx at hr
    rw [hbest] at hr
    by_cases hu : Usable c e deep.val shallow.val g
    · rw [ite_eq_left hu] at hr
      subst hr
      simp only [core.result.Result.map,
        deco_core.dive.check_supply.closure.Insts.CoreOpsFunctionFnOnceTupleGasTuple.call_once,
        bind_ok, WP.spec_ok]
      exact .inl ⟨trivial, hu⟩
    · rw [ite_eq_right hu] at hr
      subst hr
      simp only [core.result.Result.map, WP.spec_ok]
      exact .inr ⟨_, rfl⟩
  | Loop l =>
    refine WP.spec_mono (check_loop_oxygen_spec c hc e he l hs deep h1) ?_
    rintro r (⟨hr, h, -⟩ | h)
    · exact .inl ⟨hr, h⟩
    · exact .inr h

/-- `Stay::supply_towards`. -/
theorem supply_towards_spec (a b : deco_core.dive.Stay) :
    deco_core.dive.Stay.supply_towards a b ⦃ s => s = onTheWay a b ⦄ := by
  unfold deco_core.dive.Stay.supply_towards onTheWay
  simp only [meters_gt_eq, bind_ok]
  by_cases h : a.depth.val < b.depth.val
  · simp only [h, decide_true, ite_true, WP.spec_ok]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]

/-- `Stay::time_to`. -/
theorem time_to_spec (c : deco_core.dive.DiveConfig) (hacc : ConfigAccepted c.ascent)
    (hrate : 0 < c.descent_rate.val) (a b : deco_core.dive.Stay) (ha0 : 0 ≤ a.depth.val)
    (ha1 : a.depth.val ≤ 2 ^ 31) (hb0 : 0 ≤ b.depth.val) (hb1 : b.depth.val ≤ 2 ^ 31) :
    deco_core.dive.Stay.time_to a b c ⦃ t =>
      t.val = travelTime c a b ∧ 0 ≤ t.val ∧ t.val ≤ 2 ^ 50 ⦄ := by
  unfold deco_core.dive.Stay.time_to travelTime
  simp only [meters_gt_eq, bind_ok]
  by_cases h : a.depth.val < b.depth.val
  · simp only [h, decide_true, ite_true]
    step with meters_sub_spec b.depth a.depth (by omega) (by omega) as ⟨x, hx⟩
    step with time_for_spec x c.descent_rate hrate (by omega) as ⟨t, ht⟩
    have := timeForFx_range x.val _ hrate (by omega)
    rw [← hx]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    step with meters_sub_spec a.depth b.depth (by omega) (by omega) as ⟨x, hx⟩
    step with time_for_spec x c.ascent.ascent_rate hacc.rate (by omega) as ⟨t, ht⟩
    have := timeForFx_range x.val _ hacc.rate (by omega)
    rw [← hx]
    omega

theorem meters_max_spec (x y : deco_core.units.Meters) :
    core.cmp.Ord.max.default deco_core.units.Meters.Insts.CoreCmpOrd x y ⦃ r =>
      r.val = max x.val y.val ⦄ := by
  simp only [core.cmp.Ord.max.default, deco_core.units.Meters.Insts.CoreCmpOrd.cmp, i64_cmp_eq,
    bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> omega

/-- `go_to`: one level, or an error. -/
theorem go_to_spec (c : deco_core.dive.DiveConfig) (hc : DiveAccepted c)
    (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (hw : m.environment.meters_per_bar.val ≤ 100000000) (a b : deco_core.dive.Stay)
    (ha0 : 0 ≤ a.depth.val) (ha1 : a.depth.val ≤ 2 ^ 31) (has : SupplyValid a.supply)
    (hbs : SupplyValid b.supply) :
    deco_core.dive.DecoModel.go_to m a b c ⦃ o r =>
      (o = .Ok b ∧ Moved c m a b r ∧ ModelValid r ∧ r.environment = m.environment) ∨
        ∃ e, o = .Err e ⦄ := by
  obtain ⟨hacc, hrate, hlim⟩ := hc
  have he := hm.environment
  unfold deco_core.dive.DecoModel.go_to deco_core.model.DecoModel.impl.environment
  simp only [nonnegative_eq, positive_eq, pressure_eq, bind_ok]
  by_cases hb0 : 0 ≤ b.depth.val
  swap
  · simp only [hb0, ite_false, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  by_cases hb1 : 0 < b.duration.val
  swap
  · simp only [hb0, hb1, ite_true, ite_false, result_branch_ok, result_branch_err, bind_ok,
      planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hb0, hb1, ite_true, result_branch_ok, bind_ok]
  step with ambient_at_spec m.environment b.depth he hb0 as ⟨P, hP, hP0⟩
  by_cases hpr : 0 < P.val ∧ P.val ≤ 2 ^ 44
  swap
  · simp only [hpr, ite_false, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hpr, and_self, ite_true, result_branch_ok, bind_ok]
  have hb : Accepted m b.depth := by unfold Accepted; omega
  have hb2 := accepted_depth _ _ _ he.surface_pos hb0 he.water_pos hw hb.2
  step with supply_towards_spec a b as ⟨s, hs⟩
  have hsv : SupplyValid s := by rw [hs]; unfold onTheWay; split_ifs <;> assumption
  step with time_to_spec c hacc hrate a b ha0 ha1 hb0 hb2 as ⟨t, ht, ht0, ht1⟩
  have hlimits : deco_core.plan.AscentConfig.at_levels c.ascent c.max_ppo2 = ok (limitsOf c) := rfl
  rw [hlimits, bind_ok]
  step with meters_max_spec a.depth b.depth as ⟨deep, hdeep⟩
  step with meters_min_spec a.depth b.depth as ⟨shallow, hshallow⟩
  step with check_supply_spec (limitsOf c) hlim.valid m.environment he s hsv deep shallow
    (by omega) (by omega) as ⟨r1, hr1⟩
  rcases hr1 with ⟨hr1, hallow⟩ | ⟨x, hr1⟩
  swap
  · simp only [hr1, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr1, result_branch_ok, bind_ok]
  step with check_supply_spec (limitsOf c) hlim.valid m.environment he b.supply hbs b.depth
    b.depth hb0 hb0 as ⟨r2, hr2⟩
  rcases hr2 with ⟨hr2, hallow2⟩ | ⟨x, hr2⟩
  swap
  · simp only [hr2, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hr2, result_branch_ok, bind_ok]
  step with minutes_gt_spec t b.duration as ⟨late, hlate⟩
  by_cases hfit : t.val ≤ b.duration.val
  swap
  · rw [hlate, decide_eq_true (by omega : b.duration.val < t.val)]
    simp only [ite_true, core.convert.Into.Blanket.into,
      deco_core.error.PlanError.Insts.CoreConvertFromError.from, bind_ok, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  rw [hlate, decide_eq_false (by omega : ¬ b.duration.val < t.val)]
  simp only [Bool.false_eq_true, ite_false]
  step with record_travel_spec m hm a.depth b.depth t ht1 s hsv as ⟨o1, m1, h1⟩
  rcases h1 with ⟨ho1, htook, hm1, he1⟩ | ⟨x, ho1⟩
  swap
  · simp only [ho1, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [ho1, result_branch_ok, bind_ok]
  step with ceiling_depth_spec m1 hm1 as ⟨ceil, hceil⟩
  simp only [meters_gt_eq, bind_ok]
  by_cases hdeepest : b.depth.val < ceil.val
  · simp only [hdeepest, decide_true, ite_true, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [hdeepest, decide_false, Bool.false_eq_true, ite_false]
  step with minutes_le_spec t b.duration as ⟨fits, hfits⟩
  simp only [hfits, hfit, decide_true, massert, ite_true, bind_ok]
  have hbmax : b.duration.val < 2 ^ 63 := by scalar_tac
  step with minutes_sub_spec b.duration t (by omega) (by omega) as ⟨rest, hrest⟩
  step with record_stay_spec m1 hm1 b.depth rest b.supply hbs as ⟨o2, m2, h2⟩
  rcases h2 with ⟨ho2, hstay, hm2, he2⟩ | ⟨x, ho2⟩
  swap
  · simp only [ho2, result_branch_err, bind_ok, planner_error_from, WP.spec_ok]
    exact .inr ⟨_, rfl⟩
  simp only [ho2, result_branch_ok, bind_ok, WP.spec_ok]
  refine .inl ⟨rfl, ⟨hb0, hb1, hb, ?_, hallow2, by rw [← ht]; exact hfit, m1,
    ?_, by rw [← hceil]; exact not_lt.mp hdeepest, ?_⟩, hm2,
    he2.trans he1⟩
  · rw [← hs, ← hdeep, ← hshallow]; exact hallow
  · rw [← hs, ← ht]; exact htook
  · rw [← ht, ← hrest]; exact hstay

/-- `go_to_spec`, with the call itself, which `Dived` keeps. -/
theorem go_to_level_spec (c : deco_core.dive.DiveConfig) (hc : DiveAccepted c)
    (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (hw : m.environment.meters_per_bar.val ≤ 100000000) (a b : deco_core.dive.Stay)
    (ha0 : 0 ≤ a.depth.val) (ha1 : a.depth.val ≤ 2 ^ 31) (has : SupplyValid a.supply)
    (hbs : SupplyValid b.supply) :
    deco_core.dive.DecoModel.go_to m a b c ⦃ o r =>
      (o = .Ok b ∧ deco_core.dive.DecoModel.go_to m a b c = ok (.Ok b, r) ∧ Moved c m a b r ∧
        ModelValid r ∧ r.environment = m.environment) ∨ ∃ e, o = .Err e ⦄ := by
  obtain ⟨⟨o, r⟩, heq, h⟩ := WP.spec_imp_exists (go_to_spec c hc m hm hw a b ha0 ha1 has hbs)
  rw [heq]
  refine (WP.spec_ok _).mpr ?_
  rcases h with ⟨ho, h⟩ | h
  · subst ho
    exact .inl ⟨rfl, rfl, h⟩
  · exact .inr h

/-! ### The levels in order -/

/-- `Stay::open` and `Stay::on_loop`. -/
def openStay (l : deco_core.dive.Level) : deco_core.dive.Stay :=
  { depth := l.depth, duration := l.duration, supply := .Open l.gas }

def loopStay (l : deco_core.dive.LoopLevel) : deco_core.dive.Stay :=
  { depth := l.depth, duration := l.duration, supply := .Loop l.ccr }

/-- `Stay::before`: the diver at the surface, about to go down to the first level. -/
def surfaceBefore (first : deco_core.dive.Stay) : deco_core.dive.Stay :=
  { first with depth := deco_core.units.Meters.ZERO, duration := deco_core.units.Minutes.ZERO }

/-- The levels' times together. -/
def bottomTime (levels : List deco_core.dive.Stay) : ℤ :=
  (levels.map fun s => s.duration.val).sum

theorem Dived.time {c : deco_core.dive.DiveConfig} {m r : deco_core.model.DecoModel}
    {a last : deco_core.dive.Stay} {levels : List deco_core.dive.Stay}
    (h : Dived c m a levels r last) : 0 ≤ bottomTime levels := by
  induction h with
  | arrived => simp [bottomTime]
  | level _ hmove _ ih =>
    have := hmove.2.1
    simp only [bottomTime, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- Where the diver is on the way through the levels: at `at_`, `total` milliseconds in,
with `rest` still to come. -/
structure Underway (c : deco_core.dive.DiveConfig) (m : deco_core.model.DecoModel)
    (start : deco_core.dive.Stay) (levels rest : List deco_core.dive.Stay)
    (diver : deco_core.model.DecoModel) (at_ : deco_core.dive.Stay) (total : ℤ) : Prop where
  valid : ModelValid diver
  environment : diver.environment = m.environment
  below : 0 ≤ at_.depth.val
  shallow : at_.depth.val ≤ 2 ^ 31
  supply : SupplyValid at_.supply
  coming : ∀ s ∈ rest, SupplyValid s.supply
  time : 0 ≤ total
  started : 0 < total ∨ rest ≠ []
  dived : ∀ r last, Dived c diver at_ rest r last → Dived c m start levels r last ∧
    min (total + bottomTime rest) (2 ^ 63 - 1) = min (bottomTime levels) (2 ^ 63 - 1)

theorem accepted_same {m r : deco_core.model.DecoModel} (h : r.environment = m.environment)
    (d : deco_core.units.Meters) : Accepted r d ↔ Accepted m d := by
  unfold Accepted; rw [h]

theorem Underway.next {c : deco_core.dive.DiveConfig} {m diver r : deco_core.model.DecoModel}
    {start at_ s : deco_core.dive.Stay} {levels rest : List deco_core.dive.Stay} {total : ℤ}
    (h : Underway c m start levels (s :: rest) diver at_ total)
    (hgo : deco_core.dive.DecoModel.go_to diver at_ s c = ok (.Ok s, r))
    (hmove : Moved c diver at_ s r)
    (hr : ModelValid r) (he : r.environment = diver.environment)
    (hw : m.environment.meters_per_bar.val ≤ 100000000) :
    Underway c m start levels rest r s (min (total + s.duration.val) (2 ^ 63 - 1)) where
  valid := hr
  environment := he.trans h.environment
  below := hmove.1
  shallow := by
    have henv := h.environment ▸ h.valid.environment
    exact accepted_depth _ _ _ henv.surface_pos hmove.1 henv.water_pos hw
      ((accepted_same h.environment _).mp hmove.2.2.1).2
  supply := h.coming s (by simp)
  coming := fun x hx => h.coming x (by simp [hx])
  time := by have := hmove.2.1; have := h.time; omega
  started := by have := hmove.2.1; have := h.time; left; omega
  dived := fun r last hrest => by
    obtain ⟨h1, h2⟩ := h.dived r last (.level hgo hmove hrest)
    refine ⟨h1, ?_⟩
    have := hrest.time
    have hs := hmove.2.1
    have ht := h.time
    rw [← h2]
    have : bottomTime (s :: rest) = s.duration.val + bottomTime rest := by simp [bottomTime]
    omega

theorem Underway.start (c : deco_core.dive.DiveConfig) {m : deco_core.model.DecoModel}
    (hm : ModelValid m) (first : deco_core.dive.Stay) (rest : List deco_core.dive.Stay)
    (hs : ∀ s ∈ first :: rest, SupplyValid s.supply) (t : ℤ) (ht : t = 0) :
    Underway c m (surfaceBefore first) (first :: rest) (first :: rest) m (surfaceBefore first)
      t where
  valid := hm
  environment := rfl
  below := by simp [surfaceBefore, meters_zero]
  shallow := by simp [surfaceBefore, meters_zero]
  supply := hs first (by simp)
  coming := hs
  time := ht.ge
  started := .inr (by simp)
  dived := fun r last h => ⟨h, by rw [ht, zero_add]⟩

/-! ### The two calls -/

/-- A planned dive: the levels in order, and then the ascent `ascend` gives from the last,
with `surfaced` saying what it leaves. -/
def DivePlanned (c : deco_core.dive.DiveConfig) (m : deco_core.model.DecoModel)
    (levels : List deco_core.dive.Stay)
    (ascend : deco_core.model.DecoModel → deco_core.dive.Stay →
      deco_core.plan.AscentSummary → Prop)
    (surfaced : deco_core.model.DecoModel → deco_core.dive.Stay →
      deco_core.model.DecoModel → Prop)
    (s : deco_core.dive.DiveSummary) : Prop :=
  ∃ first diver last, levels.head? = some first ∧
    Dived c m (surfaceBefore first) levels diver last ∧ ascend diver last s.ascent ∧
    surfaced diver last s.after ∧
    s.bottom_time.val = min (bottomTime levels) (2 ^ 63 - 1) ∧
    s.run_time.val = min (s.bottom_time.val + s.ascent.time_to_surface.val) (2 ^ 63 - 1)

theorem summary_spec (t : deco_core.units.Minutes) (ht : 0 ≤ t.val)
    (a : deco_core.plan.AscentSummary) (after : deco_core.model.DecoModel) :
    deco_core.dive.DiveSummary.of t a after ⦃ s =>
      s.bottom_time = t ∧ s.ascent = a ∧ s.after = after ∧
        s.run_time.val = min (t.val + a.time_to_surface.val) (2 ^ 63 - 1) ⦄ := by
  have ha : -2 ^ 63 ≤ a.time_to_surface.val := by scalar_tac
  unfold deco_core.dive.DiveSummary.of
  have hadd : deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add t
      a.time_to_surface ⦃ r => r.val = min (t.val + a.time_to_surface.val) (2 ^ 63 - 1) ⦄ := by
    unfold deco_core.units.Minutes.Insts.CoreOpsArithAddMinutesMinutes.add
      core.num.I64.saturating_add rust_primitives.arithmetic.saturating_add_i64
    refine spec_ok_bind ?_
    refine WP.spec_ok _ |>.mpr ((i64_clamped _).trans ?_)
    omega
  step with hadd as ⟨r, hr⟩
  exact hr

theorem slice_first_eq {T : Type} (s : Slice T) :
    core.slice.Slice.first s ⦃ o => o = s.val.head? ⦄ := by
  unfold core.slice.Slice.first
  step with slice_is_empty_spec s as ⟨b, hb⟩
  cases hv : s.val with
  | nil => rw [hb, hv]; simp
  | cons x rest =>
    rw [hb, hv]
    simp [rust_primitives.slice.slice_index, Slice.index_usize, hv]

theorem dive_config_spec (c : deco_core.dive.DiveConfig) :
    deco_core.dive.DiveConfig.validate c ⦃ r =>
      (r = .Ok () ∧ DiveAccepted c) ∨ ((∃ e, r = .Err e) ∧ ¬ DiveAccepted c) ⦄ := by
  have hlimits : deco_core.plan.AscentConfig.at_levels c.ascent c.max_ppo2 = ok (limitsOf c) := rfl
  unfold deco_core.dive.DiveConfig.validate DiveAccepted
  step with validate_config_spec c.ascent as ⟨r, hr⟩
  rcases hr with ⟨hr, h1⟩ | ⟨⟨f, hr⟩, h1⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => h1 h.1⟩
  simp only [hr, result_branch_ok, bind_ok, positive_eq]
  by_cases h2 : 0 < c.descent_rate.val
  swap
  · simp only [h2, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, fun h => h.2.1.elim⟩
  simp only [h2, ite_true, result_branch_ok, bind_ok, hlimits]
  refine WP.spec_mono (validate_config_spec (limitsOf c)) ?_
  rintro r (⟨hr, h3⟩ | ⟨⟨f, hr⟩, h3⟩)
  · exact .inl ⟨hr, h1, trivial, h3⟩
  · exact .inr ⟨⟨_, hr⟩, fun h => h3 h.2.2⟩

/-- `DecoModel::plan_dive`. It never panics. A plan is the levels in order from the surface
and then the `plan_ascent` of the diver at the last of them. The model it returns is that
of the planner once it has surfaced. -/
theorem plan_dive_spec (m : deco_core.model.DecoModel) (hv : StartValid m)
    (levels : Slice deco_core.dive.Level) (hl : ∀ l ∈ levels.val, GasValid l.gas)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g)
    (c : deco_core.dive.DiveConfig) (out : Slice deco_core.plan.Stop) :
    deco_core.dive.DecoModel.plan_dive m levels gases c out ⦃ outcome out' =>
      (∃ s, outcome = .Ok s ∧ DiveAccepted c ∧
        DivePlanned c m (levels.val.map openStay)
          (fun diver last a => deco_core.plan.DecoModel.plan_ascent diver last.depth gases
            c.ascent out = ok (.Ok a, out'))
          (fun diver last after => ∃ p t q,
            deco_core.plan.DecoModel.ascent_planner diver last.depth gases c.ascent = ok (.Ok p) ∧
            Surfaces (fun p => deco_core.plan.AscentPlanner.step p gases) p t q ∧
            PlannerValid q ∧ after = q.probe) s) ∨
      ∃ e, outcome = .Err e ⦄ := by
  unfold deco_core.dive.DecoModel.plan_dive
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
  cases hlist : levels.val with
  | nil =>
    rw [hlist] at ho
    simp only [List.head?_nil] at ho
    subst ho
    exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
  | cons first rest =>
  rw [hlist] at ho
  simp only [List.head?_cons] at ho
  subst ho
  simp only [deco_core.dive.Stay.open, deco_core.dive.Stay.before, bind_ok]
  step with slice_iter_spec levels as ⟨it, hit⟩
  rw [hlist] at hl hit
  unfold deco_core.dive.DecoModel.plan_dive_loop
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => Underway c m (surfaceBefore (openStay first)) ((first :: rest).map openStay)
      ((ahead z.1).map openStay) z.2.1 z.2.2.1 z.2.2.2.val)
  · rintro ⟨it, diver, at_, total⟩ h
    simp only at h ⊢
    unfold deco_core.dive.DecoModel.plan_dive_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil, List.map_nil] at h
      have hpos : 0 < total.val := h.started.resolve_right (by simp)
      step with minutes_gt_spec total deco_core.units.Minutes.ZERO as ⟨b, hb⟩
      rw [minutes_zero, decide_eq_true hpos] at hb
      simp only [hb, massert, ite_true, bind_ok]
      have hstart : StartValid diver := ⟨h.environment ▸ hv.environment,
        h.environment ▸ hv.water, h.valid.low, h.valid.high, h.valid.reference⟩
      obtain ⟨r2, hr2, hp⟩ :=
        WP.spec_imp_exists (ascent_planner_spec diver at_.depth gases hg c.ascent hstart)
      rcases hp with ⟨p, rfl, hstarted, hvalid⟩ | ⟨e, rfl⟩
      swap
      · simp only [hr2, bind_ok, result_branch_err, result_from_residual]
        exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
      obtain ⟨⟨r3, out', q⟩, hrun, stops, res, -, hrep, hq, hsurf⟩ :=
        WP.spec_imp_exists (run_spec gases PlannerValid (fun p hp => by
          obtain ⟨⟨o, p'⟩, hstep, h⟩ := WP.spec_imp_exists (step_spec p hp gases hg)
          exact ⟨o, p', hstep, h.2.1⟩) p hvalid out)
      simp only [hr2, hrun, bind_ok, result_branch_ok, uncurry_apply_pair]
      cases res with
      | Err e =>
        obtain ⟨-, -, rfl⟩ := hrep
        simp only [result_branch_err, bind_ok, result_from_residual]
        exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
      | Ok t =>
      obtain ⟨-, -, a, rfl, -⟩ := hrep
      simp only [result_branch_ok, bind_ok, deco_core.plan.AscentPlanner.model]
      step with summary_spec total h.time a q.probe as ⟨s, h1, h2, h3, h4⟩
      obtain ⟨hd1, hd2⟩ := h.dived diver at_ (.arrived diver at_)
      refine .inl ⟨s, rfl, hc, openStay first, diver, at_, by simp, hd1, ?_,
        ⟨p, t, q, hr2, hsurf t rfl, hq, h3⟩, ?_, by rw [h1, h2]; exact h4⟩
      · rw [h2]
        unfold deco_core.plan.DecoModel.plan_ascent
        simp only [hr2, hrun, bind_ok, result_branch_ok, uncurry_apply_pair]
      · rw [h1, ← hd2]
        have : total.val < 2 ^ 63 := by scalar_tac
        simp only [bottomTime, List.map_nil, List.sum_nil]
        omega
    · subst ho
      rw [hcons, List.map_cons] at h
      simp only [deco_core.dive.Stay.open, bind_ok]
      step with go_to_level_spec c hc diver h.valid (h.environment ▸ hv.water) at_
        { depth := x.depth, duration := x.duration, supply := .Open x.gas } h.below
        h.shallow h.supply (h.coming (openStay x) (by simp))
        as ⟨o, diver1, hgo⟩
      rcases hgo with ⟨hgo, hcall, hmove, hd, hde⟩ | ⟨e, hgo⟩
      swap
      · simp only [hgo, result_branch_err, bind_ok, result_from_residual]
        exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
      have hdur : 0 < x.duration.val := hmove.2.1
      simp only [hgo, result_branch_ok, bind_ok]
      step with minutes_add_assign_spec total x.duration hdur.le as ⟨total1, ht1⟩
      refine ⟨?_, by rw [hcons]; simp⟩
      rw [ht1]
      exact h.next hcall hmove hd hde hv.water
  · simp only [hit]
    refine Underway.start c hm (openStay first) (rest.map openStay) ?_ _ minutes_zero
    intro s hs
    rw [← List.map_cons, List.mem_map] at hs
    obtain ⟨l, hl', rfl⟩ := hs
    exact hl l hl'

/-- `DecoModel::plan_loop_dive`: the same on a rebreather, with the `plan_loop_ascent` of
the loop at the last level. -/
theorem plan_loop_dive_spec (m : deco_core.model.DecoModel) (hv : StartValid m)
    (levels : Slice deco_core.dive.LoopLevel) (hl : ∀ l ∈ levels.val, LoopValid l.ccr)
    (c : deco_core.dive.DiveConfig) (out : Slice deco_core.plan.Stop) :
    deco_core.dive.DecoModel.plan_loop_dive m levels c out ⦃ outcome out' =>
      (∃ s, outcome = .Ok s ∧ DiveAccepted c ∧
        DivePlanned c m (levels.val.map loopStay)
          (fun diver last a => ∃ l, last.supply = .Loop l ∧
            deco_core.plan.DecoModel.plan_loop_ascent diver last.depth l c.ascent out =
              ok (.Ok a, out'))
          (fun diver last after => ∃ l p t q, last.supply = .Loop l ∧
            deco_core.plan.DecoModel.loop_ascent_planner diver last.depth l c.ascent =
              ok (.Ok p) ∧
            Surfaces deco_core.plan.LoopAscentPlanner.step p t q ∧
            PlannerValid q ∧ after = q.probe) s) ∨
      ∃ e, outcome = .Err e ⦄ := by
  unfold deco_core.dive.DecoModel.plan_loop_dive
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
  cases hlist : levels.val with
  | nil =>
    rw [hlist] at ho
    simp only [List.head?_nil] at ho
    subst ho
    exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
  | cons first rest =>
  rw [hlist] at ho
  simp only [List.head?_cons] at ho
  subst ho
  simp only [deco_core.dive.Stay.on_loop, deco_core.dive.Stay.before, bind_ok]
  step with slice_iter_spec levels as ⟨it, hit⟩
  rw [hlist] at hl hit
  unfold deco_core.dive.DecoModel.plan_loop_dive_loop
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => Underway c m (surfaceBefore (loopStay first)) ((first :: rest).map loopStay)
      ((ahead z.1).map loopStay) z.2.1 z.2.2.1 z.2.2.2.2.val ∧
      z.2.2.1.supply = .Loop z.2.2.2.1)
  · rintro ⟨it, diver, at_, l, total⟩ ⟨h, hsup⟩
    simp only at h hsup ⊢
    unfold deco_core.dive.DecoModel.plan_loop_dive_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil, List.map_nil] at h
      have hloop : LoopValid l := by have := h.supply; rwa [hsup] at this
      have hpos : 0 < total.val := h.started.resolve_right (by simp)
      step with minutes_gt_spec total deco_core.units.Minutes.ZERO as ⟨b, hb⟩
      rw [minutes_zero, decide_eq_true hpos] at hb
      simp only [hb, massert, ite_true, bind_ok]
      have hstart : StartValid diver := ⟨h.environment ▸ hv.environment,
        h.environment ▸ hv.water, h.valid.low, h.valid.high, h.valid.reference⟩
      obtain ⟨r2, hr2, hp⟩ :=
        WP.spec_imp_exists (loop_ascent_planner_spec diver at_.depth l hloop c.ascent hstart)
      rcases hp with ⟨p, rfl, hstarted, hvalid⟩ | ⟨e, rfl⟩
      swap
      · simp only [hr2, bind_ok, result_branch_err, result_from_residual]
        exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
      obtain ⟨⟨r3, out', q⟩, hrun, stops, res, -, hrep, hq, hsurf⟩ :=
        WP.spec_imp_exists (run_spec (Array.to_slice (Std.Array.empty deco_core.gas.Gas))
          PlannerValid (fun p hp => by
            obtain ⟨⟨o, p'⟩, hstep, h⟩ := WP.spec_imp_exists (loop_step_spec p hp)
            rw [← loop_step_eq] at hstep
            exact ⟨o, p', hstep, h.2.1⟩) p hvalid out)
      rw [loop_step_eq] at hsurf
      simp only [hr2, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hrun,
        bind_ok, result_branch_ok, uncurry_apply_pair]
      cases res with
      | Err e =>
        obtain ⟨-, -, rfl⟩ := hrep
        simp only [result_branch_err, bind_ok, result_from_residual]
        exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
      | Ok t =>
      obtain ⟨-, -, a, rfl, -⟩ := hrep
      simp only [result_branch_ok, bind_ok, deco_core.plan.LoopAscentPlanner.model,
        deco_core.plan.AscentPlanner.model]
      step with summary_spec total h.time a q.probe as ⟨s, h1, h2, h3, h4⟩
      obtain ⟨hd1, hd2⟩ := h.dived diver at_ (.arrived diver at_)
      refine .inl ⟨s, rfl, hc, loopStay first, diver, at_, by simp, hd1, ⟨l, hsup, ?_⟩,
        ⟨l, p, t, q, hsup, hr2, hsurf t rfl, hq, h3⟩, ?_, by rw [h1, h2]; exact h4⟩
      · rw [h2]
        unfold deco_core.plan.DecoModel.plan_loop_ascent
        simp only [hr2, core.array.Array.as_slice, rust_primitives.slice.array_as_slice, hrun,
          bind_ok, result_branch_ok, uncurry_apply_pair]
      · rw [h1, ← hd2]
        have : total.val < 2 ^ 63 := by scalar_tac
        simp only [bottomTime, List.map_nil, List.sum_nil]
        omega
    · subst ho
      rw [hcons, List.map_cons] at h
      simp only [deco_core.dive.Stay.on_loop, bind_ok]
      step with go_to_level_spec c hc diver h.valid (h.environment ▸ hv.water) at_
        { depth := x.depth, duration := x.duration, supply := .Loop x.ccr } h.below
        h.shallow h.supply (h.coming (loopStay x) (by simp))
        as ⟨o, diver1, hgo⟩
      rcases hgo with ⟨hgo, hcall, hmove, hd, hde⟩ | ⟨e, hgo⟩
      swap
      · simp only [hgo, result_branch_err, bind_ok, result_from_residual]
        exact (WP.spec_ok _).mpr (.inr ⟨_, rfl⟩)
      have hdur : 0 < x.duration.val := hmove.2.1
      simp only [hgo, result_branch_ok, bind_ok]
      step with minutes_add_assign_spec total x.duration hdur.le as ⟨total1, ht1⟩
      refine ⟨?_, by rw [hcons]; simp⟩
      rw [ht1]
      exact h.next hcall hmove hd hde hv.water
  · simp only [hit]
    refine ⟨Underway.start c hm (loopStay first) (rest.map loopStay) ?_ _ minutes_zero, trivial⟩
    intro s hs
    rw [← List.map_cons, List.mem_map] at hs
    obtain ⟨l, hl', rfl⟩ := hs
    exact hl l hl'

end DecoLink
