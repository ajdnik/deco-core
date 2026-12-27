import DecoModel.Verification.Route

/-!
# The planner's settings

`AscentConfig::validate` passes exactly when the settings are as `ConfigAccepted` says.
That is all the planner's theorems ask of them (`ConfigAccepted.valid`).
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

theorem check_rate_zones_spec (c : deco_core.plan.AscentConfig) :
    deco_core.plan.AscentConfig.check_rate_zones c ⦃ r =>
      (r = .Ok () ∧ ∀ z ∈ zonesOf c, 0 < z.depth.val ∧ 0 < z.rate.val) ∨
      ((∃ f, r = .Err (.InvalidInput f)) ∧
        ¬ ∀ z ∈ zonesOf c, 0 < z.depth.val ∧ 0 < z.rate.val) ⦄ := by
  unfold deco_core.plan.AscentConfig.check_rate_zones
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice, bind_ok]
  step with inherent_iter_spec as ⟨it, hit⟩
  unfold deco_core.plan.AscentConfig.check_rate_zones_loop
  have hlen : c.rate_zones.val.length = 3 := by
    simp
  have hz : zonesOf c = c.rate_zones.val.take c.rate_zone_count.val := by
    unfold zonesOf
    rcases le_total c.rate_zone_count.val 3 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => (∀ x ∈ zonesOf c, 0 < x.depth.val ∧ 0 < x.rate.val) ↔
      ∀ x ∈ (ahead z.1).take z.2.val, 0 < x.depth.val ∧ 0 < x.rate.val)
  · rintro ⟨it, left⟩ hinv
    simp only at hinv ⊢
    unfold deco_core.plan.AscentConfig.check_rate_zones_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil] at hinv
      exact (WP.spec_ok _).mpr (.inl ⟨rfl, hinv.mpr (by simp)⟩)
    subst ho
    simp only
    rw [hcons] at hinv
    have hstep : ∀ (l : Std.U8), l.val = left.val - 1 →
        (0 < left.val → 0 < x.depth.val ∧ 0 < x.rate.val) →
        ((∀ x ∈ zonesOf c, 0 < x.depth.val ∧ 0 < x.rate.val) ↔
          ∀ x ∈ (ahead it1).take l.val, 0 < x.depth.val ∧ 0 < x.rate.val) := by
      intro l hl hx
      rw [hinv, hl]
      cases hn : left.val with
      | zero => simp
      | succ n =>
        have := hx (by omega)
        simp only [List.take_succ_cons, List.forall_mem_cons, Nat.add_sub_cancel]
        exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩
    by_cases hleft : 0 < left.val
    · have h' : left > 0#u8 := by scalar_tac
      have hbad : ¬ (0 < x.depth.val ∧ 0 < x.rate.val) →
          ¬ ∀ x ∈ zonesOf c, 0 < x.depth.val ∧ 0 < x.rate.val := by
        intro h hall
        refine h (hinv.mp hall x ?_)
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : left.val ≠ 0)
        rw [hn]; simp
      simp only [h', ite_true, positive_eq, bind_ok]
      by_cases hd : 0 < x.depth.val
      · simp only [hd, ite_true, result_branch_ok, bind_ok]
        by_cases hr : 0 < x.rate.val
        · simp only [hr, ite_true, result_branch_ok, bind_ok]
          step with u8_saturating_sub_spec as ⟨l, hl⟩
          exact ⟨hstep l hl fun _ => ⟨hd, hr⟩, by rw [hcons]; simp⟩
        · simp only [hr, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
          exact .inr ⟨⟨_, rfl⟩, hbad (by tauto)⟩
      · simp only [hd, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
        exact .inr ⟨⟨_, rfl⟩, hbad (by tauto)⟩
    · have h' : ¬ left > 0#u8 := by scalar_tac
      simp only [h', ite_false]
      step with u8_saturating_sub_spec as ⟨l, hl⟩
      exact ⟨hstep l hl (by omega), by rw [hcons]; simp⟩
  · simp only
    rw [hit, hz]
    have hslice : c.rate_zones.to_slice.val = c.rate_zones.val := by
      simp
    rw [hslice]

theorem check_setpoint_changes_spec (c : deco_core.plan.AscentConfig) :
    deco_core.plan.AscentConfig.check_setpoint_changes c ⦃ r =>
      (r = .Ok () ∧ ∀ z ∈ setpointsOf c, 0 < z.depth.val ∧ 0 < z.setpoint.val ∧ z.setpoint.val ≤ 2 ^ 44) ∨
      ((∃ f, r = .Err (.InvalidInput f)) ∧
        ¬ ∀ z ∈ setpointsOf c, 0 < z.depth.val ∧ 0 < z.setpoint.val ∧ z.setpoint.val ≤ 2 ^ 44) ⦄ := by
  unfold deco_core.plan.AscentConfig.check_setpoint_changes
  simp only [core.array.Array.as_slice, rust_primitives.slice.array_as_slice, bind_ok]
  step with inherent_iter_spec as ⟨it, hit⟩
  unfold deco_core.plan.AscentConfig.check_setpoint_changes_loop
  have hlen : c.setpoint_changes.val.length = 3 := by
    simp
  have hz : setpointsOf c = c.setpoint_changes.val.take c.setpoint_change_count.val := by
    unfold setpointsOf
    rcases le_total c.setpoint_change_count.val 3 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => (∀ x ∈ setpointsOf c, 0 < x.depth.val ∧ 0 < x.setpoint.val ∧ x.setpoint.val ≤ 2 ^ 44) ↔
      ∀ x ∈ (ahead z.1).take z.2.val, 0 < x.depth.val ∧ 0 < x.setpoint.val ∧ x.setpoint.val ≤ 2 ^ 44)
  · rintro ⟨it, left⟩ hinv
    simp only at hinv ⊢
    unfold deco_core.plan.AscentConfig.check_setpoint_changes_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil] at hinv
      exact (WP.spec_ok _).mpr (.inl ⟨rfl, hinv.mpr (by simp)⟩)
    subst ho
    simp only
    rw [hcons] at hinv
    have hstep : ∀ (l : Std.U8), l.val = left.val - 1 →
        (0 < left.val → 0 < x.depth.val ∧ 0 < x.setpoint.val ∧ x.setpoint.val ≤ 2 ^ 44) →
        ((∀ x ∈ setpointsOf c, 0 < x.depth.val ∧ 0 < x.setpoint.val ∧ x.setpoint.val ≤ 2 ^ 44) ↔
          ∀ x ∈ (ahead it1).take l.val, 0 < x.depth.val ∧ 0 < x.setpoint.val ∧ x.setpoint.val ≤ 2 ^ 44) := by
      intro l hl hx
      rw [hinv, hl]
      cases hn : left.val with
      | zero => simp
      | succ n =>
        have := hx (by omega)
        simp only [List.take_succ_cons, List.forall_mem_cons, Nat.add_sub_cancel]
        exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩
    by_cases hleft : 0 < left.val
    · have h' : left > 0#u8 := by scalar_tac
      have hbad : ¬ (0 < x.depth.val ∧ 0 < x.setpoint.val ∧ x.setpoint.val ≤ 2 ^ 44) →
          ¬ ∀ x ∈ setpointsOf c, 0 < x.depth.val ∧ 0 < x.setpoint.val ∧ x.setpoint.val ≤ 2 ^ 44 := by
        intro h hall
        refine h (hinv.mp hall x ?_)
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : left.val ≠ 0)
        rw [hn]; simp
      simp only [h', ite_true, positive_eq, bind_ok]
      by_cases hd : 0 < x.depth.val
      · simp only [hd, ite_true, result_branch_ok, bind_ok]
        by_cases hr : 0 < x.setpoint.val ∧ x.setpoint.val ≤ 2 ^ 44
        · simp only [pressure_eq, hr, and_self, ite_true, result_branch_ok, bind_ok]
          step with u8_saturating_sub_spec as ⟨l, hl⟩
          exact ⟨hstep l hl fun _ => ⟨hd, hr⟩, by rw [hcons]; simp⟩
        · simp only [pressure_eq, hr, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
          exact .inr ⟨⟨_, rfl⟩, hbad (by tauto)⟩
      · simp only [hd, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
        exact .inr ⟨⟨_, rfl⟩, hbad (by tauto)⟩
    · have h' : ¬ left > 0#u8 := by scalar_tac
      simp only [h', ite_false]
      step with u8_saturating_sub_spec as ⟨l, hl⟩
      exact ⟨hstep l hl (by omega), by rw [hcons]; simp⟩
  · simp only
    rw [hit, hz]
    have hslice : c.setpoint_changes.to_slice.val = c.setpoint_changes.val := by
      simp
    rw [hslice]

/-- `stop_setting` accepts what is above zero and at most `MAX_STOP_DEPTH`, 8.5 km. -/
theorem stop_setting_eq (d : deco_core.units.Meters) (f : deco_core.error.Field) :
    deco_core.plan.stop_setting d f =
      ok (if 0 < d.val ∧ d.val ≤ 8500000000 then .Ok () else .Err (.InvalidInput f)) := by
  have hm0 : deco_core.units.Meters.ZERO.val = 0 := by simp [deco_core.units.Meters.ZERO]
  have htop : deco_core.plan.MAX_STOP_DEPTH ⦃ r => r.val = 8500000000 ⦄ := by
    have h1 : (8500#i64 : Std.I64).val = 8500 := by simp
    have h2 : (1000000#i64 : Std.I64).val = 1000000 := by simp
    unfold deco_core.plan.MAX_STOP_DEPTH deco_core.units.Meters.new
    step with i64_saturating_mul_spec 8500#i64 1000000#i64 (by rw [h1, h2]; norm_num)
      (by rw [h1, h2]; norm_num) as ⟨r, hr⟩
    rw [hr]; norm_num
  obtain ⟨top, ht, htv⟩ := WP.spec_imp_exists htop
  unfold deco_core.plan.stop_setting
  simp only [meters_gt_eq, meters_le_eq, ht, htv, hm0, bind_ok]
  by_cases h0 : 0 < d.val
  · by_cases h1 : d.val ≤ 8500000000
    · simp only [h0, h1, decide_true, ite_true, and_self]
    · simp only [h0, h1, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false,
        and_false]
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false, false_and]

/-- What `AscentConfig::validate` accepts. -/
structure ConfigAccepted (c : deco_core.plan.AscentConfig) : Prop where
  interval : 0 < c.stop_interval.val
  interval_max : c.stop_interval.val ≤ 8500000000
  rate : 0 < c.ascent_rate.val
  oxygen_pos : 0 < c.max_ppo2.val
  oxygen_max : c.max_ppo2.val ≤ 2 ^ 44
  last : 0 < c.last_stop.val
  last_max : c.last_stop.val ≤ 8500000000
  tolerance : 0 ≤ c.gas_switch_tolerance.val
  budget_pos : 0 < c.max_iterations.val
  budget : c.max_iterations.val ≤ 100000
  cap_pos : 0 < c.max_stop_minutes.val
  cap : c.max_stop_minutes.val ≤ 20160
  surfacing : ∀ r, c.surfacing_rate = some r → 0 < r.val
  zone_count : c.rate_zone_count.val ≤ 3
  breaks : c.break_on_minutes.val = 0 ↔ c.break_off_minutes.val = 0
  break_above : 0 < c.break_above_ppo2.val
  setpoint_count : c.setpoint_change_count.val ≤ 3
  setpoints : ∀ s ∈ setpointsOf c, 0 < s.depth.val ∧ 0 < s.setpoint.val ∧ s.setpoint.val ≤ 2 ^ 44
  zones : ∀ z ∈ zonesOf c, 0 < z.depth.val ∧ 0 < z.rate.val
  oxygen_min : 0 ≤ c.min_ppo2.val
  oxygen_order : c.min_ppo2.val ≤ c.max_ppo2.val
  switch : c.gas_switch_minutes.val ≤ c.max_stop_minutes.val

/-- Settings that `validate` accepts are all that the planner's theorems ask for. -/
theorem ConfigAccepted.valid {c : deco_core.plan.AscentConfig} (h : ConfigAccepted c) :
    ConfigValid c where
  interval := h.interval
  rate := h.rate
  last := h.last
  tolerance := h.tolerance
  oxygen_min := h.oxygen_min
  oxygen_order := h.oxygen_order
  oxygen_max := h.oxygen_max
  cap_pos := h.cap_pos
  cap := h.cap
  switch := h.switch
  surfacing := h.surfacing
  zones := fun z hz => (h.zones z hz).2
  setpoints := fun s hs => ⟨(h.setpoints s hs).1.le, (h.setpoints s hs).2⟩
  breaks := h.breaks

theorem validate_rest (c : deco_core.plan.AscentConfig) (h1 : 0 < c.stop_interval.val)
    (h1' : c.stop_interval.val ≤ 8500000000) (h4' : c.max_ppo2.val ≤ 2 ^ 44)
    (h5' : c.last_stop.val ≤ 8500000000)
    (h2 : 0 < c.ascent_rate.val) (h4 : 0 < c.max_ppo2.val) (h5 : 0 < c.last_stop.val)
    (h6 : 0 ≤ c.gas_switch_tolerance.val) (h7 : 0 < c.max_iterations.val)
    (h8 : c.max_iterations.val ≤ 100000) (h9 : 0 < c.max_stop_minutes.val)
    (h10 : c.max_stop_minutes.val ≤ 20160)
    (hsurf : ∀ r, c.surfacing_rate = some r → 0 < r.val) :
    (do
      let i5 ←
        core.Usize.Insts.CoreConvertFromU8.from
          c.rate_zone_count
      if i5 > deco_core.plan.MAX_RATE_ZONES
      then
        ok (core.result.Result.Err (deco_core.error.Error.InvalidInput
          deco_core.error.Field.AscentRateZone))
      else
        if (c.break_on_minutes = 0#u32) !=
          (c.break_off_minutes = 0#u32)
        then
          ok (core.result.Result.Err (deco_core.error.Error.InvalidInput
            deco_core.error.Field.OxygenBreak))
        else
          let i6 := c.break_above_ppo2
          let r5 ← deco_core.error.positive i6 deco_core.error.Field.OxygenBreak
          let cf5 ←
            core.result.Result.Insts.CoreOpsTry_traitTry.branch
              r5
          match cf5 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let i7 ←
              core.Usize.Insts.CoreConvertFromU8.from
                c.setpoint_change_count
            if i7 > deco_core.plan.MAX_SETPOINT_CHANGES
            then
              ok (core.result.Result.Err
                (deco_core.error.Error.InvalidInput
                deco_core.error.Field.SetpointChange))
            else
              let r6 ←
                deco_core.plan.AscentConfig.check_setpoint_changes c
              let cf6 ←
                core.result.Result.Insts.CoreOpsTry_traitTry.branch
                  r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let r7 ←
                  deco_core.plan.AscentConfig.check_rate_zones c
                let cf7 ←
                  core.result.Result.Insts.CoreOpsTry_traitTry.branch
                    r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _
                  =>
                  let i8 := c.min_ppo2
                  let r8 ←
                    deco_core.error.nonnegative i8 deco_core.error.Field.MinPpo2
                  let cf8 ←
                    core.result.Result.Insts.CoreOpsTry_traitTry.branch
                      r8
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue
                    _ =>
                    let b ←
                      core.cmp.PartialOrd.gt.default
                        deco_core.units.Bar.Insts.CoreCmpPartialOrdBar
                        c.min_ppo2 c.max_ppo2
                    if b
                    then
                      ok (core.result.Result.Err
                        (deco_core.error.Error.InvalidInput
                        deco_core.error.Field.MinPpo2))
                    else
                      if c.gas_switch_minutes >
                        c.max_stop_minutes
                      then
                        ok (core.result.Result.Err
                          (deco_core.error.Error.InvalidInput
                          deco_core.error.Field.GasSwitchStop))
                      else
                        let b1 ←
                          core.cmp.PartialOrd.gt.default
                            deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters
                            c.stop_interval
                            deco_core.units.Meters.ZERO
                        massert b1
                        let b2 ←
                          core.cmp.PartialOrd.gt.default
                            deco_core.units.Meters.Insts.CoreCmpPartialOrdMeters
                            c.ascent_rate deco_core.units.Meters.ZERO
                        massert b2
                        massert (c.max_iterations > 0#u32)
                        ok (core.result.Result.Ok ())
                  | core.ops.control_flow.ControlFlow.Break
                    residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
                      Unit (core.convert.From.Blanket
                      deco_core.error.Error) residual
                | core.ops.control_flow.ControlFlow.Break
                  residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
                    Unit (core.convert.From.Blanket
                    deco_core.error.Error) residual
              | core.ops.control_flow.ControlFlow.Break
                residual =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
                  Unit (core.convert.From.Blanket deco_core.error.Error)
                  residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
              Unit (core.convert.From.Blanket deco_core.error.Error)
              residual : RustM (core.result.Result Unit deco_core.error.Error)) ⦃ r =>
      (r = .Ok () ∧ ConfigAccepted c) ∨
      ((∃ f, r = .Err (.InvalidInput f)) ∧ ¬ ConfigAccepted c) ⦄ := by
  have h3 : deco_core.plan.MAX_RATE_ZONES.val = 3 := by simp [deco_core.plan.MAX_RATE_ZONES]
  have h3' : deco_core.plan.MAX_SETPOINT_CHANGES.val = 3 := by
    simp [deco_core.plan.MAX_SETPOINT_CHANGES]
  have hm0 : deco_core.units.Meters.ZERO.val = 0 := by simp [deco_core.units.Meters.ZERO]
  have bad : ∀ (f : deco_core.error.Field), ¬ ConfigAccepted c →
      (((.Err (.InvalidInput f) : core.result.Result Unit deco_core.error.Error) = .Ok () ∧
        ConfigAccepted c) ∨ ((∃ g, (.Err (.InvalidInput f) :
          core.result.Result Unit deco_core.error.Error) = .Err (.InvalidInput g)) ∧
        ¬ ConfigAccepted c)) := fun f h => .inr ⟨⟨f, rfl⟩, h⟩
  simp only [positive_eq, nonnegative_eq, bind_ok]
  step with usize_from_u8_spec as ⟨n, hn⟩
  split
  · next h => exact (WP.spec_ok _).mpr (bad _ fun a => by have := a.zone_count; scalar_tac)
  next hz =>
  split
  · next h =>
    refine (WP.spec_ok _).mpr (bad _ fun a => ?_)
    have := a.breaks
    simp only [bne_iff_ne, ne_eq, decide_eq_decide] at h
    exact h (by constructor <;> intro h <;> scalar_tac)
  next hb =>
  have hb' : c.break_on_minutes.val = 0 ↔ c.break_off_minutes.val = 0 := by
    simp only [bne_iff_ne, ne_eq, decide_eq_decide, not_not] at hb
    constructor <;> intro h <;> scalar_tac
  by_cases ha : 0 < c.break_above_ppo2.val
  swap
  · simp only [ha, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact bad _ fun a => ha a.break_above
  simp only [ha, ite_true, result_branch_ok, bind_ok]
  step with usize_from_u8_spec as ⟨k, hk⟩
  split
  · next h => exact (WP.spec_ok _).mpr (bad _ fun a => by have := a.setpoint_count; scalar_tac)
  next hc =>
  step with check_setpoint_changes_spec as ⟨r, hr⟩
  rcases hr with ⟨hr, hsp⟩ | ⟨⟨f, hr⟩, hsp⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact bad _ fun a => hsp a.setpoints
  simp only [hr, result_branch_ok, bind_ok]
  step with check_rate_zones_spec as ⟨r, hr⟩
  rcases hr with ⟨hr, hzs⟩ | ⟨⟨f, hr⟩, hzs⟩
  swap
  · simp only [hr, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact bad _ fun a => hzs a.zones
  simp only [hr, result_branch_ok, bind_ok]
  by_cases hmin : 0 ≤ c.min_ppo2.val
  swap
  · simp only [hmin, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact bad _ fun a => hmin a.oxygen_min
  simp only [hmin, ite_true, result_branch_ok, bind_ok]
  step as ⟨b, hb1⟩
  split
  · next h =>
    refine (WP.spec_ok _).mpr (bad _ fun a => ?_)
    have := a.oxygen_order
    simp_all; omega
  next hord =>
  have hord' : c.min_ppo2.val ≤ c.max_ppo2.val := by simp_all
  split
  · next h => exact (WP.spec_ok _).mpr (bad _ fun a => by have := a.switch; scalar_tac)
  next hsw =>
  have e3 : c.max_iterations > 0#u32 := by scalar_tac
  simp only [meters_gt_eq, hm0, gt_iff_lt, h1, h2, decide_true, massert, ite_true, bind_ok]
  simp only [gt_iff_lt] at e3
  simp only [e3, ite_true, bind_ok, WP.spec_ok]
  exact .inl ⟨trivial, ⟨h1, h1', h2, h4, h4', h5, h5', h6, h7, h8, h9, h10, hsurf, by scalar_tac, hb', ha,
    by scalar_tac, hsp, hzs, hmin, hord', by scalar_tac⟩⟩

/-- `AscentConfig::validate` passes exactly when the settings are as `ConfigAccepted`
says, and otherwise names a setting. -/
theorem validate_config_spec (c : deco_core.plan.AscentConfig) :
    deco_core.plan.AscentConfig.validate c ⦃ r =>
      (r = .Ok () ∧ ConfigAccepted c) ∨
      ((∃ f, r = .Err (.InvalidInput f)) ∧ ¬ ConfigAccepted c) ⦄ := by
  have h3 : deco_core.plan.MAX_RATE_ZONES.val = 3 := by simp [deco_core.plan.MAX_RATE_ZONES]
  have h3' : deco_core.plan.MAX_SETPOINT_CHANGES.val = 3 := by
    simp [deco_core.plan.MAX_SETPOINT_CHANGES]
  have hM : deco_core.plan.MAX_PLAN_ITERATIONS.val = 100000 := by
    simp [deco_core.plan.MAX_PLAN_ITERATIONS]
  have hS : deco_core.plan.MAX_STOP_MINUTES.val = 20160 := by
    simp [deco_core.plan.MAX_STOP_MINUTES]
  have bad : ∀ (f : deco_core.error.Field), ¬ ConfigAccepted c →
      (((.Err (.InvalidInput f) : core.result.Result Unit deco_core.error.Error) = .Ok () ∧
        ConfigAccepted c) ∨ ((∃ g, (.Err (.InvalidInput f) :
          core.result.Result Unit deco_core.error.Error) = .Err (.InvalidInput g)) ∧
        ¬ ConfigAccepted c)) := fun f h => .inr ⟨⟨f, rfl⟩, h⟩
  unfold deco_core.plan.AscentConfig.validate
  dsimp only
  by_cases h1b : 0 < c.stop_interval.val ∧ c.stop_interval.val ≤ 8500000000
  swap
  · rw [stop_setting_eq, ite_eq_right h1b, bind_ok, result_branch_err, bind_ok]
    simp only [result_from_residual, WP.spec_ok]
    exact bad _ fun a => h1b ⟨a.interval, a.interval_max⟩
  rw [stop_setting_eq, ite_eq_left h1b, bind_ok, result_branch_ok, bind_ok]
  obtain ⟨h1, h1'⟩ := h1b
  dsimp only
  by_cases h2 : 0 < c.ascent_rate.val
  swap
  · rw [positive_eq, ite_eq_right h2, bind_ok, result_branch_err, bind_ok]
    simp only [result_from_residual, WP.spec_ok]
    exact bad _ fun a => h2 a.rate
  rw [positive_eq, ite_eq_left h2, bind_ok, result_branch_ok, bind_ok]
  dsimp only
  by_cases h4b : 0 < c.max_ppo2.val ∧ c.max_ppo2.val ≤ 2 ^ 44
  swap
  · rw [pressure_eq, ite_eq_right h4b, bind_ok, result_branch_err, bind_ok]
    simp only [result_from_residual, WP.spec_ok]
    exact bad _ fun a => h4b ⟨a.oxygen_pos, a.oxygen_max⟩
  rw [pressure_eq, ite_eq_left h4b, bind_ok, result_branch_ok, bind_ok]
  obtain ⟨h4, h4'⟩ := h4b
  dsimp only
  by_cases h5b : 0 < c.last_stop.val ∧ c.last_stop.val ≤ 8500000000
  swap
  · rw [stop_setting_eq, ite_eq_right h5b, bind_ok, result_branch_err, bind_ok]
    simp only [result_from_residual, WP.spec_ok]
    exact bad _ fun a => h5b ⟨a.last, a.last_max⟩
  rw [stop_setting_eq, ite_eq_left h5b, bind_ok, result_branch_ok, bind_ok]
  obtain ⟨h5, h5'⟩ := h5b
  dsimp only
  by_cases h6 : 0 ≤ c.gas_switch_tolerance.val
  swap
  · rw [nonnegative_eq, ite_eq_right h6, bind_ok, result_branch_err, bind_ok]
    simp only [result_from_residual, WP.spec_ok]
    exact bad _ fun a => h6 a.tolerance
  rw [nonnegative_eq, ite_eq_left h6, bind_ok, result_branch_ok, bind_ok]
  dsimp only
  by_cases h7 : c.max_iterations = 0#u32
  · rw [ite_eq_left h7]
    exact (WP.spec_ok _).mpr (bad _ fun a => by have := a.budget_pos; scalar_tac)
  rw [ite_eq_right h7]
  by_cases h8 : c.max_iterations > deco_core.plan.MAX_PLAN_ITERATIONS
  · rw [ite_eq_left h8]
    exact (WP.spec_ok _).mpr (bad _ fun a => by have := a.budget; scalar_tac)
  rw [ite_eq_right h8]
  by_cases h9 : c.max_stop_minutes = 0#u32
  · rw [ite_eq_left h9]
    exact (WP.spec_ok _).mpr (bad _ fun a => by have := a.cap_pos; scalar_tac)
  rw [ite_eq_right h9]
  by_cases h10 : c.max_stop_minutes > deco_core.plan.MAX_STOP_MINUTES
  · rw [ite_eq_left h10]
    exact (WP.spec_ok _).mpr (bad _ fun a => by have := a.cap; scalar_tac)
  rw [ite_eq_right h10]
  have h7' : 0 < c.max_iterations.val := by scalar_tac
  have h8' : c.max_iterations.val ≤ 100000 := by scalar_tac
  have h9' : 0 < c.max_stop_minutes.val := by scalar_tac
  have h10' : c.max_stop_minutes.val ≤ 20160 := by scalar_tac
  have rest : (∀ r, c.surfacing_rate = some r → 0 < r.val) → _ := fun hsurf =>
    validate_rest c h1 h1' h4' h5' h2 h4 h5 h6 h7' h8' h9' h10' hsurf
  split
  · next hr => exact rest (by simp [hr])
  · next r hr =>
    by_cases hp : 0 < r.val
    swap
    · rw [positive_eq, ite_eq_right hp, bind_ok, result_branch_err, bind_ok]
      simp only [result_from_residual, WP.spec_ok]
      exact bad _ fun a => hp (a.surfacing r hr)
    rw [positive_eq, ite_eq_left hp, bind_ok, result_branch_ok, bind_ok]
    dsimp only
    exact rest (by intro r' h'; rw [hr] at h'; cases h'; exact hp)

end DecoLink
