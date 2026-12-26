import DecoModel.Verification.Stops

/-!
# The planner's settings and stop grid

What the planner looks up before a leg: the stop a ceiling asks for, the next stop
up, how long a distance takes, the ascent rate and the setpoint in force at a depth,
and where between two depths one of them changes.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### The stop grid -/

/-- `next_stop_depth`: the shallowest multiple of the interval at or below a ceiling. -/
def nextStopFx (ceiling interval : ℤ) : ℤ :=
  let c := max ceiling 0
  if c / interval * interval < c then min (c / interval * interval + interval) (2 ^ 63 - 1)
  else c / interval * interval

theorem grid_above (d i : ℤ) (hd : 0 ≤ d) (hi : 0 < i) :
    0 ≤ d / i * i ∧ d / i * i ≤ d ∧ d < d / i * i + i := by
  have h1 := Int.ediv_mul_le d hi.ne'
  have h2 := Int.lt_ediv_add_one_mul_self d hi
  have h3 := Int.ediv_nonneg hd hi.le
  exact ⟨mul_nonneg h3 hi.le, h1, by linarith⟩

theorem stop_depth_above_spec (d i : deco_core.units.Meters) (hd : 0 ≤ d.val) (hi : 0 < i.val) :
    deco_core.plan.stop_depth_above d i ⦃ r => r.val = d.val / i.val * i.val ⦄ := by
  have hd1 : d.val < 2 ^ 63 := by scalar_tac
  obtain ⟨h1, h2, h3⟩ := grid_above d.val i.val hd hi
  unfold deco_core.plan.stop_depth_above
  step with i64_checked_div_spec d i hd hi as ⟨o, q, ho, hq⟩
  step as ⟨n, hn⟩
  subst hn
  step with i64_saturating_mul_spec n i (by rw [hq]; omega) (by rw [hq]; omega) as ⟨r, hr⟩
  rw [hr, hq]

theorem next_stop_depth_spec (c i : deco_core.units.Meters) (hi : 0 < i.val) :
    deco_core.plan.next_stop_depth c i ⦃ r => r.val = nextStopFx c.val i.val ∧ 0 ≤ r.val ∧
      c.val ≤ r.val ⦄ := by
  have hc1 : c.val < 2 ^ 63 := by scalar_tac
  have hz : (0#i64 : Std.I64).val = 0 := by simp
  unfold deco_core.plan.next_stop_depth deco_core.units.Meters.non_negative nextStopFx
  step as ⟨c', hc'⟩
  simp only [meters_le_eq, meters_lt_eq, meters_ge_eq, meters_zero, bind_ok,
    show ¬ i.val ≤ 0 by omega, decide_false, Bool.false_eq_true, ite_false]
  step with stop_depth_above_spec c' i (by omega) hi as ⟨a, ha⟩
  obtain ⟨h1, h2, h3⟩ := grid_above c'.val i.val (by omega) hi
  rw [← hc', ← ha]
  rw [← ha] at h1 h2 h3
  by_cases h : a.val < c'.val
  · simp only [h, decide_true, ite_true]
    step with meters_add_spec a i hi.le as ⟨d, hd⟩
    have : c'.val ≤ d.val := by omega
    simp only [this, decide_true, massert, ite_true]
    exact spec_ok_bind ((WP.spec_ok _).mpr ⟨hd, by omega, by omega⟩)
  · have : c'.val ≤ a.val := by omega
    simp only [h, this, decide_false, decide_true, Bool.false_eq_true, ite_false, bind_ok, massert,
      ite_true]
    refine (WP.spec_ok _).mpr ?_
    exact ⟨rfl, by omega, by omega⟩

/-- `stop_at_or_below`: the stop a ceiling asks for, no shallower than the last one. -/
def stopFx (ceiling interval last : ℤ) : ℤ :=
  let stop := nextStopFx ceiling interval
  if 0 < stop ∧ stop < last then last else stop

/-- `next_target`: how far up a diver at `depth` may go. -/
def targetFx (ceiling interval last depth : ℤ) : ℤ := min (stopFx ceiling interval last) depth

/-- `next_up`: the next stop above `depth`. -/
def nextUpFx (interval last depth : ℤ) : ℤ := if depth ≤ last then 0 else max (depth - interval) 0

theorem stop_at_or_below_spec (c : deco_core.units.Meters) (cfg : deco_core.plan.AscentConfig)
    (hi : 0 < cfg.stop_interval.val) (hl : 0 < cfg.last_stop.val) :
    deco_core.plan.stop_at_or_below c cfg ⦃ r =>
      r.val = stopFx c.val cfg.stop_interval.val cfg.last_stop.val ∧ 0 ≤ r.val ∧ c.val ≤ r.val ⦄ := by
  unfold deco_core.plan.stop_at_or_below stopFx
  step with next_stop_depth_spec c cfg.stop_interval hi as ⟨s, hs, hs0, hs1⟩
  rw [← hs]
  simp only [meters_gt_eq, meters_lt_eq, meters_ge_eq, meters_zero, bind_ok]
  by_cases h1 : 0 < s.val
  · by_cases h2 : s.val < cfg.last_stop.val
    · simp only [h1, h2, hl.le, decide_true, ite_true, bind_ok, massert, and_self]
      exact (WP.spec_ok _).mpr ⟨rfl, hl.le, by omega⟩
    · simp only [h1, h2, hs0, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, massert, and_false]
      exact (WP.spec_ok _).mpr ⟨rfl, hs0, hs1⟩
  · simp only [h1, hs0, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
      bind_ok, massert, false_and]
    exact (WP.spec_ok _).mpr ⟨rfl, hs0, hs1⟩

theorem next_target_spec (c d : deco_core.units.Meters) (cfg : deco_core.plan.AscentConfig)
    (hi : 0 < cfg.stop_interval.val) (hl : 0 < cfg.last_stop.val) (hd : 0 ≤ d.val) :
    deco_core.plan.next_target c d cfg ⦃ r =>
      r.val = targetFx c.val cfg.stop_interval.val cfg.last_stop.val d.val ∧ 0 ≤ r.val ∧
        r.val ≤ d.val ⦄ := by
  unfold deco_core.plan.next_target targetFx
  step with stop_at_or_below_spec c cfg hi hl as ⟨s, hs, hs0, _hs1⟩
  step with meters_min_spec s d as ⟨t, ht⟩
  have h1 : t.val ≤ d.val := by omega
  have h2 : 0 ≤ t.val := by omega
  simp only [meters_le_eq, meters_ge_eq, meters_zero, bind_ok, h1, h2, decide_true, massert,
    ite_true]
  exact (WP.spec_ok _).mpr ⟨by rw [ht, hs], h2, h1⟩

theorem nextUpFx_range (i l d : ℤ) (hi : 0 < i) (hd : 0 < d) :
    0 ≤ nextUpFx i l d ∧ nextUpFx i l d < d := by
  unfold nextUpFx; split_ifs <;> omega

/-- `next_up`, below the surface: never an error. -/
theorem next_up_spec (d : deco_core.units.Meters) (cfg : deco_core.plan.AscentConfig)
    (hi : 0 < cfg.stop_interval.val) (hd : 0 < d.val) :
    deco_core.plan.next_up d cfg ⦃ r => ∃ u, r = .Ok u ∧
      u.val = nextUpFx cfg.stop_interval.val cfg.last_stop.val d.val ⦄ := by
  have hz : (0#i64 : Std.I64).val = 0 := by simp
  have hd1 : d.val < 2 ^ 63 := by scalar_tac
  have hi1 : cfg.stop_interval.val < 2 ^ 63 := by scalar_tac
  obtain ⟨h0, h1⟩ := nextUpFx_range cfg.stop_interval.val cfg.last_stop.val d.val hi hd
  have hup : (if decide (d.val ≤ cfg.last_stop.val) = true then ok deco_core.units.Meters.ZERO
      else do
        let m ← deco_core.units.Meters.Insts.CoreOpsArithSubMetersMeters.sub d cfg.stop_interval
        deco_core.units.Meters.non_negative m) ⦃ u =>
        u.val = nextUpFx cfg.stop_interval.val cfg.last_stop.val d.val ⦄ := by
    unfold nextUpFx deco_core.units.Meters.non_negative
    by_cases h : d.val ≤ cfg.last_stop.val
    · simp only [h, decide_true, ite_true, WP.spec_ok]; exact meters_zero
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      step with meters_sub_spec d cfg.stop_interval (by omega) (by omega) as ⟨m, hm⟩
      step as ⟨r, hr⟩
      omega
  unfold deco_core.plan.next_up
  simp only [meters_le_eq, bind_ok]
  step with hup as ⟨u, hu⟩
  simp only [meters_ge_eq, meters_zero, bind_ok, show ¬ d.val ≤ u.val by omega,
    show 0 ≤ u.val by omega, decide_true, decide_false, Bool.false_eq_true, ite_false, massert,
    ite_true]
  exact (WP.spec_ok _).mpr ⟨u, rfl, hu⟩

/-- Where the ceiling keeps a diver from leaving, there is a stop to hold: the next
stop up is above the ceiling. -/
theorem held_by_ceiling (c i l d : ℤ) (hi : 0 < i) (hl : 0 < l) (hd : 0 < d) (hd1 : d < 2 ^ 63)
    (h : targetFx c i l d = d) : nextUpFx i l d < c := by
  by_contra hc
  obtain ⟨h1, h2, h3⟩ := grid_above (max c 0) i (by omega) hi
  unfold targetFx stopFx nextStopFx at h
  unfold nextUpFx at hc
  simp only at h
  generalize max c 0 / i * i = a at h h1 h2 h3
  split_ifs at h hc <;> omega

/-! ### Travel times -/

/-- `time_for`: a distance at a rate a minute, in milliseconds, and never none for a
distance above zero. -/
def timeForFx (distance rate : ℤ) : ℤ :=
  if distance ≤ 0 then 0 else max ((distance * 60000 + rate / 2) / rate) 1

theorem timeForFx_range (d r : ℤ) (hr : 0 < r) (hd : d ≤ 2 ^ 34) :
    0 ≤ timeForFx d r ∧ timeForFx d r ≤ 2 ^ 50 ∧ (timeForFx d r = 0 ↔ d ≤ 0) := by
  unfold timeForFx
  split_ifs with h
  · omega
  have h1 : (d * 60000 + r / 2) / r ≤ d * 60000 + 1 := by
    apply Int.ediv_le_of_le_mul hr
    nlinarith [Int.ediv_mul_le r (show (2 : ℤ) ≠ 0 by norm_num)]
  omega

theorem time_for_spec (d r : deco_core.units.Meters) (hr : 0 < r.val) (hd : d.val ≤ 2 ^ 34) :
    deco_core.plan.time_for d r ⦃ t => t.val = timeForFx d.val r.val ⦄ := by
  have hr1 : r.val < 2 ^ 63 := by scalar_tac
  have hz := minutes_zero
  have h6 : (60000#i64 : Std.I64).val = 60000 := by simp
  have h1 : (1#i64 : Std.I64).val = 1 := by simp
  have h2 : (2#i64 : Std.I64).val = 2 := by simp
  unfold deco_core.plan.time_for timeForFx
  simp only [meters_le_eq, meters_zero, bind_ok]
  by_cases h : d.val ≤ 0
  · simp only [h, decide_true, ite_true, WP.spec_ok]; exact hz
  simp only [h, decide_false, Bool.false_eq_true, ite_false]
  step with i64_saturating_mul_spec d 60000#i64 (by rw [h6]; omega) (by rw [h6]; omega) as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = r.val / 2 := by
    rw [hi1, Int.tdiv_eq_ediv_of_nonneg hr.le]
  step with i64_saturating_add_spec i i1 (by omega) (by omega) as ⟨i2, hi2⟩
  step with i64_checked_div_spec i2 r (by omega) hr as ⟨o, q, ho, hq⟩
  step as ⟨m, hm⟩
  step as ⟨t, ht⟩
  rw [ht, hm, hq, hi2, hi, hi1']

/-! ### Settings -/

/-- The ascent rate zones in use. -/
def zonesOf (c : deco_core.plan.AscentConfig) : List deco_core.plan.RateZone :=
  c.rate_zones.val.take (min c.rate_zone_count.val 3)

/-- The setpoint changes in use. -/
def setpointsOf (c : deco_core.plan.AscentConfig) : List deco_core.plan.SetpointChange :=
  c.setpoint_changes.val.take (min c.setpoint_change_count.val 3)

/-- What `AscentConfig::validate` makes sure of, and one thing more: that the most
oxygen allowed is no more than 16 bar, the highest pressure the model accepts. -/
structure ConfigValid (c : deco_core.plan.AscentConfig) : Prop where
  interval : 0 < c.stop_interval.val
  rate : 0 < c.ascent_rate.val
  last : 0 < c.last_stop.val
  tolerance : 0 ≤ c.gas_switch_tolerance.val
  oxygen_min : 0 ≤ c.min_ppo2.val
  oxygen_order : c.min_ppo2.val ≤ c.max_ppo2.val
  oxygen_max : c.max_ppo2.val ≤ 2 ^ 44
  cap_pos : 0 < c.max_stop_minutes.val
  cap : c.max_stop_minutes.val ≤ 20160
  switch : c.gas_switch_minutes.val ≤ c.max_stop_minutes.val
  surfacing : ∀ r, c.surfacing_rate = some r → 0 < r.val
  zones : ∀ z ∈ zonesOf c, 0 < z.rate.val
  setpoints : ∀ s ∈ setpointsOf c, 0 ≤ s.depth.val ∧ 0 < s.setpoint.val ∧ s.setpoint.val ≤ 2 ^ 44
  breaks : c.break_on_minutes.val = 0 ↔ c.break_off_minutes.val = 0

theorem zones_spec (c : deco_core.plan.AscentConfig) :
    deco_core.plan.AscentConfig.zones c ⦃ r => r.val = zonesOf c ⦄ := by
  have h3 : deco_core.plan.MAX_RATE_ZONES.val = 3 := by simp [deco_core.plan.MAX_RATE_ZONES]
  unfold deco_core.plan.AscentConfig.zones
  step with usize_from_u8_spec as ⟨i, hi⟩
  step with usize_min_spec as ⟨n, hn⟩
  rw [hi, h3] at hn
  refine WP.spec_mono (in_use_spec c.rate_zones n (by omega)) fun r hr => ?_
  rw [hr, hn]; rfl

theorem setpoints_spec (c : deco_core.plan.AscentConfig) :
    deco_core.plan.AscentConfig.setpoints c ⦃ r => r.val = setpointsOf c ⦄ := by
  have h3 : deco_core.plan.MAX_SETPOINT_CHANGES.val = 3 := by
    simp [deco_core.plan.MAX_SETPOINT_CHANGES]
  unfold deco_core.plan.AscentConfig.setpoints
  step with usize_from_u8_spec as ⟨i, hi⟩
  step with usize_min_spec as ⟨n, hn⟩
  rw [hi, h3] at hn
  refine WP.spec_mono (in_use_spec c.setpoint_changes n (by omega)) fun r hr => ?_
  rw [hr, hn]; rfl

/-! ### What is in force at a depth -/

/-- One entry of a list of values, each in force from a depth up: it takes over where it
reaches down to `depth` and starts shallower than the one held so far. -/
def takeOver {α β : Type} (start : α → ℤ) (value : α → β) (depth : ℤ) (held : β × ℤ) (x : α) :
    β × ℤ :=
  if depth ≤ start x ∧ start x < held.2 then (value x, start x) else held

/-- The value in force at `depth`: that of the entry that starts the least far below it,
or `base` where none does. -/
def inForce {α β : Type} (start : α → ℤ) (value : α → β) (depth : ℤ) (l : List α) (base : β) : β :=
  (l.foldl (takeOver start value depth) (base, 2 ^ 63 - 1)).1

theorem takeOver_spec {α β : Type} (start : α → ℤ) (value : α → β) (depth : ℤ) (l : List α) :
    ∀ held : β × ℤ, let r := l.foldl (takeOver start value depth) held
      r.2 ≤ held.2 ∧ (∀ x ∈ l, depth ≤ start x → r.2 ≤ start x) ∧
        (r = held ∨ ∃ x ∈ l, depth ≤ start x ∧ r = (value x, start x)) := by
  induction l with
  | nil => intro held; simp
  | cons x l ih =>
    intro held
    obtain ⟨h1, h2, h3⟩ := ih (takeOver start value depth held x)
    have hx : (takeOver start value depth held x).2 ≤ held.2 ∧
        (depth ≤ start x → (takeOver start value depth held x).2 ≤ start x) ∧
        (takeOver start value depth held x = held ∨
          depth ≤ start x ∧ takeOver start value depth held x = (value x, start x)) := by
      unfold takeOver
      split_ifs with h
      · exact ⟨h.2.le, fun _ => le_rfl, .inr ⟨h.1, rfl⟩⟩
      · exact ⟨le_rfl, fun hd => by simp only [not_and, not_lt] at h; exact h hd, .inl rfl⟩
    simp only [List.foldl_cons]
    refine ⟨h1.trans hx.1, ?_, ?_⟩
    · intro y hy hd
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1.trans (hx.2.1 hd)
      · exact h2 y hy hd
    · rcases h3 with h3 | ⟨y, hy, hd, h3⟩
      · rcases hx.2.2 with h | ⟨hd, h⟩
        · exact .inl (h3.trans h)
        · exact .inr ⟨x, by simp, hd, h3.trans h⟩
      · exact .inr ⟨y, by simp [hy], hd, h3⟩

/-- What `inForce` picks: `base`, or the value of an entry that reaches down to `depth`
such that no other one that does starts shallower. -/
theorem inForce_shallowest {α β : Type} (start : α → ℤ) (value : α → β) (depth : ℤ) (l : List α)
    (base : β) : inForce start value depth l base = base ∨
      ∃ x ∈ l, depth ≤ start x ∧ inForce start value depth l base = value x ∧
        ∀ y ∈ l, depth ≤ start y → start x ≤ start y := by
  obtain ⟨-, h2, h3⟩ := takeOver_spec start value depth l (base, 2 ^ 63 - 1)
  unfold inForce
  rcases h3 with h | ⟨x, hx, hd, h⟩
  · exact .inl (by rw [h])
  · refine .inr ⟨x, hx, hd, by rw [h], fun y hy hy' => ?_⟩
    have := h2 y hy hy'
    rwa [h] at this

/-- `AscentConfig::ascent_rate_at`: the surfacing rate from the last stop up, or else that
of the zone the depth is in. -/
def rateAt (c : deco_core.plan.AscentConfig) (depth : ℤ) : deco_core.units.Meters :=
  match c.surfacing_rate with
  | some r => if depth ≤ c.last_stop.val then r else
      inForce (fun z : deco_core.plan.RateZone => nextStopFx z.depth.val c.stop_interval.val)
        (·.rate) depth (zonesOf c) c.ascent_rate
  | none => inForce (fun z : deco_core.plan.RateZone => nextStopFx z.depth.val c.stop_interval.val)
        (·.rate) depth (zonesOf c) c.ascent_rate

/-- The depth a setpoint change starts at: the stop at or above the one asked for. -/
def changeDepth (c : deco_core.plan.AscentConfig) (s : deco_core.plan.SetpointChange) : ℤ :=
  s.depth.val / c.stop_interval.val * c.stop_interval.val

/-- `AscentConfig::setpoint_at`. -/
def setpointAt (c : deco_core.plan.AscentConfig) (depth : ℤ) (deep : deco_core.units.Bar) :
    deco_core.units.Bar :=
  inForce (changeDepth c) (·.setpoint) depth (setpointsOf c) deep

theorem rate_loop_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (d : deco_core.units.Meters) (it : core.slice.iter.Iter deco_core.plan.RateZone)
    (h : ahead it = zonesOf c) :
    deco_core.plan.AscentConfig.ascent_rate_at_loop it c.stop_interval d c.ascent_rate
      core.num.I64.MAX ⦃ r => r = inForce (fun z : deco_core.plan.RateZone =>
        nextStopFx z.depth.val c.stop_interval.val) (·.rate) d.val (zonesOf c) c.ascent_rate ⦄ := by
  unfold deco_core.plan.AscentConfig.ascent_rate_at_loop
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => inForce (fun z : deco_core.plan.RateZone =>
        nextStopFx z.depth.val c.stop_interval.val) (·.rate) d.val (zonesOf c) c.ascent_rate =
      ((ahead z.1).foldl (takeOver (fun z : deco_core.plan.RateZone =>
        nextStopFx z.depth.val c.stop_interval.val) (·.rate) d.val) (z.2.1, z.2.2.val)).1)
  · rintro ⟨it, rate, shallowest⟩ hinv
    simp only at hinv ⊢
    unfold deco_core.plan.AscentConfig.ascent_rate_at_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil] at hinv
      exact (WP.spec_ok _).mpr hinv.symm
    subst ho
    simp only
    rw [hcons, List.foldl_cons] at hinv
    have hshort : (ahead it1).length < (ahead it).length := by rw [hcons]; simp
    step with next_stop_depth_spec x.depth c.stop_interval hc.interval as ⟨f, hf, _hf0, _hf1⟩
    simp only [meters_le_eq, meters_lt_eq, bind_ok]
    unfold takeOver at hinv
    simp only [← hf] at hinv
    by_cases h1 : d.val ≤ f.val
    · by_cases h2 : f.val < shallowest.val
      · simp only [h1, h2, decide_true, ite_true, and_self] at hinv ⊢
        exact (WP.spec_ok _).mpr ⟨hinv, hshort⟩
      · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
          and_false] at hinv ⊢
        exact (WP.spec_ok _).mpr ⟨hinv, hshort⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false, false_and] at hinv ⊢
      exact (WP.spec_ok _).mpr ⟨hinv, hshort⟩
  · simp only [h, i64_max_val]; rfl

theorem ascent_rate_at_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (d : deco_core.units.Meters) :
    deco_core.plan.AscentConfig.ascent_rate_at c d ⦃ r => r = rateAt c d.val ⦄ := by
  unfold deco_core.plan.AscentConfig.ascent_rate_at rateAt
  step with zones_spec as ⟨s, hs⟩
  step with slice_iter_spec as ⟨it, hit⟩
  step with rate_loop_spec c hc d it (by rw [hit, hs]) as ⟨r, hr⟩
  cases hsurf : c.surfacing_rate with
  | none => simp only [WP.spec_ok]; exact hr
  | some v =>
    simp only [meters_le_eq, bind_ok]
    by_cases h : d.val ≤ c.last_stop.val
    · simp only [h, decide_true, ite_true, WP.spec_ok]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]; exact hr

theorem rateAt_pos (c : deco_core.plan.AscentConfig) (hc : ConfigValid c) (d : ℤ) :
    0 < (rateAt c d).val := by
  have hzone : 0 < (inForce (fun z : deco_core.plan.RateZone =>
      nextStopFx z.depth.val c.stop_interval.val) (·.rate) d (zonesOf c) c.ascent_rate).val := by
    rcases inForce_shallowest (fun z : deco_core.plan.RateZone =>
      nextStopFx z.depth.val c.stop_interval.val) (·.rate) d (zonesOf c) c.ascent_rate with
      h | ⟨x, hx, -, h, -⟩
    · rw [h]; exact hc.rate
    · rw [h]; exact hc.zones x hx
  unfold rateAt
  split
  · next r hr => split_ifs; exacts [hc.surfacing r hr, hzone]
  · exact hzone

theorem setpoint_loop_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (d : deco_core.units.Meters) (deep : deco_core.units.Bar)
    (it : core.slice.iter.Iter deco_core.plan.SetpointChange) (h : ahead it = setpointsOf c) :
    deco_core.plan.AscentConfig.setpoint_at_loop it c d deep core.num.I64.MAX ⦃ r =>
      r = setpointAt c d.val deep ⦄ := by
  unfold deco_core.plan.AscentConfig.setpoint_at_loop
  apply loop.spec_decr_nat (fun z => (ahead z.1).length)
    (fun z => (∀ x ∈ ahead z.1, x ∈ setpointsOf c) ∧ setpointAt c d.val deep =
      ((ahead z.1).foldl (takeOver (changeDepth c) (·.setpoint) d.val) (z.2.1, z.2.2.val)).1)
  · rintro ⟨it, sp, shallowest⟩ ⟨hmem, hinv⟩
    simp only at hmem hinv ⊢
    unfold deco_core.plan.AscentConfig.setpoint_at_loop.body
    step with slice_next it as ⟨o, it1, ho⟩
    rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
    · subst ho
      rw [hnil] at hinv
      exact (WP.spec_ok _).mpr hinv.symm
    subst ho
    simp only
    rw [hcons] at hmem
    rw [hcons, List.foldl_cons] at hinv
    have hshort : (ahead it1).length < (ahead it).length := by rw [hcons]; simp
    have hrest : ∀ y ∈ ahead it1, y ∈ setpointsOf c := fun y hy => hmem y (by simp [hy])
    unfold deco_core.plan.AscentConfig.setpoint_change_depth
    step with stop_depth_above_spec x.depth c.stop_interval (hc.setpoints x (hmem x (by simp))).1
      hc.interval as ⟨f, hf⟩
    simp only [meters_le_eq, meters_lt_eq, bind_ok]
    have hf' : changeDepth c x = f.val := hf.symm
    unfold takeOver at hinv
    simp only [hf'] at hinv
    by_cases h1 : d.val ≤ f.val
    · by_cases h2 : f.val < shallowest.val
      · simp only [h1, h2, decide_true, ite_true, and_self] at hinv ⊢
        exact (WP.spec_ok _).mpr ⟨hrest, hinv, hshort⟩
      · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
          and_false] at hinv ⊢
        exact (WP.spec_ok _).mpr ⟨hrest, hinv, hshort⟩
    · simp only [h1, decide_false, Bool.false_eq_true, ite_false, false_and] at hinv ⊢
      exact (WP.spec_ok _).mpr ⟨hrest, hinv, hshort⟩
  · simp only [h, i64_max_val]; exact ⟨fun _ hx => hx, rfl⟩

theorem setpoint_at_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (d : deco_core.units.Meters) (deep : deco_core.units.Bar) :
    deco_core.plan.AscentConfig.setpoint_at c d deep ⦃ r => r = setpointAt c d.val deep ⦄ := by
  unfold deco_core.plan.AscentConfig.setpoint_at
  step with setpoints_spec as ⟨s, hs⟩
  step with slice_iter_spec as ⟨it, hit⟩
  exact setpoint_loop_spec c hc d deep it (by rw [hit, hs])

/-- The loop as it runs at a depth. -/
def loopAt (c : deco_core.plan.AscentConfig) (deep : deco_core.ccr.Rebreather) (depth : ℤ) :
    deco_core.ccr.Rebreather := { deep with setpoint := setpointAt c depth deep.setpoint }

theorem loopAt_valid (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (deep : deco_core.ccr.Rebreather) (h : LoopValid deep) (d : ℤ) : LoopValid (loopAt c deep d) := by
  have : 0 < (setpointAt c d deep.setpoint).val ∧ (setpointAt c d deep.setpoint).val ≤ 2 ^ 44 := by
    unfold setpointAt
    rcases inForce_shallowest (changeDepth c) (·.setpoint) d (setpointsOf c) deep.setpoint with
      h' | ⟨x, hx, -, h', -⟩
    · rw [h']; exact ⟨h.setpoint_pos, h.setpoint_max⟩
    · rw [h']; exact (hc.setpoints x hx).2
  exact ⟨this.1, this.2, h.diluent⟩

/-! ### Where a leg has to end -/

/-- The deepest of some depths, among those between `depth` and the end of the leg where
something changes. -/
noncomputable def lastBefore (changes : ℤ → Prop) (depth : ℤ) (l : List ℤ) (finish : ℤ) : ℤ :=
  open Classical in l.foldl (fun e b => if e < b ∧ b < depth ∧ changes b then b else e) finish

theorem lastBefore_cons (changes : ℤ → Prop) (depth x : ℤ) (l : List ℤ) (e : ℤ) :
    lastBefore changes depth (x :: l) e =
      lastBefore changes depth l (lastBefore changes depth [x] e) := rfl

theorem lastBefore_append (changes : ℤ → Prop) (depth : ℤ) (l l' : List ℤ) (e : ℤ) :
    lastBefore changes depth (l ++ l') e =
      lastBefore changes depth l' (lastBefore changes depth l e) := by
  unfold lastBefore; rw [List.foldl_append]

theorem lastBefore_takes {changes : ℤ → Prop} {depth x e : ℤ}
    (h : e < x ∧ x < depth ∧ changes x) : lastBefore changes depth [x] e = x := by
  classical
  unfold lastBefore; simp only [List.foldl_cons, List.foldl_nil]; exact ite_eq_left h

theorem lastBefore_skips {changes : ℤ → Prop} {depth x e : ℤ}
    (h : ¬ (e < x ∧ x < depth ∧ changes x)) : lastBefore changes depth [x] e = e := by
  classical
  unfold lastBefore; simp only [List.foldl_cons, List.foldl_nil]; exact ite_eq_right h

/-- The leg ends no deeper than it starts and no shallower than it could, and passes no
change on the way. -/
theorem lastBefore_spec (changes : ℤ → Prop) (depth : ℤ) (l : List ℤ) :
    ∀ finish, finish ≤ depth → finish ≤ lastBefore changes depth l finish ∧
      lastBefore changes depth l finish ≤ depth ∧
      (finish < depth → lastBefore changes depth l finish < depth) ∧
      ∀ b ∈ l, changes b → b < depth → b ≤ lastBefore changes depth l finish := by
  classical
  induction l with
  | nil => intro finish h; simp [lastBefore, h]
  | cons x l ih =>
    intro finish h
    have hstep : lastBefore changes depth (x :: l) finish = lastBefore changes depth l
        (if finish < x ∧ x < depth ∧ changes x then x else finish) := by
      unfold lastBefore; simp only [List.foldl_cons]
    rw [hstep]
    by_cases hx : finish < x ∧ x < depth ∧ changes x
    · rw [ite_eq_left hx]
      obtain ⟨h1, h2, h3, h4⟩ := ih x hx.2.1.le
      refine ⟨by omega, h2, fun _ => h3 hx.2.1, ?_⟩
      intro b hb hc hd
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h1
      · exact h4 b hb hc hd
    · rw [ite_eq_right hx]
      obtain ⟨h1, h2, h3, h4⟩ := ih finish h
      refine ⟨h1, h2, h3, ?_⟩
      intro b hb hc hd
      rcases List.mem_cons.mp hb with rfl | hb
      · have : ¬ finish < b := fun h' => hx ⟨h', hd, hc⟩
        omega
      · exact h4 b hb hc hd

/-- `rate_change_between`: the leg ends where the ascent rate changes. -/
noncomputable def rateEnd (c : deco_core.plan.AscentConfig) (depth finish : ℤ) : ℤ :=
  lastBefore (fun b => rateAt c b ≠ rateAt c depth) depth
    ((zonesOf c).map (fun z => nextStopFx z.depth.val c.stop_interval.val) ++ [c.last_stop.val])
    finish

theorem rate_change_at_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (b d e : deco_core.units.Meters) :
    deco_core.plan.rate_change_at b d e c ⦃ r => r.val =
      lastBefore (fun b => rateAt c b ≠ rateAt c d.val) d.val [b.val] e.val ⦄ := by
  unfold deco_core.plan.rate_change_at
  simp only [meters_gt_eq, meters_lt_eq, bind_ok]
  by_cases h1 : e.val < b.val
  · by_cases h2 : b.val < d.val
    · simp only [h1, h2, decide_true, ite_true, bind_ok]
      step with ascent_rate_at_spec c hc b as ⟨r1, hr1⟩
      step with ascent_rate_at_spec c hc d as ⟨r2, hr2⟩
      have hne : (r1.val ≠ r2.val) ↔ rateAt c b.val ≠ rateAt c d.val := by
        rw [← hr1, ← hr2]
        exact not_congr ⟨fun h => IScalar.eq_of_val_eq h, fun h => by rw [h]⟩
      simp only [meters_ne_eq, bind_ok]
      by_cases h3 : r1.val ≠ r2.val
      · simp only [h3, not_false_eq_true, ne_eq, decide_true, ite_true, WP.spec_ok]
        rw [lastBefore_takes ⟨h1, h2, hne.mp h3⟩]
      · simp only [h3, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok]
        rw [lastBefore_skips fun h => h3 (hne.mpr h.2.2)]
    · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false,
        bind_ok, WP.spec_ok]
      rw [lastBefore_skips fun h => h2 h.2.1]
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false, bind_ok, WP.spec_ok]
    rw [lastBefore_skips fun h => h1 h.1]

theorem rate_change_between_spec (c : deco_core.plan.AscentConfig) (hc : ConfigValid c)
    (d e : deco_core.units.Meters) (h : e.val ≤ d.val) :
    deco_core.plan.rate_change_between d e c ⦃ r => r.val = rateEnd c d.val e.val ⦄ := by
  unfold deco_core.plan.rate_change_between
  step with zones_spec as ⟨s, hs⟩
  step with slice_iter_spec as ⟨it, hit⟩
  rw [hs] at hit
  have hloop : deco_core.plan.rate_change_between_loop it d c e ⦃ c' e' => c' = c ∧
      e'.val = lastBefore (fun b => rateAt c b ≠ rateAt c d.val) d.val
        ((zonesOf c).map (fun z => nextStopFx z.depth.val c.stop_interval.val)) e.val ⦄ := by
    unfold deco_core.plan.rate_change_between_loop
    apply loop.spec_decr_nat (fun z => (ahead z.1).length)
      (fun z => lastBefore (fun b => rateAt c b ≠ rateAt c d.val) d.val
          ((zonesOf c).map (fun z => nextStopFx z.depth.val c.stop_interval.val)) e.val =
        lastBefore (fun b => rateAt c b ≠ rateAt c d.val) d.val
          ((ahead z.1).map (fun z => nextStopFx z.depth.val c.stop_interval.val)) z.2.val)
    · rintro ⟨it, e'⟩ hinv
      simp only at hinv ⊢
      unfold deco_core.plan.rate_change_between_loop.body
      step with slice_next it as ⟨o, it1, ho⟩
      rcases ho with ⟨hnil, ho⟩ | ⟨x, hcons, ho⟩
      · subst ho
        rw [hnil] at hinv
        exact (WP.spec_ok _).mpr ⟨rfl, hinv.symm⟩
      subst ho
      simp only
      have hshort : (ahead it1).length < (ahead it).length := by rw [hcons]; simp
      step with next_stop_depth_spec x.depth c.stop_interval hc.interval as ⟨f, hf, _hf0, _hf1⟩
      step with rate_change_at_spec c hc f d e' as ⟨r, hr⟩
      refine ⟨?_, hshort⟩
      rw [hinv, hcons, hr, hf, List.map_cons, lastBefore_cons]
    · simp only [hit]
  step with hloop as ⟨c', e1, hc', he1⟩
  subst hc'
  step with rate_change_at_spec c' hc c'.last_stop d e1 as ⟨e2, he2⟩
  have hend : e2.val = rateEnd c' d.val e.val := by
    rw [he2, he1]; unfold rateEnd; rw [lastBefore_append]
  have hle : e2.val ≤ d.val := by
    rw [hend]; exact (lastBefore_spec _ _ _ _ h).2.1
  simp only [meters_le_eq, bind_ok, hle, decide_true, massert, ite_true, WP.spec_ok]
  exact hend

end DecoLink
