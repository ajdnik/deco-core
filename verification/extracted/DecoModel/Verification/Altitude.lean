import DecoModel.Verification.NoStop

/-!
# The wait before an altitude

`time_to_altitude` searches over how long a diver rests at the surface on air.
`time_to_altitude_spec` says what each answer means: the altitude is permitted after the
wait reported and at the horizon, and one millisecond less is not enough. It does not say
that the altitude is permitted at every time in between, because the search tries a fixed
number of times and not every one.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### What is asked -/

/-- `r` is `m` after `t` milliseconds at the surface on air. The model's own check may
still refuse it. -/
def RestedFor (m : deco_core.model.DecoModel) (t : ℕ) (r : deco_core.model.DecoModel) : Prop :=
  (t = 0 ∧ r = m) ∨
    (0 < t ∧ Rested m
      (fun h helium T =>
        let inspired := DecoSpec.inspiredFx m.environment.surface_pressure.val
          (DecoSpec.gasShare helium 450971566 0)
        DecoSpec.fxStep T inspired inspired t h)
      [⟨DecoSpec.openPpo2Fx 450971566 m.environment.surface_pressure.val, 0, t⟩] r)

/-- After `t` milliseconds of rest the ceiling is deeper than the pressure `p`, or it is
not. -/
def Blocked (m : deco_core.model.DecoModel) (p : ℤ) (t : ℕ) (blocked : Prop) : Prop :=
  ∃ r, RestedFor m t r ∧ ModelValid r ∧ (p < ceilingPressureOf r ↔ blocked)

/-- What the search for a wait may answer, for an altitude with the pressure `p`. -/
def WaitFor (m : deco_core.model.DecoModel) (p horizon : ℤ) :
    core.result.Result (core.option.Option deco_core.units.Minutes) deco_core.error.Error → Prop
  | .Ok (.Some t) => 0 < horizon ∧ 0 ≤ t.val ∧ t.val ≤ horizon ∧
      Blocked m p t.val.toNat False ∧ (0 < t.val → Blocked m p (t.val.toNat - 1) True) ∧
      Blocked m p horizon.toNat False
  | .Ok .None => 0 < horizon ∧ Blocked m p horizon.toNat True
  | .Err _ => horizon ≤ 0 ∨ ∃ t : ℕ, (t : ℤ) ≤ horizon ∧ CheckFails (RestedFor m t)

/-- The answers for an altitude, at the pressure `atmospheric_pressure` gives it. -/
def WaitForAltitude (m : deco_core.model.DecoModel) (altitude : deco_core.units.Meters)
    (horizon : ℤ)
    (r : core.result.Result (core.option.Option deco_core.units.Minutes) deco_core.error.Error) :
    Prop :=
  ∃ p, deco_core.environment.atmospheric_pressure altitude = ok p ∧ WaitFor m p.val horizon r

/-! ### One trial -/

/-- `permits_altitude`: the ceiling is no deeper than the pressure up there. -/
theorem permits_altitude_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (altitude : deco_core.units.Meters) :
    deco_core.model.DecoModel.permits_altitude m altitude ⦃ r =>
      ∃ p, deco_core.environment.atmospheric_pressure altitude = ok p ∧
        r = decide (ceilingPressureOf m ≤ p.val) ⦄ := by
  obtain ⟨p, hp, -⟩ := WP.spec_imp_exists (atmospheric_pressure_returns altitude)
  unfold deco_core.model.DecoModel.permits_altitude
  rw [hp]
  simp only [bind_ok]
  step with ceiling_spec m hm as ⟨c, hc⟩
  step as ⟨b, hb⟩
  rw [hb, hc]
  rfl

/-- Resting for no time changes nothing. -/
theorem blocked_none (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (t : deco_core.units.Minutes) (ht : t.val = 0) :
    deco_core.model.DecoModel.blocked_after m p t =
      ok (.Ok (decide (p.val < ceilingPressureOf m))) := by
  have hrest : deco_core.model.DecoModel.surface_interval m t = ok (.Ok (), m) := by
    simp only [deco_core.model.DecoModel.surface_interval, nonnegative_eq, minutes_eq_zero, ht,
      le_refl, decide_true, ite_true, result_branch_ok, bind_ok]
  have h : deco_core.model.DecoModel.blocked_after m p t ⦃ r =>
      r = .Ok (decide (p.val < ceilingPressureOf m)) ⦄ := by
    unfold deco_core.model.DecoModel.blocked_after
    simp only [hrest, bind_ok]
    refine spec_ok_bind (x := core.ops.control_flow.ControlFlow.Continue ()) ?_
    step with ceiling_spec m hm as ⟨c, hc⟩
    simp only [bar_gt_eq, bind_ok, WP.spec_ok, hc]
    rfl
  obtain ⟨r, hr, h⟩ := WP.spec_imp_exists h
  rw [hr, h]

/-- `blocked_after`: whether the ceiling is still too deep after a rest. -/
theorem blocked_after_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (t : deco_core.units.Minutes) (ht : 0 ≤ t.val) :
    deco_core.model.DecoModel.blocked_after m p t ⦃ r =>
      (∃ b, r = .Ok b ∧ Blocked m p.val t.val.toNat (b = true)) ∨
        ((∃ e, r = .Err e) ∧ CheckFails (RestedFor m t.val.toNat)) ⦄ := by
  by_cases h0 : t.val = 0
  · rw [blocked_none m hm p t h0]
    refine (WP.spec_ok _).mpr (.inl ⟨_, rfl, m, .inl ⟨by omega, rfl⟩, hm, ?_⟩)
    rw [decide_eq_true_iff]
  unfold deco_core.model.DecoModel.blocked_after
  step with surface_interval_spec m hm t 0 as ⟨outcome, r, h⟩
  rcases h with ⟨h1, -, hv, h⟩ | ⟨⟨e, h1⟩, -, h | ⟨n, hn, hbad⟩⟩
  · subst h1
    simp only [result_branch_ok, bind_ok]
    step with ceiling_spec r hv as ⟨c, hc⟩
    simp only [bar_gt_eq, bind_ok, WP.spec_ok]
    exact .inl ⟨_, rfl, r, h, hv, by rw [hc, decide_eq_true_iff]; rfl⟩
  · omega
  · subst h1
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, n, .inr ⟨by omega, hn⟩, hbad⟩

/-- Two trials at the same time agree, so a time that is blocked is not one that is clear. -/
theorem blocked_lt {m : deco_core.model.DecoModel} {p : deco_core.units.Bar}
    {a b : deco_core.units.Minutes} {v : Bool} (h : a.val ≤ b.val)
    (ha : deco_core.model.DecoModel.blocked_after m p a = ok (.Ok v))
    (hb : deco_core.model.DecoModel.blocked_after m p b = ok (.Ok (!v))) : a.val < b.val := by
  rcases lt_or_eq_of_le h with h | h
  · exact h
  · have : a = b := IScalar.eq_of_val_eq h
    rw [this, hb] at ha
    cases v <;> simp at ha

/-! ### The samples -/

/-- `last_blocked_sample`: the last trial that is blocked and the clear one after it, or
nothing is blocked, or the horizon is. -/
theorem last_blocked_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (horizon : deco_core.units.Minutes) (hh : 0 < horizon.val) :
    deco_core.model.DecoModel.last_blocked_sample m p horizon ⦃ r =>
      (r = .Ok .None ∧ deco_core.model.DecoModel.blocked_after m p horizon = ok (.Ok true)) ∨
      (∃ b c, r = .Ok (.Some (b, c)) ∧ 0 ≤ b.val ∧ b.val ≤ c.val ∧ c.val ≤ horizon.val ∧
        deco_core.model.DecoModel.blocked_after m p c = ok (.Ok false) ∧
        (0 < c.val → deco_core.model.DecoModel.blocked_after m p b = ok (.Ok true)) ∧
        deco_core.model.DecoModel.blocked_after m p horizon = ok (.Ok false)) ∨
      ((∃ e, r = .Err e) ∧ ∃ t : ℕ, (t : ℤ) ≤ horizon.val ∧ CheckFails (RestedFor m t)) ⦄ := by
  have h32 : deco_core.model.NDL_SAMPLES.val = 32 := by simp [deco_core.model.NDL_SAMPLES]
  have hz := minutes_zero
  unfold deco_core.model.DecoModel.last_blocked_sample
  step with ceiling_spec m hm as ⟨now, hnow⟩
  simp only [bar_gt_eq, bind_ok]
  have hstart := blocked_none m hm p deco_core.units.Minutes.ZERO hz
  rw [show ceilingPressureOf m = now.val from hnow.symm] at hstart
  unfold deco_core.model.DecoModel.last_blocked_sample_loop
  apply loop.spec_decr_nat (fun x => 32 - x.1.start.val)
    (fun x => x.1.end = deco_core.model.NDL_SAMPLES ∧ 0 ≤ x.2.2.2.2.val ∧
      x.2.2.2.2.val ≤ horizon.val ∧ (32 ≤ x.1.start.val → x.2.2.2.2.val = horizon.val) ∧
      deco_core.model.DecoModel.blocked_after m p x.2.2.2.2 = ok (.Ok x.2.2.2.1) ∧
      (x.2.2.2.1 = true → x.2.1 = x.2.2.2.2) ∧
      (x.2.2.2.1 = false → 0 ≤ x.2.1.val ∧ x.2.1.val ≤ x.2.2.1.val ∧
        x.2.2.1.val ≤ x.2.2.2.2.val ∧
        deco_core.model.DecoModel.blocked_after m p x.2.2.1 = ok (.Ok false) ∧
        (0 < x.2.2.1.val → deco_core.model.DecoModel.blocked_after m p x.2.1 = ok (.Ok true))))
  · rintro ⟨⟨k, e⟩, blocked, clear, waiting, last⟩ ⟨he, h0, h1, hend, hlast, hyes, hno⟩
    simp only at he h0 h1 hend hlast hyes hno ⊢
    subst he
    unfold deco_core.model.DecoModel.last_blocked_sample_loop.body
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      have hsame : last = horizon := IScalar.eq_of_val_eq (hend (by omega))
      subst hsame
      cases waiting
      · obtain ⟨h2, h3, h4, h5, h6⟩ := hno rfl
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        exact .inr (.inl ⟨blocked, clear, rfl, h2, h3, h4, h5, h6, hlast⟩)
      · simp only [ite_true, WP.spec_ok]
        exact .inl ⟨trivial, hlast⟩
    · subst ho hit
      rw [h32] at hlt
      simp only
      step with sample_time_spec k horizon hh as ⟨t, ht, htop⟩
      step as ⟨sample, hsample⟩
      step as ⟨b, hb⟩
      have hb' : b = true := by rw [hb, decide_eq_true_iff]; omega
      subst hb'
      simp only [massert, ite_true]
      refine spec_ok_bind ?_
      have hfinal : 32 ≤ n.val → sample.val = horizon.val := fun h => by
        have := htop (by omega); omega
      obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists
        (blocked_after_spec m hm p sample (by omega))
      rw [hr]
      simp only [bind_ok]
      rcases hcase with ⟨v, hv, -⟩ | ⟨⟨e, he⟩, hfail⟩
      · subst hv
        simp only [result_branch_ok, bind_ok]
        cases v
        · simp only [Bool.false_eq_true, ite_false]
          cases waiting
          · obtain ⟨h2, h3, h4, h5, h6⟩ := hno rfl
            simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
            exact ⟨trivial, by omega, by omega, hfinal, hr, by simp,
              fun _ => ⟨h2, h3, by omega, h5, h6⟩, by omega⟩
          · have hsame := hyes rfl
            subst hsame
            simp only [ite_true, WP.spec_ok]
            exact ⟨trivial, by omega, by omega, hfinal, hr, by simp,
              fun _ => ⟨h0, by omega, le_rfl, hr, fun _ => hlast⟩, by omega⟩
        · simp only [ite_true, WP.spec_ok]
          exact ⟨trivial, by omega, by omega, hfinal, hr, by simp, by simp, by omega⟩
      · subst he
        simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
        exact .inr (.inr ⟨⟨_, rfl⟩, sample.val.toNat, by omega, hfail⟩)
  · refine ⟨rfl, by simp only; omega, by simp only; omega, ?_, hstart, fun _ => rfl, ?_⟩
    · intro h
      have h0 : (0#u32 : Std.U32).val = 0 := rfl
      simp only at h
      omega
    · intro h
      simp only at h ⊢
      rw [h] at hstart
      exact ⟨hz.ge, le_rfl, le_rfl, hstart, fun h => by omega⟩

/-! ### The bisection -/

/-- `first_clear_wait`: a trial that is clear, one millisecond after one that is blocked. -/
theorem first_clear_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (lo hi : deco_core.units.Minutes) (h0 : 0 ≤ lo.val)
    (hle : lo.val ≤ hi.val)
    (hlo : 0 < hi.val → deco_core.model.DecoModel.blocked_after m p lo = ok (.Ok true))
    (hhi : deco_core.model.DecoModel.blocked_after m p hi = ok (.Ok false)) :
    deco_core.model.DecoModel.first_clear_wait m p lo hi ⦃ r =>
      (∃ t, r = .Ok t ∧ 0 ≤ t.val ∧ t.val ≤ hi.val ∧
        deco_core.model.DecoModel.blocked_after m p t = ok (.Ok false) ∧
        (0 < t.val → ∃ u : deco_core.units.Minutes, u.val = t.val - 1 ∧
          deco_core.model.DecoModel.blocked_after m p u = ok (.Ok true))) ∨
      ((∃ e, r = .Err e) ∧ ∃ t : ℕ, (t : ℤ) ≤ hi.val ∧ CheckFails (RestedFor m t)) ⦄ := by
  have h63 : deco_core.model.LIMIT_ITERATIONS.val = 63 := by
    simp [deco_core.model.LIMIT_ITERATIONS]
  have htop : hi.val < 2 ^ 63 := by scalar_tac
  unfold deco_core.model.DecoModel.first_clear_wait deco_core.model.DecoModel.first_clear_wait_loop
  apply loop.spec_decr_nat (fun x => 63 - x.1.start.val)
    (fun x => x.1.end = deco_core.model.LIMIT_ITERATIONS ∧ 0 ≤ x.2.1.val ∧
      x.2.1.val ≤ x.2.2.val ∧ x.2.2.val ≤ hi.val ∧
      x.2.2.val - x.2.1.val ≤ 2 ^ (63 - x.1.start.val) ∧
      (0 < x.2.2.val → deco_core.model.DecoModel.blocked_after m p x.2.1 = ok (.Ok true)) ∧
      deco_core.model.DecoModel.blocked_after m p x.2.2 = ok (.Ok false))
  · rintro ⟨⟨k, e⟩, a, b⟩ ⟨he, ha, hab, hb, hw, hblocked, hclear⟩
    simp only at he ha hab hb hw hblocked hclear ⊢
    subst he
    have hlast : b.val - a.val ≤ 1 → 0 < b.val → ∃ u : deco_core.units.Minutes,
        u.val = b.val - 1 ∧
          deco_core.model.DecoModel.blocked_after m p u = ok (.Ok true) := by
      intro h1 h2
      have := blocked_lt hab (hblocked h2) hclear
      exact ⟨a, by omega, hblocked h2⟩
    unfold deco_core.model.DecoModel.first_clear_wait_loop.body
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hk, n, hn, ho, hit⟩
    · subst ho
      simp only
      rw [h63] at hdone
      rw [Nat.sub_eq_zero_of_le hdone, pow_zero] at hw
      step as ⟨c, hc⟩
      have hc' : c = true := by rw [hc, decide_eq_true_iff]; exact hab
      subst hc'
      simp only [massert, ite_true, bind_ok, WP.spec_ok]
      exact .inl ⟨b, rfl, by omega, hb, hclear, hlast hw⟩
    · subst ho hit
      rw [h63] at hk
      simp only
      step with minutes_sub_spec b a (by omega) (by omega) as ⟨w, hwidth⟩
      step as ⟨half, hhalf⟩
      replace hhalf : half.val = (b.val - a.val) / 2 := by
        rw [hhalf, hwidth]
        exact Int.tdiv_eq_ediv_of_nonneg (by omega)
      step with minutes_add_top_spec a half (by omega) as ⟨mid, hmid⟩
      replace hmid : mid.val = a.val + (b.val - a.val) / 2 := by omega
      step as ⟨c, hc⟩
      by_cases hsmall : mid.val ≤ a.val
      · have hc' : c = true := by rw [hc, decide_eq_true_iff]; exact hsmall
        subst hc'
        simp only [ite_true]
        step as ⟨d, hd⟩
        have hd' : d = true := by rw [hd, decide_eq_true_iff]; exact hab
        subst hd'
        simp only [massert, ite_true, bind_ok, WP.spec_ok]
        exact .inl ⟨b, rfl, by omega, hb, hclear, hlast (by omega)⟩
      · have hc' : c = false := by rw [hc, decide_eq_false_iff_not]; exact hsmall
        subst hc'
        simp only [Bool.false_eq_true, ite_false]
        have hpow : (2 : ℤ) ^ (63 - k.val) = 2 * 2 ^ (63 - n.val) := by
          rw [show 63 - k.val = (63 - n.val) + 1 by omega, pow_succ]; ring
        rw [hpow] at hw
        obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists
          (blocked_after_spec m hm p mid (by omega))
        rw [hr]
        simp only [bind_ok]
        rcases hcase with ⟨v, hv, -⟩ | ⟨⟨e, he⟩, hfail⟩
        · subst hv
          simp only [result_branch_ok, bind_ok]
          cases v
          · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
            exact ⟨trivial, by omega, by omega, by omega, by omega,
              fun _ => hblocked (by omega), hr, by omega⟩
          · simp only [ite_true, WP.spec_ok]
            exact ⟨trivial, by omega, by omega, by omega, by omega, fun _ => hr, hclear, by omega⟩
        · subst he
          simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
          exact .inr ⟨⟨_, rfl⟩, mid.val.toNat, by omega, hfail⟩
  · refine ⟨rfl, h0, hle, le_rfl, ?_, hlo, hhi⟩
    simp only
    norm_num
    omega

/-! ### The public calls -/

/-- `DecoModel::time_to_altitude_within` answers what `WaitFor` says, for any model the
API leaves. It never panics. -/
theorem time_to_altitude_within_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (altitude : deco_core.units.Meters) (horizon : deco_core.units.Minutes) :
    deco_core.model.DecoModel.time_to_altitude_within m altitude horizon ⦃ r =>
      WaitForAltitude m altitude horizon.val r ⦄ := by
  obtain ⟨p, hp, -⟩ := WP.spec_imp_exists (atmospheric_pressure_returns altitude)
  suffices h : deco_core.model.DecoModel.time_to_altitude_within m altitude horizon ⦃ r =>
      WaitFor m p.val horizon.val r ⦄ from WP.spec_mono h fun r hr => ⟨p, hp, hr⟩
  unfold deco_core.model.DecoModel.time_to_altitude_within
  simp only [positive_eq, bind_ok]
  by_cases hh : 0 < horizon.val
  swap
  · simp only [hh, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inl (by omega)
  simp only [hh, ite_true, result_branch_ok, bind_ok, hp]
  -- What a trial's answer says of the diver.
  have trial : ∀ (t : deco_core.units.Minutes) (v : Bool), 0 ≤ t.val →
      deco_core.model.DecoModel.blocked_after m p t = ok (.Ok v) →
      Blocked m p.val t.val.toNat (v = true) := by
    intro t v h0 h
    obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists (blocked_after_spec m hm p t h0)
    rw [h] at hr
    replace hr : core.result.Result.Ok v = r := by simpa using hr
    subst hr
    rcases hcase with ⟨b, hb, hblocked⟩ | ⟨⟨e, he⟩, -⟩
    · injection hb with hb
      subst hb
      exact hblocked
    · simp at he
  step with last_blocked_spec m hm p horizon hh as ⟨r, hr⟩
  rcases hr with ⟨hr, hyes⟩ | ⟨b, c, hr, h0, hbc, hch, hc, hb, hend⟩ | ⟨⟨e, hr⟩, hfail⟩
  · subst hr
    have h := trial horizon true hh.le hyes
    simp only at h
    simp only [result_branch_ok, bind_ok, WP.spec_ok]
    exact ⟨hh, h⟩
  · subst hr
    simp only [result_branch_ok, bind_ok]
    step as ⟨g, hg⟩
    have hg' : g = true := by rw [hg, decide_eq_true_iff]; exact hch
    subst hg'
    simp only [massert, ite_true]
    refine spec_ok_bind ?_
    step with first_clear_spec m hm p b c h0 hbc hb hc as ⟨r, hr⟩
    rcases hr with ⟨t, hr, ht0, htc, ht, hbefore⟩ | ⟨⟨e, hr⟩, t, ht, hfail⟩
    · subst hr
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      have h1 := trial t false ht0 ht
      have h2 := trial horizon false hh.le hend
      simp only [Bool.false_eq_true] at h1 h2
      refine ⟨hh, ht0, by omega, h1, fun h => ?_, h2⟩
      obtain ⟨u, hu, hblocked⟩ := hbefore h
      have h3 := trial u true (by omega) hblocked
      rw [show u.val.toNat = t.val.toNat - 1 by omega] at h3
      simp only at h3
      exact h3
    · subst hr
      simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr ⟨t, by omega, hfail⟩
  · subst hr
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr hfail

/-- `DecoModel::time_to_altitude`: the same up to `NDL_SATURATION`. -/
theorem time_to_altitude_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (altitude : deco_core.units.Meters) :
    deco_core.model.DecoModel.time_to_altitude m altitude ⦃ r =>
      WaitForAltitude m altitude saturationTime r ⦄ := by
  unfold deco_core.model.DecoModel.time_to_altitude
  step with saturation_spec as ⟨horizon, hh⟩
  rw [← hh]
  exact time_to_altitude_within_spec m hm altitude horizon

end DecoLink
