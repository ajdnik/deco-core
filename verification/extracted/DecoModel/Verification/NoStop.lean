import DecoModel.Verification.Constructors
import DecoModel.Verification.Plan

/-!
# The no-stop limits

All eight limits come down to `no_stop_limit`, a search over how long a diver holds one
pressure. `no_stop_limit_spec` says what each answer means: a limit is a time that owes
no stop, and one millisecond more does. It does not say that no shorter time owes a
stop, because the search tries a fixed number of times and not every one.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### What is asked -/

/-- A supply the API can build. -/
def SupplyValid : deco_core.model.Supply → Prop
  | .Open g => GasValid g
  | .Loop c => LoopValid c

/-- What a supply does to the ambient pressure and the gas: `loopDrive` for a loop, and
nothing for open circuit. -/
def supplyDrive (s : deco_core.model.Supply) (helium : Bool) (p : ℤ) : ℤ × ℕ :=
  match s with
  | .Open g => (0, DecoSpec.gasShare helium g.o2.val g.he.val)
  | .Loop c => DecoSpec.loopDrive c.setpoint.val c.diluent.o2.val c.diluent.he.val helium p

/-- The inert gas pressure a diver breathes from a supply at an ambient pressure. -/
def breathedFx (s : deco_core.model.Supply) (p : ℤ) (helium : Bool) : ℤ :=
  DecoSpec.inspiredFx (p - (supplyDrive s helium p).1) (supplyDrive s helium p).2

/-- The oxygen pressure the clocks run on. -/
def supplyPpo2Fx (s : deco_core.model.Supply) (p : ℤ) : ℤ :=
  match s with
  | .Open g => DecoSpec.openPpo2Fx g.o2.val p
  | .Loop c => DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val p

/-- `r` is `m` after `t` milliseconds at the pressure `p`. The model's own check may
still refuse it. -/
def HeldAt (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply) (t : ℕ)
    (r : deco_core.model.DecoModel) : Prop :=
  (t = 0 ∧ r = m) ∨
    (0 < t ∧ Stepped m r
      (fun h helium T => DecoSpec.fxStep T (breathedFx s p helium) (breathedFx s p helium) t h)
      [⟨supplyPpo2Fx s p, 0, t⟩])

/-- `r` is `m` with every compartment settled at the pressure `p`, as after an endless
stay there. The clocks stay as they were. -/
def SettledAt (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply)
    (r : deco_core.model.DecoModel) : Prop :=
  (∀ i, (entryAt r.tissues.n2 i).val = breathedFx s p false ∧
    (entryAt r.tissues.he i).val = breathedFx s p true) ∧
  referenceValue r.gradient_reference =
    DecoSpec.refreshFx m.gradient_factors.low.val m.environment.surface_pressure.val
      (totalFx r.tissues) (blendedAFx r.tissues m.variant) (blendedBFx r.tissues m.variant)
      (owesFx m.environment.surface_pressure.val m.gradient_factors.high.val (totalFx r.tissues)
        (blendedAFx r.tissues m.variant) (blendedBFx r.tissues m.variant))
      (referenceValue m.gradient_reference) ∧
  r = { m with tissues := r.tissues, gradient_reference := r.gradient_reference }

/-- The model owes a stop: its ceiling is deeper than the surface. -/
def OwesStop (m : deco_core.model.DecoModel) : Prop :=
  m.environment.surface_pressure.val < ceilingPressureOf m

/-- Some model `After` allows, which the model's check passes, owes a stop or does not. -/
def Owing (After : deco_core.model.DecoModel → Prop) (owes : Prop) : Prop :=
  ∃ r, After r ∧ ModelValid r ∧ (OwesStop r ↔ owes)

/-- Some model `After` allows is one the model's check refuses. -/
def CheckFails (After : deco_core.model.DecoModel → Prop) : Prop :=
  ∃ r, After r ∧ ¬ Holds r.tissues r.oxygen

/-- `NDL_SATURATION`: 6350 minutes. -/
def saturationTime : ℤ := 381000000

/-- What `no_stop_limit` may answer. -/
def NoStop (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply) (horizon : ℤ)
    (Refused : Prop) :
    core.result.Result deco_core.model.Ndl deco_core.error.Error → Prop
  | .Ok .AlreadyInDecompression => OwesStop m
  | .Ok (.Limit t) => ¬ OwesStop m ∧ ¬ Refused ∧ 0 ≤ t.val ∧ t.val < horizon ∧
      Owing (HeldAt m p s t.val.toNat) False ∧ Owing (HeldAt m p s (t.val.toNat + 1)) True
  | .Ok (.BeyondHorizon h) => ¬ OwesStop m ∧ ¬ Refused ∧ h.val = horizon ∧
      Owing (HeldAt m p s horizon.toNat) False
  | .Ok .Unlimited => ¬ OwesStop m ∧ ¬ Refused ∧ saturationTime ≤ horizon ∧
      Owing (HeldAt m p s horizon.toNat) False ∧ Owing (SettledAt m p s) False
  | .Err _ => Refused ∨ CheckFails (SettledAt m p s) ∨
      ∃ t : ℕ, (t : ℤ) ≤ horizon ∧ CheckFails (HeldAt m p s t)

/-! ### One trial -/

theorem supply_drive_spec (s : deco_core.model.Supply) (hs : SupplyValid s)
    (p : deco_core.units.Bar) (hp : p.val ≤ 2 ^ 44) :
    deco_core.model.Supply.drive_at s p ⦃ shift g =>
      GasValid g ∧ 0 ≤ shift.val ∧ shift.val ≤ 2 ^ 44 ∧ ∀ helium,
        supplyDrive s helium p.val = (shift.val, DecoSpec.gasShare helium g.o2.val g.he.val) ⦄ := by
  unfold deco_core.model.Supply.drive_at
  cases s with
  | Open g => simp [supplyDrive, bar_zero]; exact hs
  | Loop c => exact drive_spec c hs p hp

theorem breathed_open (g : deco_core.gas.Gas) (p : ℤ) (helium : Bool) :
    breathedFx (.Open g) p helium =
      DecoSpec.inspiredFx p (DecoSpec.gasShare helium g.o2.val g.he.val) := by
  simp [breathedFx, supplyDrive]

/-- What `owes_after` does once it has recorded the stay. -/
theorem owes_of_outcome (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply)
    (t : ℕ) (ht : 0 < t) (Refused : Prop) (hR : ¬ Refused)
    (After : deco_core.model.DecoModel → Prop) (hafter : ∀ n, After n → HeldAt m p s t n)
    (outcome : core.result.Result Unit deco_core.error.Error) (r : deco_core.model.DecoModel)
    (h : Outcome m After t Refused outcome r) :
    (do
      let cf ← core.result.Result.Insts.CoreOpsTry_traitTry.branch outcome
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b ← deco_core.model.DecoModel.in_decompression r
        ok (core.result.Result.Ok b)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
          Bool (core.convert.From.Blanket deco_core.error.Error) residual) ⦃ r =>
      (∃ b, r = .Ok b ∧ Owing (HeldAt m p s t) (b = true)) ∨
        ((∃ e, r = .Err e) ∧ CheckFails (HeldAt m p s t)) ⦄ := by
  rcases h with ⟨h1, -, hv, h⟩ | ⟨⟨e, h1⟩, -, h | ⟨n, hn, hbad⟩⟩
  · subst h1
    simp only [result_branch_ok, bind_ok]
    step with in_decompression_spec r hv as ⟨b, hb⟩
    refine .inl ⟨b, rfl, r, ?_, hv, by rw [hb, decide_eq_true_iff]; rfl⟩
    rcases h with ⟨h0, -⟩ | ⟨-, h⟩
    · omega
    · exact hafter r h
  · exact absurd h hR
  · subst h1
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, n, hafter n hn, hbad⟩

/-- `owes_after`: whether a stop is owed after holding a pressure for a time. -/
theorem owes_after_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (hp : 0 < p.val ∧ p.val ≤ 2 ^ 44) (t : deco_core.units.Minutes)
    (ht : 0 < t.val) (s : deco_core.model.Supply) (hs : SupplyValid s) :
    deco_core.model.DecoModel.owes_after m p t s ⦃ r =>
      (∃ b, r = .Ok b ∧ Owing (HeldAt m p.val s t.val.toNat) (b = true)) ∨
        ((∃ e, r = .Err e) ∧ CheckFails (HeldAt m p.val s t.val.toNat)) ⦄ := by
  have hR : ¬ (¬ (0 < p.val ∧ p.val ≤ 2 ^ 44) ∨ t.val < 0) := by
    rintro (h | h)
    · exact h hp
    · omega
  unfold deco_core.model.DecoModel.owes_after
  cases s with
  | Open g =>
    step with record_pressure_spec m hm p t g hs 0 as ⟨x, h⟩
    obtain ⟨outcome, r⟩ := x
    refine spec_ok_bind ?_
    refine owes_of_outcome m p.val (.Open g) _ (by omega) _ hR _ (fun n hn => ?_) outcome r h
    refine .inr ⟨by omega, ?_⟩
    simp only [breathed_open]
    exact hn
  | Loop c =>
    step with record_loop_pressure_spec m hm p t c hs 0 as ⟨x, h⟩
    obtain ⟨outcome, r⟩ := x
    refine spec_ok_bind ?_
    exact owes_of_outcome m p.val (.Loop c) _ (by omega) _ hR _
      (fun n hn => .inr ⟨by omega, hn⟩) outcome r h

/-- Holding for no time changes nothing. -/
theorem owes_after_none (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (hp : 0 < p.val ∧ p.val ≤ 2 ^ 44) (t : deco_core.units.Minutes)
    (ht : t.val = 0) (s : deco_core.model.Supply) (hnow : ¬ OwesStop m) :
    deco_core.model.DecoModel.owes_after m p t s = ok (.Ok false) := by
  obtain ⟨b, hb, h⟩ := WP.spec_imp_exists (in_decompression_spec m hm)
  replace h : b = false := by rw [h, decide_eq_false_iff_not]; exact hnow
  subst h
  have hopen : ∀ g, deco_core.model.DecoModel.record_pressure m p t g = ok (.Ok (), m) := by
    intro g
    simp only [deco_core.model.DecoModel.record_pressure, pressure_eq, nonnegative_eq,
      minutes_eq_zero, ite_eq_left hp, ht, le_refl, decide_true, ite_true, result_branch_ok, bind_ok]
  have hloop : ∀ c, deco_core.model.DecoModel.record_loop_pressure m p t c = ok (.Ok (), m) := by
    intro c
    simp only [deco_core.model.DecoModel.record_loop_pressure, pressure_eq, nonnegative_eq,
      minutes_eq_zero, ite_eq_left hp, ht, le_refl, decide_true, ite_true, result_branch_ok, bind_ok]
  have h : deco_core.model.DecoModel.owes_after m p t s ⦃ r => r = .Ok false ⦄ := by
    unfold deco_core.model.DecoModel.owes_after
    cases s <;> simp only [hopen, hloop, bind_ok] <;> refine spec_ok_bind ?_ <;>
      refine spec_ok_bind (x := core.ops.control_flow.ControlFlow.Continue ()) ?_ <;>
      exact hb ▸ spec_ok_bind ((WP.spec_ok _).mpr rfl)
  obtain ⟨r, hr, h⟩ := WP.spec_imp_exists h
  rw [hr, h]

/-! ### The samples -/

theorem sample_log_returns (t : deco_core.units.Minutes) :
    deco_core.model.sample_time.closure.Insts.CoreOpsFunctionFnTupleMinutesI64.call () t
      ⦃ _ => True ⦄ := by
  unfold deco_core.model.sample_time.closure.Insts.CoreOpsFunctionFnTupleMinutesI64.call
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  cases o <;> simp [core.option.Option.unwrap_or]

/-- `sample_time` stays within the horizon, and ends on it. -/
theorem sample_time_spec (k : Std.U32) (horizon : deco_core.units.Minutes)
    (hh : 0 < horizon.val) :
    deco_core.model.sample_time k horizon ⦃ r =>
      r.val ≤ horizon.val ∧ (31 ≤ k.val → r.val = horizon.val) ⦄ := by
  have h32 : deco_core.model.NDL_SAMPLES.val = 32 := by simp [deco_core.model.NDL_SAMPLES]
  have hz := minutes_zero
  unfold deco_core.model.sample_time
  step as ⟨last, hlast⟩
  replace hlast : last.val = 31 := by
    have h1 : (1#u32 : Std.U32).val = 1 := by simp
    omega
  split
  · simp
  · rename_i hk
    have hk' : k.val < 31 := by scalar_tac
    step with minutes_new_spec 1#u32 1#i64 (by simp) as ⟨one, hone⟩
    replace hone : one.val = 60000 := by simpa using hone
    step as ⟨first, hfirst⟩
    step with sample_log_returns as ⟨a⟩
    step with sample_log_returns as ⟨b⟩
    unfold core.num.I64.saturating_sub rust_primitives.arithmetic.saturating_sub_i64
    refine spec_ok_bind ?_
    step as ⟨i2, hi2⟩
    step with i64_checked_div_trunc_spec _ i2 (by omega) as ⟨o, q, ho, hq⟩
    subst ho
    simp only [core.option.Option.unwrap_or, bind_ok]
    step as ⟨i3, hi3⟩
    unfold core.num.I64.saturating_mul rust_primitives.arithmetic.saturating_mul_i64
    refine spec_ok_bind ?_
    step as ⟨ratio, hratio⟩
    step as ⟨i5, hi5⟩
    step with mul_shift_returns i5 ratio as ⟨millis⟩
    step as ⟨c, hc⟩
    have hc' : c = true := by rw [hc, hz, decide_eq_true_iff]; omega
    subst hc'
    simp only [massert, ite_true]
    refine spec_ok_bind ?_
    step as ⟨r, hr⟩
    have hv : core.result.Result.unwrap_or r core.num.I64.MAX ⦃ _ => True ⦄ := by
      cases r <;> simp [core.result.Result.unwrap_or]
    step with hv as ⟨v⟩
    step as ⟨w, hw⟩
    exact ⟨by omega, by omega⟩

/-- `first_owing_sample`: the first trial that owes a stop and the clear one before it,
or the horizon is clear. -/
theorem first_owing_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (hp : 0 < p.val ∧ p.val ≤ 2 ^ 44) (s : deco_core.model.Supply)
    (hs : SupplyValid s) (horizon : deco_core.units.Minutes) (hh : 0 < horizon.val)
    (hnow : ¬ OwesStop m) :
    deco_core.model.DecoModel.first_owing_sample m p s horizon ⦃ r =>
      (r = .Ok .None ∧ deco_core.model.DecoModel.owes_after m p horizon s = ok (.Ok false)) ∨
      (∃ c o, r = .Ok (.Some (c, o)) ∧ 0 ≤ c.val ∧ c.val < o.val ∧ o.val ≤ horizon.val ∧
        deco_core.model.DecoModel.owes_after m p c s = ok (.Ok false) ∧
        deco_core.model.DecoModel.owes_after m p o s = ok (.Ok true)) ∨
      ((∃ e, r = .Err e) ∧ ∃ t : ℕ, (t : ℤ) ≤ horizon.val ∧
        CheckFails (HeldAt m p.val s t)) ⦄ := by
  have h32 : deco_core.model.NDL_SAMPLES.val = 32 := by simp [deco_core.model.NDL_SAMPLES]
  have hz := minutes_zero
  unfold deco_core.model.DecoModel.first_owing_sample
    deco_core.model.DecoModel.first_owing_sample_loop
  apply loop.spec_decr_nat (fun x => 32 - x.1.start.val)
    (fun x => x.1.end = deco_core.model.NDL_SAMPLES ∧ 0 ≤ x.2.val ∧ x.2.val ≤ horizon.val ∧
      deco_core.model.DecoModel.owes_after m p x.2 s = ok (.Ok false) ∧
      (32 ≤ x.1.start.val → x.2.val = horizon.val))
  · rintro ⟨⟨k, e⟩, clean⟩ ⟨he, h0, h1, hclean, hend⟩
    simp only at he h0 h1 hclean hend ⊢
    subst he
    unfold deco_core.model.DecoModel.first_owing_sample_loop.body
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hlt, n, hn, ho, hit⟩
    · subst ho
      simp only [WP.spec_ok]
      have : clean = horizon := by
        have := hend (by omega)
        scalar_tac
      exact .inl ⟨trivial, this ▸ hclean⟩
    · subst ho hit
      rw [h32] at hlt
      simp only
      step with sample_time_spec k horizon hh as ⟨t, ht, hlast⟩
      step as ⟨sample, hsample⟩
      step as ⟨b, hb⟩
      have hb' : b = true := by rw [hb, decide_eq_true_iff]; omega
      subst hb'
      simp only [massert, ite_true]
      refine spec_ok_bind ?_
      by_cases hzero : sample.val = 0
      · rw [owes_after_none m hm p hp sample hzero s hnow]
        simp only [bind_ok, result_branch_ok, Bool.false_eq_true, ite_false, WP.spec_ok]
        exact ⟨trivial, by omega, by omega, owes_after_none m hm p hp sample hzero s hnow,
          fun h => by have := hlast (by omega); omega, by omega⟩
      obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists
        (owes_after_spec m hm p hp sample (by omega) s hs)
      rw [hr]
      simp only [bind_ok]
      rcases hcase with ⟨v, hv, -⟩ | ⟨⟨e, he⟩, hfail⟩
      · subst hv
        simp only [result_branch_ok, bind_ok]
        cases v
        · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          exact ⟨trivial, by omega, by omega, hr,
            fun h => by have := hlast (by omega); omega, by omega⟩
        · simp only [ite_true, WP.spec_ok]
          refine .inr (.inl ⟨clean, sample, rfl, h0, ?_, by omega, hclean, hr⟩)
          rcases lt_or_eq_of_le (show clean.val ≤ sample.val by omega) with h | h
          · exact h
          · have : clean = sample := IScalar.eq_of_val_eq h
            rw [this, hr] at hclean
            simp at hclean
      · subst he
        simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
        exact .inr (.inr ⟨⟨_, rfl⟩, sample.val.toNat, by omega, hfail⟩)
  · refine ⟨rfl, by simp only; omega, by simp only; omega,
      owes_after_none m hm p hp _ hz s hnow, ?_⟩
    intro h
    have h0 : (0#u32 : Std.U32).val = 0 := rfl
    simp only at h
    omega

/-! ### The bisection -/

/-- `last_clean_time`: a trial that owes nothing, one millisecond before one that owes a
stop. -/
theorem last_clean_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (hp : 0 < p.val ∧ p.val ≤ 2 ^ 44) (s : deco_core.model.Supply)
    (hs : SupplyValid s) (lo hi : deco_core.units.Minutes) (h0 : 0 ≤ lo.val)
    (hlt : lo.val < hi.val)
    (hlo : deco_core.model.DecoModel.owes_after m p lo s = ok (.Ok false))
    (hhi : deco_core.model.DecoModel.owes_after m p hi s = ok (.Ok true)) :
    deco_core.model.DecoModel.last_clean_time m p s lo hi ⦃ r =>
      (∃ t u : deco_core.units.Minutes, r = .Ok t ∧ 0 ≤ t.val ∧ u.val = t.val + 1 ∧
        u.val ≤ hi.val ∧ deco_core.model.DecoModel.owes_after m p t s = ok (.Ok false) ∧
        deco_core.model.DecoModel.owes_after m p u s = ok (.Ok true)) ∨
      ((∃ e, r = .Err e) ∧ ∃ t : ℕ, (t : ℤ) ≤ hi.val ∧ CheckFails (HeldAt m p.val s t)) ⦄ := by
  have h63 : deco_core.model.LIMIT_ITERATIONS.val = 63 := by
    simp [deco_core.model.LIMIT_ITERATIONS]
  have htop : hi.val < 2 ^ 63 := by scalar_tac
  unfold deco_core.model.DecoModel.last_clean_time deco_core.model.DecoModel.last_clean_time_loop
  apply loop.spec_decr_nat (fun x => 63 - x.1.start.val)
    (fun x => x.1.end = deco_core.model.LIMIT_ITERATIONS ∧ 0 ≤ x.2.1.val ∧
      x.2.1.val < x.2.2.val ∧ x.2.2.val ≤ hi.val ∧
      x.2.2.val - x.2.1.val ≤ 2 ^ (63 - x.1.start.val) ∧
      deco_core.model.DecoModel.owes_after m p x.2.1 s = ok (.Ok false) ∧
      deco_core.model.DecoModel.owes_after m p x.2.2 s = ok (.Ok true))
  · rintro ⟨⟨k, e⟩, a, b⟩ ⟨he, ha, hab, hb, hw, hclean, howing⟩
    simp only at he ha hab hb hw hclean howing ⊢
    subst he
    unfold deco_core.model.DecoModel.last_clean_time_loop.body
    step with range_next_u32 as ⟨o, it, hnext⟩
    rcases hnext with ⟨hdone, ho⟩ | ⟨hk, n, hn, ho, hit⟩
    · subst ho
      simp only
      rw [h63] at hdone
      rw [Nat.sub_eq_zero_of_le hdone, pow_zero] at hw
      step as ⟨c, hc⟩
      have hc' : c = true := by rw [hc, decide_eq_true_iff]; omega
      subst hc'
      simp only [massert, ite_true, bind_ok, WP.spec_ok]
      exact .inl ⟨a, b, rfl, ha, by omega, hb, hclean, howing⟩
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
      by_cases hle : mid.val ≤ a.val
      · have hc' : c = true := by rw [hc, decide_eq_true_iff]; exact hle
        subst hc'
        simp only [ite_true]
        step as ⟨d, hd⟩
        have hd' : d = true := by rw [hd, decide_eq_true_iff]; omega
        subst hd'
        simp only [massert, ite_true, bind_ok, WP.spec_ok]
        exact .inl ⟨a, b, rfl, ha, by omega, hb, hclean, howing⟩
      · have hc' : c = false := by rw [hc, decide_eq_false_iff_not]; exact hle
        subst hc'
        simp only [Bool.false_eq_true, ite_false]
        have hpow : (2 : ℤ) ^ (63 - k.val) = 2 * 2 ^ (63 - n.val) := by
          rw [show 63 - k.val = (63 - n.val) + 1 by omega, pow_succ]; ring
        rw [hpow] at hw
        obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists
          (owes_after_spec m hm p hp mid (by omega) s hs)
        rw [hr]
        simp only [bind_ok]
        rcases hcase with ⟨v, hv, -⟩ | ⟨⟨e, he⟩, hfail⟩
        · subst hv
          simp only [result_branch_ok, bind_ok]
          cases v
          · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
            exact ⟨trivial, by omega, by omega, by omega, by omega, hr, howing, by omega⟩
          · simp only [ite_true, WP.spec_ok]
            exact ⟨trivial, by omega, by omega, by omega, by omega, hclean, hr, by omega⟩
        · subst he
          simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
          exact .inr ⟨⟨_, rfl⟩, mid.val.toNat, by omega, hfail⟩
  · refine ⟨rfl, h0, hlt, le_rfl, ?_, hlo, hhi⟩
    simp only
    norm_num
    omega

/-! ### The settled tissues -/

/-- `owes_at_equilibrium`: whether a stop is owed however long the stay. -/
theorem owes_settled_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (hp : 0 < p.val ∧ p.val ≤ 2 ^ 44) (s : deco_core.model.Supply)
    (hs : SupplyValid s) :
    deco_core.model.DecoModel.owes_at_equilibrium m p s ⦃ r =>
      (∃ b, r = .Ok b ∧ Owing (SettledAt m p.val s) (b = true)) ∨
        ((∃ e, r = .Err e) ∧ CheckFails (SettledAt m p.val s)) ⦄ := by
  unfold deco_core.model.DecoModel.owes_at_equilibrium
  step with supply_drive_spec s hs p hp.2 as ⟨shift, g, hg, hs0, hs1, hdrive⟩
  step with bar_sub_spec p shift (by omega) (by omega) as ⟨a, ha⟩
  have hgv : g.o2.val + g.he.val ≤ 2 ^ 31 := hg
  have hbreathed : ∀ helium, breathedFx s p.val helium =
      DecoSpec.inspiredFx a.val (DecoSpec.gasShare helium g.o2.val g.he.val) := by
    intro helium
    unfold breathedFx
    rw [hdrive, ha]
  have htissues : deco_core.tissue.Tissues.equilibrated_internal a g ⦃ t =>
      ∀ i, (entryAt t.n2 i).val = breathedFx s p.val false ∧
        (entryAt t.he i).val = breathedFx s p.val true ⦄ := by
    unfold deco_core.tissue.Tissues.equilibrated_internal
    step with inspired_spec a g (by rw [abs_le]; omega) hg as ⟨n2, he, hn, hhe⟩
    rw [repeat_eq _ _ (fun _ => rfl), repeat_eq _ _ (fun _ => rfl)]
    simp only [bind_ok]
    refine (WP.spec_ok _).mpr fun i => ?_
    simp only [entryAt_repeat, hbreathed, DecoSpec.gasShare]
    exact ⟨hn, hhe⟩
  step with htissues as ⟨t, ht⟩
  have hbounded : Bounded t := by
    intro i
    rw [(ht i).1, (ht i).2, hbreathed, hbreathed]
    have hshare := fun helium => DecoSpec.gasShare_le helium g.o2.val g.he.val hgv
    have h1 := inspiredFx_bound a.val _ (hshare false) (by omega) (by omega)
    have h2 := inspiredFx_bound a.val _ (hshare true) (by omega) (by omega)
    exact ⟨by omega, by omega⟩
  step with refresh_spec { m with tissues := t } hbounded hm.low hm.high
    hm.environment.surface_pos hm.environment.surface_max as ⟨r, f, hr, href⟩
  subst hr
  have hsettled : SettledAt m p.val s { m with tissues := t, gradient_reference := f } :=
    ⟨ht, href, rfl⟩
  step with validate_spec as ⟨v, hv⟩
  rcases hv with ⟨hv, hholds⟩ | ⟨⟨e, hv⟩, hbad⟩
  · subst hv
    simp only [result_branch_ok, bind_ok]
    have hvalid : ModelValid { m with tissues := t, gradient_reference := f } := by
      refine ⟨hholds, hm.environment, hm.low, hm.high, ?_⟩
      exact refreshed_range hm (fun i => (hholds.tensions i).2.2) href
    step with in_decompression_spec _ hvalid as ⟨b, hb⟩
    exact .inl ⟨b, rfl, _, hsettled, hvalid, by rw [hb, decide_eq_true_iff]; rfl⟩
  · subst hv
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr ⟨⟨_, rfl⟩, _, hsettled, hbad⟩

/-! ### The limits -/

theorem saturation_spec : deco_core.model.NDL_SATURATION ⦃ r => r.val = saturationTime ⦄ := by
  unfold deco_core.model.NDL_SATURATION
  step with minutes_new_spec 6350#u32 6350#i64 (by simp) as ⟨r, hr⟩
  rw [hr]
  simp [saturationTime]

/-- `no_stop_limit` answers what `NoStop` says, for any model the API leaves and any
supply it can build. It never panics. -/
theorem no_stop_limit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (f : deco_core.error.Field) (s : deco_core.model.Supply)
    (hs : SupplyValid s) (horizon : deco_core.units.Minutes) :
    deco_core.model.DecoModel.no_stop_limit m p f s horizon ⦃ r =>
      NoStop m p.val s horizon.val (horizon.val ≤ 0 ∨ ¬ (0 < p.val ∧ p.val ≤ 2 ^ 44)) r ⦄ := by
  unfold deco_core.model.DecoModel.no_stop_limit
  simp only [positive_eq, bind_ok]
  by_cases hh : 0 < horizon.val
  swap
  · simp only [hh, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inl (.inl (by omega))
  simp only [hh, ite_true, result_branch_ok, bind_ok]
  step with in_decompression_spec m hm as ⟨b, hb⟩
  by_cases hnow : OwesStop m
  · have hb' : b = true := by rw [hb, decide_eq_true_iff]; exact hnow
    subst hb'
    simp only [ite_true, WP.spec_ok]
    exact hnow
  have hb' : b = false := by rw [hb, decide_eq_false_iff_not]; exact hnow
  subst hb'
  simp only [Bool.false_eq_true, ite_false, pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · simp only [ite_eq_right hp, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inl (.inr hp)
  simp only [ite_eq_left hp, result_branch_ok, bind_ok]
  have hR : ¬ (horizon.val ≤ 0 ∨ ¬ (0 < p.val ∧ p.val ≤ 2 ^ 44)) := by
    rintro (h | h)
    · omega
    · exact h hp
  -- What a trial's answer says of the diver.
  have trial : ∀ (t : deco_core.units.Minutes) (v : Bool), 0 ≤ t.val →
      (t.val = 0 → v = false) →
      deco_core.model.DecoModel.owes_after m p t s = ok (.Ok v) →
      Owing (HeldAt m p.val s t.val.toNat) (v = true) := by
    intro t v h0 hv h
    by_cases hz : t.val = 0
    · refine ⟨m, .inl ⟨by omega, rfl⟩, hm, ?_⟩
      simp [hv hz, hnow]
    · obtain ⟨r, hr, hcase⟩ := WP.spec_imp_exists (owes_after_spec m hm p hp t (by omega) s hs)
      rw [h] at hr
      replace hr : core.result.Result.Ok v = r := by simpa using hr
      subst hr
      rcases hcase with ⟨b, hb, howing⟩ | ⟨⟨e, he⟩, -⟩
      · injection hb with hb
        subst hb
        exact howing
      · simp at he
  step with first_owing_spec m hm p hp s hs horizon hh hnow as ⟨r, hr⟩
  rcases hr with ⟨hr, hclear⟩ | ⟨c, o, hr, h0, hco, hoh, hc, ho⟩ | ⟨⟨e, hr⟩, hfail⟩
  · subst hr
    have hheld := trial horizon false hh.le (fun _ => rfl) hclear
    simp only [Bool.false_eq_true] at hheld
    simp only [result_branch_ok, bind_ok]
    step with saturation_spec as ⟨sat, hsat⟩
    step as ⟨g, hg⟩
    by_cases hlong : saturationTime ≤ horizon.val
    swap
    · have hg' : g = false := by rw [hg, hsat, decide_eq_false_iff_not]; exact hlong
      subst hg'
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨hnow, hR, rfl, hheld⟩
    have hg' : g = true := by rw [hg, hsat, decide_eq_true_iff]; exact hlong
    subst hg'
    simp only [ite_true]
    step with owes_settled_spec m hm p hp s hs as ⟨v, hv⟩
    rcases hv with ⟨v, hv, howing⟩ | ⟨⟨e, hv⟩, hfail⟩
    · subst hv
      simp only [result_branch_ok, bind_ok]
      cases v
      · simp only [Bool.false_eq_true, not_false_eq_true, ite_true, WP.spec_ok] at howing ⊢
        exact ⟨hnow, hR, hlong, hheld, howing⟩
      · simp only [not_true_eq_false, ite_false, WP.spec_ok]
        exact ⟨hnow, hR, rfl, hheld⟩
    · subst hv
      simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr (.inl hfail)
  · subst hr
    simp only [result_branch_ok, bind_ok]
    step as ⟨g, hg⟩
    have hg' : g = true := by rw [hg, decide_eq_true_iff]; exact hoh
    subst hg'
    simp only [massert, ite_true]
    refine spec_ok_bind ?_
    step with last_clean_spec m hm p hp s hs c o h0 hco hc ho as ⟨r, hr⟩
    rcases hr with ⟨t, u, hr, ht0, hu, huo, ht, howes⟩ | ⟨⟨e, hr⟩, t, ht, hfail⟩
    · subst hr
      simp only [result_branch_ok, bind_ok, WP.spec_ok]
      have h1 := trial t false ht0 (fun _ => rfl) ht
      have h2 := trial u true (by omega) (fun h => by omega) howes
      rw [show u.val.toNat = t.val.toNat + 1 by omega] at h2
      simp only [Bool.false_eq_true] at h1
      simp only at h2
      exact ⟨hnow, hR, ht0, by omega, h1, h2⟩
    · subst hr
      simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
      exact .inr (.inr ⟨t, by omega, hfail⟩)
  · subst hr
    simp only [result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inr (.inr hfail)

/-! ### The public calls -/

/-- A refused input gives an error, unless the diver owes a stop already. So the pressure
does not matter then. -/
theorem NoStop.of_refused {m : deco_core.model.DecoModel} {p q : ℤ}
    {s : deco_core.model.Supply} {horizon : ℤ} {Refused Refused' : Prop}
    {r : core.result.Result deco_core.model.Ndl deco_core.error.Error}
    (h : NoStop m p s horizon Refused r) (hr : Refused) (hr' : Refused') :
    NoStop m q s horizon Refused' r := by
  rcases r with n | e
  · cases n
    · exact h
    · exact absurd hr h.2.1
    · exact absurd hr h.2.1
    · exact absurd hr h.2.1
  · exact .inl hr'

/-- The same limit, whatever words say when an input is refused. -/
theorem NoStop.congr {m : deco_core.model.DecoModel} {p : ℤ}
    {s : deco_core.model.Supply} {horizon : ℤ} {Refused Refused' : Prop}
    {r : core.result.Result deco_core.model.Ndl deco_core.error.Error}
    (h : NoStop m p s horizon Refused r) (hr : Refused ↔ Refused') :
    NoStop m p s horizon Refused' r := by
  rw [← propext hr]
  exact h

/-- The answers at a depth. -/
def NoStopAt (m : deco_core.model.DecoModel) (d : ℤ) (s : deco_core.model.Supply) (horizon : ℤ)
    (r : core.result.Result deco_core.model.Ndl deco_core.error.Error) : Prop :=
  let p := DecoSpec.ambientFx m.environment.surface_pressure.val
    m.environment.meters_per_bar.val.toNat d
  NoStop m p s horizon (d < 0 ∨ horizon ≤ 0 ∨ ¬ (0 < p ∧ p ≤ 2 ^ 44)) r

/-- The answers at an absolute pressure. -/
def NoStopUnder (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply)
    (horizon : ℤ) (r : core.result.Result deco_core.model.Ndl deco_core.error.Error) : Prop :=
  NoStop m p s horizon (horizon ≤ 0 ∨ ¬ (0 < p ∧ p ≤ 2 ^ 44)) r

/-- The code's pressure at a depth is `ambientFx`, held at `i64::MAX`. That is over 16 bar,
so the answer is the same. -/
theorem NoStop.at_depth {m : deco_core.model.DecoModel} {p d : ℤ}
    {s : deco_core.model.Supply} {horizon : ℤ}
    {r : core.result.Result deco_core.model.Ndl deco_core.error.Error}
    (h : NoStop m p s horizon (horizon ≤ 0 ∨ ¬ (0 < p ∧ p ≤ 2 ^ 44)) r) (hd : 0 ≤ d)
    (hp : p = min (DecoSpec.ambientFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat d) (2 ^ 63 - 1)) :
    NoStopAt m d s horizon r := by
  unfold NoStopAt
  simp only
  generalize DecoSpec.ambientFx _ _ _ = q at hp ⊢
  by_cases hq : q ≤ 2 ^ 63 - 1
  · rw [min_eq_left hq] at hp
    subst hp
    exact h.congr ⟨.inr, fun h => h.resolve_left (by omega)⟩
  · rw [min_eq_right (by omega)] at hp
    exact h.of_refused (.inr (by omega)) (.inr (.inr (by omega)))

/-- `DecoModel::no_decompression_limit_within`. -/
theorem no_decompression_limit_within_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (g : deco_core.gas.Gas) (h : GasValid g)
    (horizon : deco_core.units.Minutes) :
    deco_core.model.DecoModel.no_decompression_limit_within m d g horizon ⦃ r =>
      NoStopAt m d.val (.Open g) horizon.val r ⦄ := by
  unfold deco_core.model.DecoModel.no_decompression_limit_within
  simp only [nonnegative_eq, bind_ok]
  by_cases hd : 0 ≤ d.val
  swap
  · simp only [hd, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inl (.inl (by omega))
  simp only [hd, ite_true, result_branch_ok, bind_ok]
  step with ambient_at_spec m.environment d hm.environment hd as ⟨p, hp, hp0⟩
  refine WP.spec_mono (no_stop_limit_spec m hm p _ (.Open g) h horizon) fun r hr => ?_
  exact hr.at_depth hd hp

/-- `DecoModel::no_decompression_limit`: the same up to `NDL_SATURATION`. -/
theorem no_decompression_limit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (g : deco_core.gas.Gas) (h : GasValid g) :
    deco_core.model.DecoModel.no_decompression_limit m d g ⦃ r =>
      NoStopAt m d.val (.Open g) saturationTime r ⦄ := by
  unfold deco_core.model.DecoModel.no_decompression_limit
  step with saturation_spec as ⟨horizon, hh⟩
  rw [← hh]
  exact no_decompression_limit_within_spec m hm d g h horizon

/-- `DecoModel::no_decompression_limit_pressure_within`. -/
theorem no_decompression_limit_pressure_within_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (g : deco_core.gas.Gas) (h : GasValid g)
    (horizon : deco_core.units.Minutes) :
    deco_core.model.DecoModel.no_decompression_limit_pressure_within m p g horizon ⦃ r =>
      NoStopUnder m p.val (.Open g) horizon.val r ⦄ := by
  unfold deco_core.model.DecoModel.no_decompression_limit_pressure_within
  simp only [pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · simp only [ite_eq_right hp, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inl (.inr hp)
  simp only [ite_eq_left hp, result_branch_ok, bind_ok]
  exact no_stop_limit_spec m hm p _ (.Open g) h horizon

/-- `DecoModel::no_decompression_limit_pressure`: the same up to `NDL_SATURATION`. -/
theorem no_decompression_limit_pressure_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (g : deco_core.gas.Gas) (h : GasValid g) :
    deco_core.model.DecoModel.no_decompression_limit_pressure m p g ⦃ r =>
      NoStopUnder m p.val (.Open g) saturationTime r ⦄ := by
  unfold deco_core.model.DecoModel.no_decompression_limit_pressure
  step with saturation_spec as ⟨horizon, hh⟩
  rw [← hh]
  exact no_decompression_limit_pressure_within_spec m hm p g h horizon

/-- `DecoModel::loop_no_decompression_limit_within`. -/
theorem loop_no_decompression_limit_within_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (c : deco_core.ccr.Rebreather) (h : LoopValid c)
    (horizon : deco_core.units.Minutes) :
    deco_core.model.DecoModel.loop_no_decompression_limit_within m d c horizon ⦃ r =>
      NoStopAt m d.val (.Loop c) horizon.val r ⦄ := by
  unfold deco_core.model.DecoModel.loop_no_decompression_limit_within
  simp only [nonnegative_eq, bind_ok]
  by_cases hd : 0 ≤ d.val
  swap
  · simp only [hd, ite_false, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inl (.inl (by omega))
  simp only [hd, ite_true, result_branch_ok, bind_ok]
  step with ambient_at_spec m.environment d hm.environment hd as ⟨p, hp, hp0⟩
  refine WP.spec_mono (no_stop_limit_spec m hm p _ (.Loop c) h horizon) fun r hr => ?_
  exact hr.at_depth hd hp

/-- `DecoModel::loop_no_decompression_limit`: the same up to `NDL_SATURATION`. -/
theorem loop_no_decompression_limit_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (d : deco_core.units.Meters) (c : deco_core.ccr.Rebreather) (h : LoopValid c) :
    deco_core.model.DecoModel.loop_no_decompression_limit m d c ⦃ r =>
      NoStopAt m d.val (.Loop c) saturationTime r ⦄ := by
  unfold deco_core.model.DecoModel.loop_no_decompression_limit
  step with saturation_spec as ⟨horizon, hh⟩
  rw [← hh]
  exact loop_no_decompression_limit_within_spec m hm d c h horizon

/-- `DecoModel::loop_no_decompression_limit_pressure_within`. -/
theorem loop_no_decompression_limit_pressure_within_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (c : deco_core.ccr.Rebreather) (h : LoopValid c)
    (horizon : deco_core.units.Minutes) :
    deco_core.model.DecoModel.loop_no_decompression_limit_pressure_within m p c horizon ⦃ r =>
      NoStopUnder m p.val (.Loop c) horizon.val r ⦄ := by
  unfold deco_core.model.DecoModel.loop_no_decompression_limit_pressure_within
  simp only [pressure_eq, bind_ok]
  by_cases hp : 0 < p.val ∧ p.val ≤ 2 ^ 44
  swap
  · simp only [ite_eq_right hp, result_branch_err, bind_ok, result_from_residual, WP.spec_ok]
    exact .inl (.inr hp)
  simp only [ite_eq_left hp, result_branch_ok, bind_ok]
  exact no_stop_limit_spec m hm p _ (.Loop c) h horizon

/-- `DecoModel::loop_no_decompression_limit_pressure`: the same up to `NDL_SATURATION`. -/
theorem loop_no_decompression_limit_pressure_spec (m : deco_core.model.DecoModel) (hm : ModelValid m)
    (p : deco_core.units.Bar) (c : deco_core.ccr.Rebreather) (h : LoopValid c) :
    deco_core.model.DecoModel.loop_no_decompression_limit_pressure m p c ⦃ r =>
      NoStopUnder m p.val (.Loop c) saturationTime r ⦄ := by
  unfold deco_core.model.DecoModel.loop_no_decompression_limit_pressure
  step with saturation_spec as ⟨horizon, hh⟩
  rw [← hh]
  exact loop_no_decompression_limit_pressure_within_spec m hm p c h horizon

end DecoLink
