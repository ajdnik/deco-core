import DecoModel.Verification.Plan

/-!
# The planner ends

Every call of `AscentPlanner::step` that leaves more to do lowers `planRank`, so a plan
is finished, or has failed, within a number of calls known at the start. Nothing is
assumed of the tissues: a longer stop may make the ceiling deeper, and so may a leg up.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### The search for a stop's length -/

/-- What every search keeps under a cap: once a hold has cleared, the trial halves the
bracket that is left, and the bracket is wider than a minute. -/
def Narrowing (cap : ℕ) (s : DecoSpec.HoldSearch) : Prop :=
  1 ≤ s.trial ∧ s.trial ≤ cap ∧
    ∀ h, s.hi = some h → 1 < h - s.lo ∧ s.trial = DecoSpec.bisectTrial s.lo h ∧ h ≤ cap

/-- The most trials a search has left, whatever they show. -/
def trialsLeft (cap : ℕ) (s : DecoSpec.HoldSearch) : ℕ :=
  match s.hi with
  | some h => Nat.clog 2 (h - s.lo)
  | none => (Nat.clog 2 cap - Nat.clog 2 s.trial) + (if s.trial < cap then 1 else 0) +
      (Nat.clog 2 cap + 1)

theorem clog_halved (w v : ℕ) (hw : 2 ≤ w) (hv : v ≤ (w + 1) / 2) :
    Nat.clog 2 v < Nat.clog 2 w := by
  have h : w + 2 - 1 = w + 1 := by omega
  rw [Nat.clog_of_two_le (by norm_num) hw, h]
  exact Nat.lt_succ_of_le (Nat.clog_mono_right 2 hv)

theorem clog_doubled (t : ℕ) (ht : 1 ≤ t) : Nat.clog 2 (2 * t) = Nat.clog 2 t + 1 := by
  rw [Nat.clog_of_two_le (by norm_num) (by omega)]
  congr 2
  omega

theorem narrowing_init (cap : ℕ) (h : 1 ≤ cap) : Narrowing cap DecoSpec.HoldSearch.init :=
  ⟨le_rfl, h, fun _ hh => by cases hh⟩

theorem trialsLeft_init (cap : ℕ) :
    trialsLeft cap DecoSpec.HoldSearch.init ≤ DecoSpec.searchFuel cap := by
  unfold trialsLeft DecoSpec.HoldSearch.init DecoSpec.searchFuel
  simp only
  split_ifs <;> omega

theorem trialsLeft_pos (cap : ℕ) (s : DecoSpec.HoldSearch) (hs : Narrowing cap s) :
    1 ≤ trialsLeft cap s := by
  unfold trialsLeft
  cases hh : s.hi with
  | none => simp only; omega
  | some h => exact Nat.clog_pos (by norm_num) (hs.2.2 h hh).1

/-- A trial that does not settle the search leaves fewer. -/
theorem trialsLeft_lt {cap : ℕ} {s s' : DecoSpec.HoldSearch} {cleared : Bool}
    (hs : Narrowing cap s) (h : s.advance cleared cap = .next s') :
    Narrowing cap s' ∧ trialsLeft cap s' < trialsLeft cap s := by
  obtain ⟨lo, hi, trial⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  simp only at h1 h2 h3
  unfold DecoSpec.HoldSearch.advance at h
  cases cleared with
  | true =>
    simp only [ite_true] at h
    split_ifs at h with hw
    cases h
    have hb := DecoSpec.bisectTrial_between lo trial (by omega)
    refine ⟨⟨by simp only; omega, by simp only; omega, fun h hh => ?_⟩, ?_⟩
    · cases hh; exact ⟨by simp only; omega, rfl, h2⟩
    · unfold trialsLeft
      cases hi with
      | none =>
        have := Nat.clog_mono_right 2 (show trial - lo ≤ cap by omega)
        simp only; omega
      | some x =>
        obtain ⟨h4, h5, h6⟩ := h3 x rfl
        unfold DecoSpec.bisectTrial at h5
        exact clog_halved (x - lo) (trial - lo) h4 (by omega)
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    cases hi with
    | some x =>
      simp only at h
      obtain ⟨h4, h5, h6⟩ := h3 x rfl
      have hx := DecoSpec.bisectTrial_between lo x h4
      split_ifs at h with hw
      cases h
      have hb := DecoSpec.bisectTrial_between trial x (by omega)
      unfold DecoSpec.bisectTrial at h5
      refine ⟨⟨by simp only; omega, by simp only; omega, fun h hh => ?_⟩, ?_⟩
      · cases hh; exact ⟨by simp only; omega, rfl, h6⟩
      · unfold trialsLeft
        exact clog_halved (x - lo) (x - trial) h4 (by omega)
    | none =>
      simp only at h
      cases hn : DecoSpec.nextTrial trial cap with
      | none => rw [hn] at h; cases h
      | some n =>
        rw [hn] at h
        cases h
        have hp := DecoSpec.nextTrial_progress _ _ _ hn
        unfold DecoSpec.nextTrial at hn
        split_ifs at hn with hc
        simp only [Option.some.injEq] at hn
        refine ⟨⟨by simp only; omega, hp.2, fun h hh => by cases hh⟩, ?_⟩
        unfold trialsLeft
        simp only [show trial < cap by omega, ite_true]
        have hm := Nat.clog_mono_right 2 hp.2
        split_ifs with hl
        · have : n = 2 * trial := by omega
          rw [this] at hm ⊢
          rw [clog_doubled trial h1] at hm ⊢
          omega
        · have : n = cap := by omega
          rw [this]; omega

/-! ### One result for one dive -/

theorem entryAt_ext {a b : Array Std.I64 16#usize}
    (h : ∀ i, (entryAt a i).val = (entryAt b i).val) : a = b := by
  have ha : a.val.length = 16 := by simp
  have hb : b.val.length = 16 := by simp
  have hl : a.val = b.val := List.ext_getElem (ha.trans hb.symm) fun n h1 h2 =>
    IScalar.eq_of_val_eq (h ⟨n, by omega⟩)
  exact Aeneas.Std.Array.ext _ _ hl

theorem Stepped.unique {m r r' : deco_core.model.DecoModel} {step : ℕ → Bool → ℤ → ℤ}
    {l : List DecoSpec.Exposure} (h : Stepped m r step l) (h' : Stepped m r' step l) : r = r' := by
  obtain ⟨⟨n2, he⟩, ⟨cns, otu⟩, env, variant, factors, reference⟩ := r
  obtain ⟨⟨n2', he'⟩, ⟨cns', otu'⟩, env', variant', factors', reference'⟩ := r'
  have h1 : n2 = n2' := entryAt_ext fun i => (h.nitrogen i).trans (h'.nitrogen i).symm
  have h2 : he = he' := entryAt_ext fun i => (h.helium i).trans (h'.helium i).symm
  have h3 : cns = cns' := IScalar.eq_of_val_eq (h.cns.trans h'.cns.symm)
  have h4 : otu = otu' := IScalar.eq_of_val_eq (h.otu.trans h'.otu.symm)
  have h5 : env = env' := h.environment.trans h'.environment.symm
  have h6 : variant = variant' := h.variant.trans h'.variant.symm
  have h7 : factors = factors' := h.factors.trans h'.factors.symm
  subst h1 h2 h3 h4 h5 h6 h7
  have h8 : referenceValue reference = referenceValue reference' :=
    h.reference.trans h'.reference.symm
  have h9 : reference = reference' := by
    unfold referenceValue at h8
    cases reference with
    | none => cases reference' with
      | none => rfl
      | some b => cases h8
    | some a => cases reference' with
      | none => cases h8
      | some b => exact congrArg some (IScalar.eq_of_val_eq (Option.some.inj h8))
  rw [h9]

theorem AfterDive.unique {m r r' : deco_core.model.DecoModel} {l : List DecoSpec.Segment}
    (h : AfterDive m l r) (h' : AfterDive m l r') : r = r' := by
  induction h with
  | nil m => cases h'; rfl
  | cons hs _ ih =>
    cases h' with
    | cons hs' h' => rw [Stepped.unique hs' hs] at h'; exact ih h'

/-! ### The stops above a depth -/

/-- How many stop depths there are between a depth and the surface. -/
def stopsAbove (c : deco_core.plan.AscentConfig) (depth : ℤ) : ℕ :=
  ((depth - 1) / c.stop_interval.val).toNat + if c.last_stop.val < depth then 1 else 0

theorem stopsAbove_lt {c : deco_core.plan.AscentConfig} (hc : ConfigValid c) {finish depth : ℤ}
    (h0 : 0 < finish) (h : finish < depth) (hs : OnStop c finish) :
    stopsAbove c finish < stopsAbove c depth := by
  have hi := hc.interval
  have hmono : (finish - 1) / c.stop_interval.val ≤ (depth - 1) / c.stop_interval.val :=
    Int.ediv_le_ediv hi (by omega)
  have hz : 0 ≤ (finish - 1) / c.stop_interval.val := Int.ediv_nonneg (by omega) hi.le
  unfold stopsAbove
  rcases hs with ⟨k, hk⟩ | hlast
  · have h1 : (finish - 1) / c.stop_interval.val < k := by
      rw [Int.ediv_lt_iff_lt_mul hi, mul_comm]; omega
    have h2 : k ≤ (depth - 1) / c.stop_interval.val := by
      rw [Int.le_ediv_iff_mul_le hi, mul_comm]; omega
    split_ifs <;> omega
  · split_ifs <;> omega

/-- A diver at a stop depth who may not go to the next stop up is held where they are. -/
theorem targetFx_held {c : deco_core.plan.AscentConfig} (hc : ConfigValid c) {ceil depth : ℤ}
    (hd : depth ≤ 2 ^ 34) (hs : OnStop c depth)
    (h : nextUpFx c.stop_interval.val c.last_stop.val depth < ceil) :
    targetFx ceil c.stop_interval.val c.last_stop.val depth = depth := by
  have hi := hc.interval
  have hl := hc.last
  have h0 : 0 ≤ nextUpFx c.stop_interval.val c.last_stop.val depth := by
    unfold nextUpFx; split_ifs <;> omega
  by_contra hne
  have hlt : targetFx ceil c.stop_interval.val c.last_stop.val depth < depth := by
    unfold targetFx at hne ⊢; omega
  have hstop : stopFx ceil c.stop_interval.val c.last_stop.val < depth := by
    unfold targetFx at hlt; omega
  have hgrid : ceil ≤ nextStopFx ceil c.stop_interval.val ∧
      (nextStopFx ceil c.stop_interval.val < 2 ^ 63 - 1 →
        c.stop_interval.val ∣ nextStopFx ceil c.stop_interval.val) ∨
      2 ^ 63 - 1 ≤ nextStopFx ceil c.stop_interval.val := by
    obtain ⟨h1, h2, h3⟩ := grid_above (max ceil 0) c.stop_interval.val (by omega) hi
    unfold nextStopFx
    simp only
    split_ifs with hlt'
    · by_cases hbig : max ceil 0 / c.stop_interval.val * c.stop_interval.val +
          c.stop_interval.val < 2 ^ 63 - 1
      · rw [min_eq_left hbig.le]
        exact .inl ⟨by omega, fun _ => dvd_add (Dvd.intro_left _ rfl) dvd_rfl⟩
      · exact .inr (by omega)
    · exact .inl ⟨by omega, fun _ => Dvd.intro_left _ rfl⟩
  unfold stopFx at hstop
  unfold nextUpFx at h h0
  simp only at hstop
  rcases hgrid with ⟨h1, h2⟩ | h1
  swap
  · split_ifs at hstop <;> omega
  split_ifs at h with hlast
  · split_ifs at hstop <;> omega
  have hstop' : nextStopFx ceil c.stop_interval.val < depth := by
    split_ifs at hstop <;> omega
  rcases hs with ⟨k, hk⟩ | hs
  swap
  · omega
  obtain ⟨n, hn⟩ := h2 (by omega)
  have h3 : c.stop_interval.val * (k - 1) < c.stop_interval.val * n := by
    rw [mul_sub, mul_one, ← hk, ← hn]; omega
  have h4 : c.stop_interval.val * n < c.stop_interval.val * k := by rw [← hk, ← hn]; exact hstop'
  have h5 := lt_of_mul_lt_mul_left h3 hi.le
  have h6 := lt_of_mul_lt_mul_left h4 hi.le
  omega

/-! ### How much is left to do -/

/-- The ceiling lets the diver go to the next stop up. -/
def Cleared (p : deco_core.plan.AscentPlanner) : Prop :=
  ceilingOf p.probe ≤ nextUpFx p.config.stop_interval.val p.config.last_stop.val p.depth.val

/-- What is left to do at the depth the planner is at, in calls of `step`. -/
noncomputable def workHere (p : deco_core.plan.AscentPlanner) : ℕ :=
  open Classical in
  let fuel := DecoSpec.searchFuel p.config.max_stop_minutes.val
  match p.phase with
  | .Travel => if Cleared p then 1 else fuel + 2
  | .Hold _ _ floor search => trialsLeft p.config.max_stop_minutes.val (searchOf search) +
      if floor.val = 0 then 1 else fuel + 2
  | .Surfaced _ => 0

/-- The most calls a planner may need at one depth, and one more. -/
def callsPerStop (c : deco_core.plan.AscentConfig) : ℕ :=
  2 * DecoSpec.searchFuel c.max_stop_minutes.val + 3

/-- What is left to do in all. Every call that leaves more to do lowers it. -/
noncomputable def planRank (p : deco_core.plan.AscentPlanner) : ℕ :=
  stopsAbove p.config p.depth.val * callsPerStop p.config + workHere p

/-- The most calls of `step` a plan from `depth` takes. -/
def callsNeeded (c : deco_core.plan.AscentConfig) (depth : ℤ) : ℕ :=
  (stopsAbove c depth + 1) * callsPerStop c

/-- The gas for a stop at the depth the planner is at is also the one to leave it on, or
no time is asked for to change gas. It holds at every stop depth; it says something only
of a start between two stops. -/
def SettledGas (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas) : Prop :=
  p.ccr = none → OnStop p.config p.depth.val ∨ p.config.gas_switch_minutes.val = 0 ∨
    bestGas p.config p.probe.environment gases p.depth.val p.depth.val =
      bestGas p.config p.probe.environment gases p.depth.val
        (nextUpFx p.config.stop_interval.val p.config.last_stop.val p.depth.val)

/-- What a planner keeps from call to call, for `planRank` to go down. -/
structure Paced (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas) : Prop where
  valid : PlannerValid p
  gas : SettledGas p gases
  hold : ∀ breath nextUp floor search, p.phase = .Hold breath nextUp floor search →
    nextUp.val = nextUpFx p.config.stop_interval.val p.config.last_stop.val p.depth.val ∧
      Narrowing p.config.max_stop_minutes.val (searchOf search) ∧
      ∀ h, (searchOf search).hi = some h → ∀ after,
        AfterDive p.probe (stopSegments p.depth.val breath (60000 * h)) after →
          ceilingOf after ≤ nextUp.val

theorem workHere_travel_le (p : deco_core.plan.AscentPlanner) (h : p.phase = .Travel) :
    workHere p ≤ DecoSpec.searchFuel p.config.max_stop_minutes.val + 2 := by
  unfold workHere; rw [h]; simp only; split_ifs <;> omega

theorem workHere_cleared (p : deco_core.plan.AscentPlanner) (h : p.phase = .Travel)
    (hc : Cleared p) : workHere p = 1 := by
  unfold workHere; rw [h]; simp only [hc, ite_true]

theorem workHere_held (p : deco_core.plan.AscentPlanner) (h : p.phase = .Travel)
    (hc : ¬ Cleared p) : workHere p = DecoSpec.searchFuel p.config.max_stop_minutes.val + 2 := by
  unfold workHere; rw [h]; simp only [hc, ite_false]

theorem trialsLeft_new {p : deco_core.plan.AscentPlanner} (hp : PlannerValid p)
    {search : deco_core.plan.HoldSearch} (h : searchOf search = DecoSpec.HoldSearch.init) :
    Narrowing p.config.max_stop_minutes.val (searchOf search) ∧
      trialsLeft p.config.max_stop_minutes.val (searchOf search) ≤
        DecoSpec.searchFuel p.config.max_stop_minutes.val := by
  rw [h]; exact ⟨narrowing_init _ hp.config.cap_pos, trialsLeft_init _⟩

theorem workHere_new {p : deco_core.plan.AscentPlanner} (hp : PlannerValid p)
    {breath : deco_core.model.Breath} {nextUp : deco_core.units.Meters} {floor : Std.U32}
    {search : deco_core.plan.HoldSearch} (h : p.phase = .Hold breath nextUp floor search)
    (hs : searchOf search = DecoSpec.HoldSearch.init) :
    workHere p < callsPerStop p.config ∧
      (floor.val = 0 → workHere p < DecoSpec.searchFuel p.config.max_stop_minutes.val + 2) := by
  have := (trialsLeft_new hp hs).2
  unfold workHere callsPerStop
  rw [h]
  simp only
  split_ifs <;> constructor <;> intros <;> omega

/-- A leg up leaves less to do, whatever is needed where it ends. -/
theorem planRank_up {p p' : deco_core.plan.AscentPlanner} (hp : PlannerValid p)
    (hc : p'.config = p.config) (h0 : 0 < p'.depth.val) (h : p'.depth.val < p.depth.val)
    (hs : OnStop p.config p'.depth.val) (hw : workHere p' < callsPerStop p.config) :
    planRank p' < planRank p := by
  have hk := stopsAbove_lt hp.config h0 h hs
  unfold planRank
  rw [hc]
  have := Nat.mul_le_mul_right (callsPerStop p.config) hk
  rw [Nat.succ_mul] at this
  omega

theorem planRank_here {p p' : deco_core.plan.AscentPlanner} (hc : p'.config = p.config)
    (hd : p'.depth = p.depth) (hw : workHere p' < workHere p) : planRank p' < planRank p := by
  unfold planRank; rw [hc, hd]; omega

theorem GoesOn.not_surfaced {o : core.result.Result deco_core.plan.AscentStep
    deco_core.error.PlanError} {t : deco_core.plan.AscentTotals} (h : GoesOn o)
    (ho : o = .Ok (.Surfaced t)) : False := by
  subst ho; exact not_goesOn_surfaced t h

/-- A leg of no length leaves the diver under a ceiling, or it is an error. -/
theorem LegTaken.stays {p : deco_core.plan.AscentPlanner} {segment : ℤ → ℕ → DecoSpec.Segment}
    {finish : deco_core.units.Meters} {t : deco_core.units.Minutes}
    {after : deco_core.model.DecoModel} (h : LegTaken p segment finish t after)
    (hd : ¬ finish.val < p.depth.val) : finish = p.depth ∧ after = p.probe := by
  have hup := h.up
  refine ⟨IScalar.eq_of_val_eq (by omega), ?_⟩
  rcases h.model with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h hd

/-- A new search, where the ceiling is deeper than the next stop up. -/
theorem Paced.hold_new {p' : deco_core.plan.AscentPlanner} (hp : PlannerValid p')
    {breath : deco_core.model.Breath} {nextUp : deco_core.units.Meters} {floor : Std.U32}
    {search : deco_core.plan.HoldSearch} (hphase : p'.phase = .Hold breath nextUp floor search)
    (hu : nextUp.val = nextUpFx p'.config.stop_interval.val p'.config.last_stop.val p'.depth.val)
    (hs : searchOf search = DecoSpec.HoldSearch.init) :
    ∀ breath nextUp floor search, p'.phase = .Hold breath nextUp floor search →
      nextUp.val = nextUpFx p'.config.stop_interval.val p'.config.last_stop.val p'.depth.val ∧
        Narrowing p'.config.max_stop_minutes.val (searchOf search) ∧
        ∀ h, (searchOf search).hi = some h → ∀ after,
          AfterDive p'.probe (stopSegments p'.depth.val breath (60000 * h)) after →
            ceilingOf after ≤ nextUp.val := by
  intro b n f s h
  rw [hphase] at h
  cases h
  refine ⟨hu, (trialsLeft_new hp hs).1, fun h hh => ?_⟩
  rw [hs] at hh; cases hh

theorem Paced.no_hold {p' : deco_core.plan.AscentPlanner} (hphase : p'.phase = .Travel) :
    ∀ breath nextUp floor search, p'.phase = .Hold breath nextUp floor search →
      nextUp.val = nextUpFx p'.config.stop_interval.val p'.config.last_stop.val p'.depth.val ∧
        Narrowing p'.config.max_stop_minutes.val (searchOf search) ∧
        ∀ h, (searchOf search).hi = some h → ∀ after,
          AfterDive p'.probe (stopSegments p'.depth.val breath (60000 * h)) after →
            ceilingOf after ≤ nextUp.val := by
  intro b n f s h
  rw [hphase] at h; cases h

theorem travel_rank {p p' : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {o : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (hp : Paced p gases) (hphase : p.phase = .Travel) (hccr : p.ccr = none)
    (h : Travelled p gases o p') (hv : PlannerValid p') (hgo : GoesOn o) :
    Paced p' gases ∧ planRank p' < planRank p ∧ p'.config = p.config := by
  obtain ⟨leg, after, time, hplanned, htaken, -, h⟩ := h
  have hd1 := hp.valid.depth
  rcases h with ⟨-, -, totals, ho, -⟩ | ⟨hpos, g, breath, u, floor, hbest, -, hu, hfloor, h⟩
  · exact (hgo.not_surfaced ho).elim
  by_cases hup : leg.to.val < p.depth.val
  · -- The leg goes up, to a stop depth.
    have hstop := htaken.stop hup
    rcases h with ⟨-, -, search, hs, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, hset⟩
    · exact ⟨⟨hv, fun _ => .inl hstop, Paced.hold_new hv rfl hu hs⟩,
        planRank_up hp.valid rfl hpos hup hstop (workHere_new hv rfl hs).1, rfl⟩
    · refine ⟨⟨hv, fun _ => .inl hstop, Paced.no_hold rfl⟩,
        planRank_up hp.valid rfl hpos hup hstop ?_, rfl⟩
      have := workHere_travel_le (arrivedAt p leg.to time after .Travel) rfl
      unfold callsPerStop
      simp only [arrivedAt] at this ⊢
      omega
    · rcases hset with ⟨stop, m, t, -, rfl, -⟩ | ⟨⟨e, ho⟩, -, -⟩
      · refine ⟨⟨hv, fun _ => .inl hstop, Paced.no_hold rfl⟩,
          planRank_up hp.valid rfl hpos hup hstop ?_, rfl⟩
        refine lt_of_le_of_lt (workHere_travel_le _ rfl) ?_
        unfold callsPerStop
        simp only [arrivedAt]
        omega
      · rw [ho] at hgo; exact (not_goesOn_err _ hgo).elim
  -- The diver stays, so a stop is needed.
  obtain ⟨hto, hsame⟩ := htaken.stays hup
  rcases h with ⟨hceil, -, search, hs, rfl⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  swap; · exact absurd h hup
  swap; · exact absurd h hup
  rw [hto] at hu hbest
  rw [hsame, hu] at hceil
  have hheld : ¬ Cleared p := not_le.mpr hceil
  have hz : floor.val = 0 := by
    have hgas : leg.gas = g ∨ p.config.gas_switch_minutes.val = 0 := by
      obtain ⟨-, -, -, ⟨-, hg⟩ | ⟨htarget, -, hg⟩⟩ := hplanned
      · rw [hbest] at hg; exact .inl (Option.some.inj hg).symm
      · rcases hp.gas hccr with hon | hoff | heq
        · rw [targetFx_held hp.valid.config hd1 hon hceil] at htarget
          exact absurd htarget (lt_irrefl _)
        · exact .inr hoff
        · rw [← heq, hbest] at hg; exact .inl (Option.some.inj hg).symm
    rw [hfloor]
    split_ifs with hg
    · simp
    · exact hgas.resolve_left hg
  refine ⟨⟨hv, ?_, Paced.hold_new hv rfl (by rw [hu]; simp only [arrivedAt, hto]) hs⟩,
    planRank_here rfl hto ?_, rfl⟩
  · have := hp.gas
    unfold SettledGas at this ⊢
    simp only [arrivedAt, hto, hsame]
    exact this
  · rw [workHere_held p hphase hheld]
    exact (workHere_new hv rfl hs).2 hz

theorem travel_loop_rank {p p' : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {deep : deco_core.ccr.Rebreather}
    {o : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (hp : Paced p gases) (hphase : p.phase = .Travel) (hccr : p.ccr = some deep)
    (h : LoopTravelled p deep o p') (hv : PlannerValid p') (hgo : GoesOn o) :
    Paced p' gases ∧ planRank p' < planRank p ∧ p'.config = p.config := by
  obtain ⟨finish, t, after, time, htaken, -, -, h⟩ := h
  rcases h with ⟨-, -, totals, ho, -⟩ | ⟨hpos, -, u, hu, h⟩
  · exact (hgo.not_surfaced ho).elim
  have hgas : ∀ q : deco_core.plan.AscentPlanner, q.ccr = p.ccr → SettledGas q gases :=
    fun q hq hn => by rw [hq, hccr] at hn; cases hn
  rcases h with ⟨hceil, search, hs, rfl⟩ | ⟨-, hup, rfl⟩
  · refine ⟨⟨hv, hgas _ rfl, Paced.hold_new hv rfl hu hs⟩, ?_, rfl⟩
    by_cases hup : finish.val < p.depth.val
    · exact planRank_up hp.valid rfl hpos hup (htaken.stop hup) (workHere_new hv rfl hs).1
    · obtain ⟨hto, hsame⟩ := htaken.stays hup
      rw [hsame, hu, hto] at hceil
      refine planRank_here rfl hto ?_
      rw [workHere_held p hphase (not_le.mpr hceil)]
      exact (workHere_new hv rfl hs).2 (by simp)
  · refine ⟨⟨hv, hgas _ rfl, Paced.no_hold rfl⟩,
      planRank_up hp.valid rfl hpos hup (htaken.stop hup) ?_, rfl⟩
    have := workHere_travel_le (arrivedAt p finish time after .Travel) rfl
    unfold callsPerStop
    simp only [arrivedAt] at this ⊢
    omega

theorem hold_rank {p p' : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {breath : deco_core.model.Breath} {nextUp : deco_core.units.Meters} {floor : Std.U32}
    {search : deco_core.plan.HoldSearch}
    {o : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (hp : Paced p gases) (hphase : p.phase = .Hold breath nextUp floor search)
    (h : Tried p breath nextUp floor search o p') (hv : PlannerValid p') (hgo : GoesOn o) :
    Paced p' gases ∧ planRank p' < planRank p ∧ p'.config = p.config := by
  obtain ⟨hu, hnarrow, hhi⟩ := hp.hold _ _ _ _ hphase
  have hpos := trialsLeft_pos _ _ hnarrow
  have hwork : workHere p = trialsLeft p.config.max_stop_minutes.val (searchOf search) +
      if floor.val = 0 then 1 else DecoSpec.searchFuel p.config.max_stop_minutes.val + 2 := by
    unfold workHere; rw [hphase]
  rcases h with ⟨after, hdive, -, h⟩ | ⟨⟨e, ho⟩, -, -⟩
  swap
  · rw [ho] at hgo; exact (not_goesOn_err _ hgo).elim
  -- What is known to clear the stop, once the search has settled or moved on.
  have hclear : ∀ hh : ceilingOf after ≤ nextUp.val, ∀ after', AfterDive p.probe
      (stopSegments p.depth.val breath (60000 * search.trial.val)) after' →
        ceilingOf after' ≤ nextUp.val := fun hh after' h' => by rw [h'.unique hdive]; exact hh
  split at h
  · obtain ⟨ho, -⟩ := h
    rw [ho] at hgo; exact (not_goesOn_err _ hgo).elim
  · rename_i s hadv
    obtain ⟨search', hs', -, -, rfl⟩ := h
    obtain ⟨hn, hlt⟩ := trialsLeft_lt hnarrow hadv
    refine ⟨⟨hv, ?_, ?_⟩, planRank_here rfl rfl ?_, rfl⟩
    · have := hp.gas
      unfold SettledGas at this ⊢
      exact this
    · intro b n f s1 h1
      cases h1
      refine ⟨hu, by rw [hs']; exact hn, fun h hh => ?_⟩
      rw [hs'] at hh
      unfold DecoSpec.HoldSearch.advance at hadv
      by_cases hc : ceilingOf after ≤ nextUp.val
      · simp only [hc, decide_true, ite_true] at hadv
        split_ifs at hadv
        cases hadv
        cases hh
        exact hclear hc
      · simp only [hc, decide_false, Bool.false_eq_true, ite_false] at hadv
        cases hhi' : (searchOf search).hi with
        | some x =>
          rw [hhi'] at hadv
          simp only at hadv
          split_ifs at hadv
          cases hadv
          cases hh
          exact hhi _ hhi'
        | none =>
          rw [hhi'] at hadv
          simp only at hadv
          split at hadv
          · cases hadv
          · cases hadv; cases hh
    · rw [hwork]
      unfold workHere
      simp only [hs']
      omega
  · rename_i m hadv
    rcases h with ⟨stop, after', t, -, rfl, hheld, -⟩ | ⟨⟨e, ho⟩, -, -⟩
    swap
    · rw [ho] at hgo; exact (not_goesOn_err _ hgo).elim
    refine ⟨⟨hv, ?_, Paced.no_hold rfl⟩, planRank_here rfl rfl ?_, rfl⟩
    · have hgas := hp.gas
      have henv := hheld.environment
      unfold SettledGas at hgas ⊢
      simp only [henv]
      exact hgas
    rw [hwork]
    by_cases hz : floor.val = 0
    · -- The stop is as long as the search found, so it does clear.
      rw [hz, Nat.max_zero] at hheld
      have hdone : ceilingOf after' ≤ nextUp.val := by
        unfold DecoSpec.HoldSearch.advance at hadv
        by_cases hc : ceilingOf after ≤ nextUp.val
        · simp only [hc, decide_true, ite_true] at hadv
          split_ifs at hadv
          cases hadv
          exact hclear hc _ hheld
        · simp only [hc, decide_false, Bool.false_eq_true, ite_false] at hadv
          cases hhi' : (searchOf search).hi with
          | some x =>
            rw [hhi'] at hadv
            simp only at hadv
            split_ifs at hadv
            cases hadv
            exact hhi _ hhi' _ hheld
          | none =>
            rw [hhi'] at hadv
            simp only at hadv
            split at hadv <;> cases hadv
      rw [workHere_cleared _ rfl (by unfold Cleared; rw [← hu]; exact hdone)]
      simp only [hz, ite_true]
      omega
    · have := workHere_travel_le
        { p with probe := after', stop_time := t, phase := .Travel } rfl
      simp only [hz, ite_false]
      simp only at this
      omega

/-- A call that leaves more to do leaves less than there was. -/
theorem step_rank {p p' : deco_core.plan.AscentPlanner} {gases : List deco_core.gas.Gas}
    {o : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError}
    (hp : Paced p gases) (h : StepTaken p gases o p') (hv : PlannerValid p') (hgo : GoesOn o) :
    Paced p' gases ∧ planRank p' < planRank p ∧ p'.config = p.config := by
  unfold StepTaken at h
  cases hphase : p.phase with
  | Travel =>
    rw [hphase] at h
    simp only at h
    rcases h with h | ⟨⟨e, ho⟩, -⟩
    swap
    · rw [ho] at hgo; exact (not_goesOn_err _ hgo).elim
    cases hccr : p.ccr with
    | none => rw [hccr] at h; exact travel_rank hp hphase hccr h hv hgo
    | some deep => rw [hccr] at h; exact travel_loop_rank hp hphase hccr h hv hgo
  | Hold breath nextUp floor search =>
    rw [hphase] at h
    exact hold_rank hp hphase h hv hgo
  | Surfaced t =>
    rw [hphase] at h
    exact (hgo.not_surfaced h.1).elim

/-! ### The planner ends -/

/-- Within `n` calls of `step` one surfaces the diver or returns an error. -/
def EndsWithin (step : deco_core.plan.AscentPlanner →
    RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
      deco_core.plan.AscentPlanner)) : ℕ → deco_core.plan.AscentPlanner → Prop
  | 0, _ => False
  | n + 1, p => ∃ o p', step p = ok (o, p') ∧ (GoesOn o → EndsWithin step n p')

theorem planRank_lt (p : deco_core.plan.AscentPlanner) (h : p.phase = .Travel) :
    planRank p < callsNeeded p.config p.depth.val := by
  have := workHere_travel_le p h
  unfold planRank callsNeeded
  rw [Nat.succ_mul]
  unfold callsPerStop
  omega

theorem ends_of_rank
    {step : deco_core.plan.AscentPlanner →
      RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
        deco_core.plan.AscentPlanner)} (gases : List deco_core.gas.Gas)
    (hstep : ∀ p, PlannerValid p → step p ⦃ o p' =>
      StepTaken p gases o p' ∧ PlannerValid p' ∧ p'.depth.val ≤ p.depth.val ⦄) :
    ∀ n p, Paced p gases → planRank p < n → EndsWithin step n p := by
  intro n
  induction n with
  | zero => intro p _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro p hp h
    obtain ⟨⟨o, p'⟩, heq, hs⟩ := WP.spec_imp_exists (hstep p hp.valid)
    simp only [WP.uncurry'] at hs
    refine ⟨o, p', heq, fun hgo => ?_⟩
    obtain ⟨hp', hlt, -⟩ := step_rank hp hs.1 hs.2.1 hgo
    exact ih p' hp' (by omega)

/-- With as many calls as the planner needs, more calls change nothing, and the plan ends
with what a call returned: the diver at the surface, or that call's error. The one other
way for it to end is a buffer with no room for a stop. -/
theorem Plans.settled
    {step : deco_core.plan.AscentPlanner →
      RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
        deco_core.plan.AscentPlanner)}
    {p : deco_core.plan.AscentPlanner} {budget room : ℕ} {stops : List deco_core.plan.Stop}
    {r : core.result.Result deco_core.plan.AscentTotals deco_core.error.PlanError}
    (h : Plans step p budget room stops r) :
    ∀ n, EndsWithin step n p → n ≤ budget →
      (∀ more, n ≤ more → Plans step p more room stops r) ∧
        ((∃ t, r = .Ok t) ∨ r = .Err .BufferTooSmall ∨
          ∃ q q' e, step q = ok (.Err e, q') ∧ r = .Err e) := by
  induction h with
  | spent p room =>
    intro n hn hle
    obtain rfl : n = 0 := by omega
    exact hn.elim
  | @failed p p' budget room e hs =>
    intro n hn _
    cases n with
    | zero => exact hn.elim
    | succ n =>
      refine ⟨fun more hm => ?_, .inr (.inr ⟨p, p', e, hs, rfl⟩)⟩
      obtain ⟨m, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by omega⟩
      exact .failed hs
  | @surfaced p p' budget room t hs =>
    intro n hn _
    cases n with
    | zero => exact hn.elim
    | succ n =>
      refine ⟨fun more hm => ?_, .inl ⟨t, rfl⟩⟩
      obtain ⟨m, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by omega⟩
      exact .surfaced hs
  | working hs _ ih =>
    intro n hn hle
    cases n with
    | zero => exact hn.elim
    | succ n =>
      obtain ⟨o, q, hq, hend⟩ := hn
      rw [hs] at hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hq)
      obtain ⟨h1, h2⟩ := ih n (hend (.inl rfl)) (by omega)
      refine ⟨fun more hm => ?_, h2⟩
      obtain ⟨m, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by omega⟩
      exact .working hs (h1 m (by omega))
  | @stop p p' budget room s stops r hs _ ih =>
    intro n hn hle
    cases n with
    | zero => exact hn.elim
    | succ n =>
      obtain ⟨o, q, hq, hend⟩ := hn
      rw [hs] at hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RustM.ok_injective hq)
      obtain ⟨h1, h2⟩ := ih n (hend (.inr ⟨s, rfl⟩)) (by omega)
      refine ⟨fun more hm => ?_, h2⟩
      obtain ⟨m, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by omega⟩
      exact .stop hs (h1 m (by omega))
  | @full p p' budget s hs =>
    intro n hn _
    cases n with
    | zero => exact hn.elim
    | succ n =>
      refine ⟨fun more hm => ?_, .inr (.inl rfl)⟩
      obtain ⟨m, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by omega⟩
      exact .full hs

/-- A planner on open circuit ends within `callsNeeded` calls. -/
theorem ascent_planner_ends {m : deco_core.model.DecoModel} {start : deco_core.units.Meters}
    {c : deco_core.plan.AscentConfig} {p : deco_core.plan.AscentPlanner}
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g)
    (hs : Started m start gases.val c p) (hv : PlannerValid p) (hgas : SettledGas p gases.val) :
    EndsWithin (fun p => deco_core.plan.AscentPlanner.step p gases)
      (callsNeeded c p.depth.val) p := by
  obtain ⟨-, -, -, -, hc, -, -, hphase, -⟩ := hs
  have hlt := planRank_lt p hphase
  rw [hc] at hlt
  exact ends_of_rank gases.val (fun p hp => step_spec p hp gases hg) _ p
    ⟨hv, hgas, Paced.no_hold hphase⟩ hlt

/-- A planner on a loop ends within `callsNeeded` calls, from any start. -/
theorem loop_ascent_planner_ends {m : deco_core.model.DecoModel}
    {start : deco_core.units.Meters} {deep : deco_core.ccr.Rebreather}
    {c : deco_core.plan.AscentConfig} {p : deco_core.plan.AscentPlanner}
    (hs : LoopStarted m start deep c p) (hv : PlannerValid p) :
    EndsWithin deco_core.plan.LoopAscentPlanner.step (callsNeeded c p.depth.val) p := by
  obtain ⟨-, -, -, hc, -, hccr, hphase, -⟩ := hs
  have hlt := planRank_lt p hphase
  rw [hc] at hlt
  exact ends_of_rank [] (fun p hp => loop_step_spec p hp) _ p
    ⟨hv, fun h => (by rw [hccr] at h; cases h), Paced.no_hold hphase⟩ hlt

/-- A plan that starts above the ceiling starts from a stop depth, and so does any that
starts at one. -/
theorem Started.settledGas {m : deco_core.model.DecoModel} {start : deco_core.units.Meters}
    {gases : List deco_core.gas.Gas} {c : deco_core.plan.AscentConfig}
    {p : deco_core.plan.AscentPlanner} (hs : Started m start gases c p) (hv : PlannerValid p)
    (h : start.val < ceilingOf m ∨ OnStop c start.val) : SettledGas p gases := by
  obtain ⟨-, -, -, -, hc, -, -, -, -, -, hr⟩ := hs
  have hd := hv.depth
  refine fun _ => .inl ?_
  rw [hc]
  rcases hr with ⟨hle, hdepth, -⟩ | ⟨-, hdepth, -⟩
  · rw [hdepth]; exact h.resolve_left (not_lt.mpr hle)
  · rw [hdepth] at hd ⊢
    unfold stopFx at hd ⊢
    simp only at hd ⊢
    split_ifs at hd ⊢
    · exact .inr rfl
    · exact nextStopFx_onStop c _ (by omega)

/-- `DecoModel::plan_ascent` with a budget of `callsNeeded` or more never runs out of it:
a larger one gives the same plan, and an error is one that a call of `step` returned, or a
buffer with no room for a stop. -/
theorem plan_ascent_ends (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (gases : Slice deco_core.gas.Gas) (hg : ∀ g ∈ gases.val, GasValid g)
    (c : deco_core.plan.AscentConfig) (hv : StartValid m) (out : Slice deco_core.plan.Stop) :
    deco_core.plan.DecoModel.plan_ascent m start gases c out ⦃ outcome out' =>
      (∃ p stops r, deco_core.plan.DecoModel.ascent_planner m start gases c = ok (.Ok p) ∧
        Reported out.val stops r outcome out' ∧
        (SettledGas p gases.val → callsNeeded c p.depth.val ≤ c.max_iterations.val →
          (∀ more, callsNeeded c p.depth.val ≤ more → Plans
            (fun p => deco_core.plan.AscentPlanner.step p gases) p more out.val.length stops r) ∧
          ((∃ t, r = .Ok t) ∨ r = .Err .BufferTooSmall ∨
            ∃ q q' e, deco_core.plan.AscentPlanner.step q gases = ok (.Err e, q') ∧
              r = .Err e))) ∨
      (∃ e, deco_core.plan.DecoModel.ascent_planner m start gases c = ok (.Err e) ∧
        outcome = .Err e ∧ out' = out) ⦄ := by
  refine WP.spec_mono (plan_ascent_spec m start gases hg c hv out) ?_
  rintro ⟨outcome, out'⟩ h
  simp only [WP.uncurry'] at h ⊢
  rcases h with ⟨p, stops, r, h1, hstarted, hvalid, hplans, hrep⟩ | h
  · exact .inl ⟨p, stops, r, h1, hrep, fun hgas hb =>
      hplans.settled _ (ascent_planner_ends gases hg hstarted hvalid hgas) hb⟩
  · exact .inr h

/-- `DecoModel::plan_loop_ascent`: the same, from any start. -/
theorem plan_loop_ascent_ends (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (deep : deco_core.ccr.Rebreather) (hdeep : LoopValid deep) (c : deco_core.plan.AscentConfig)
    (hv : StartValid m) (out : Slice deco_core.plan.Stop) :
    deco_core.plan.DecoModel.plan_loop_ascent m start deep c out ⦃ outcome out' =>
      (∃ p stops r, deco_core.plan.DecoModel.loop_ascent_planner m start deep c = ok (.Ok p) ∧
        Reported out.val stops r outcome out' ∧
        (callsNeeded c p.depth.val ≤ c.max_iterations.val →
          (∀ more, callsNeeded c p.depth.val ≤ more →
            Plans deco_core.plan.LoopAscentPlanner.step p more out.val.length stops r) ∧
          ((∃ t, r = .Ok t) ∨ r = .Err .BufferTooSmall ∨
            ∃ q q' e, deco_core.plan.LoopAscentPlanner.step q = ok (.Err e, q') ∧
              r = .Err e))) ∨
      (∃ e, deco_core.plan.DecoModel.loop_ascent_planner m start deep c = ok (.Err e) ∧
        outcome = .Err e ∧ out' = out) ⦄ := by
  refine WP.spec_mono (plan_loop_ascent_spec m start deep hdeep c hv out) ?_
  rintro ⟨outcome, out'⟩ h
  simp only [WP.uncurry'] at h ⊢
  rcases h with ⟨p, stops, r, h1, hstarted, hvalid, hplans, hrep⟩ | h
  · exact .inl ⟨p, stops, r, h1, hrep, fun hb =>
      hplans.settled _ (loop_ascent_planner_ends hstarted hvalid) hb⟩
  · exact .inr h

/-- With stops every 3 m and at most 600 minutes each, as the default settings have it, a
plan from 160 m or less takes at most 2585 calls. The default budget is 10,000. -/
theorem callsNeeded_default (c : deco_core.plan.AscentConfig) (depth : ℤ)
    (hi : c.stop_interval.val = 3000000) (hs : c.max_stop_minutes.val = 600)
    (hd : depth ≤ 160000000) : callsNeeded c depth ≤ 2585 := by
  have hfuel : DecoSpec.searchFuel 600 ≤ 22 := by
    have : Nat.clog 2 600 ≤ 10 := Nat.clog_le_of_le_pow (by norm_num)
    unfold DecoSpec.searchFuel; omega
  have hk : stopsAbove c depth ≤ 54 := by
    unfold stopsAbove; rw [hi]; split_ifs <;> omega
  unfold callsNeeded callsPerStop
  rw [hs]
  calc (stopsAbove c depth + 1) * (2 * DecoSpec.searchFuel 600 + 3)
      ≤ (54 + 1) * (2 * 22 + 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2585 := by norm_num

end DecoLink
