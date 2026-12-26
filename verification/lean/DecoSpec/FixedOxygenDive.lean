import DecoSpec.FixedDive
import DecoSpec.FixedOxygenRun

/-! The oxygen clocks over a dive: `charge_slices` and the calls to it in
`src/model.rs`, with `Gas::ppo2` and `Rebreather::loop_ppo2`.

A stay is one exposure. A depth change is up to 64, each at the oxygen pressure in
the middle of its slice; on a loop it is first cut where the loop changes
character. Those slices and cuts are part of the method, not rounding: the real
clocks here are charged over the same slices, at the real pressures. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-! ### Oxygen pressures -/

/-- `Gas::ppo2`. -/
def openPpo2Fx (o2 : ℕ) (ambient : ℤ) : ℤ := portionFx ambient o2

/-- `Rebreather::loop_ppo2`. -/
def loopPpo2Fx (sp : ℤ) (o2 : ℕ) (ambient : ℤ) : ℤ :=
  if o2 = 2 ^ 31 then ambient else max (min sp ambient) (portionFx ambient o2)

noncomputable def openPpo2 (o2 x : ℝ) : ℝ := x * o2

noncomputable def loopPpo2 (sp o2 x : ℝ) : ℝ := max (min sp x) (x * o2)

/-- What the two have in common: the computed pressure is within half a step, and
the ambient pressure's own error, of the real one; and it is no more than the
ambient pressure. -/
def Ppo2OK (f : ℤ → ℤ) (F : ℝ → ℝ) : Prop :=
  (∀ (a : ℤ) (x : ℝ), |(f a : ℝ) / 2 ^ 40 - F x| ≤ 1 / 2 ^ 41 + |(a : ℝ) / 2 ^ 40 - x|) ∧
    ∀ x, 0 ≤ x → F x ≤ x

theorem share_le_one (o2 : ℕ) (ho : o2 ≤ 2 ^ 31) : (o2 : ℝ) / 2 ^ 31 ≤ 1 := by
  rw [div_le_one (by positivity)]
  have h := (Nat.cast_le (α := ℝ)).mpr ho; cast_powers at h; exact h

theorem openPpo2_ok (o2 : ℕ) (ho : o2 ≤ 2 ^ 31) :
    Ppo2OK (openPpo2Fx o2) (openPpo2 ((o2 : ℝ) / 2 ^ 31)) := by
  have ho1 := share_le_one o2 ho
  have ho0 : (0 : ℝ) ≤ (o2 : ℝ) / 2 ^ 31 := by positivity
  refine ⟨fun a x => ?_, fun x hx => mul_le_of_le_one_right hx ho1⟩
  have h1 := portionFx_error a o2
  unfold openPpo2Fx openPpo2
  set r := (o2 : ℝ) / 2 ^ 31
  have h2 : |((portionFx a o2 : ℝ) - a * r) / 2 ^ 40| ≤ 1 / 2 / 2 ^ 40 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have h3 : |((a : ℝ) / 2 ^ 40 - x) * r| ≤ |(a : ℝ) / 2 ^ 40 - x| := by
    rw [abs_mul, abs_of_nonneg ho0]; exact mul_le_of_le_one_right (abs_nonneg _) ho1
  rw [show (portionFx a o2 : ℝ) / 2 ^ 40 - x * r = (portionFx a o2 - a * r) / 2 ^ 40 +
    (a / 2 ^ 40 - x) * r by ring]
  refine (abs_add_le _ _).trans (add_le_add (h2.trans (le_of_eq ?_)) h3)
  norm_num

theorem loopPpo2_ok (sp : ℤ) (o2 : ℕ) (ho : o2 ≤ 2 ^ 31) :
    Ppo2OK (loopPpo2Fx sp o2) (loopPpo2 ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31)) := by
  obtain ⟨h1, h2⟩ := openPpo2_ok o2 ho
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  refine ⟨fun a x => ?_, fun x hx => max_le (min_le_right _ _) (h2 x hx)⟩
  unfold loopPpo2Fx loopPpo2
  have hb : (0 : ℝ) ≤ 1 / 2 ^ 41 := by positivity
  split_ifs with h
  · have : (o2 : ℝ) / 2 ^ 31 = 1 := by rw [h]; norm_num
    rw [this, mul_one, max_eq_right (min_le_right _ _)]
    linarith
  · have h3 : (((max (min sp a) (portionFx a o2) : ℤ)) : ℝ) / 2 ^ 40 =
        max (min ((sp : ℝ) / 2 ^ 40) ((a : ℝ) / 2 ^ 40)) ((portionFx a o2 : ℝ) / 2 ^ 40) := by
      rw [Int.cast_max, Int.cast_min, ← max_div_div_right hu.le, ← min_div_div_right hu.le]
    rw [h3]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (h1 a x))
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by linarith))
    rw [sub_self, abs_zero]; positivity

/-! ### Slices -/

/-- `oxygen_slices`, from the oxygen pressures at the two ends: one slice for each
0.05 bar, from 1 to 64. -/
def slicesFx (from_ to_ : ℤ) : ℕ :=
  min (max (((to_ - from_).natAbs + ((millibarFx 50).toNat - 1)) / (millibarFx 50).toNat) 1) 64

theorem slicesFx_range (p q : ℤ) : 1 ≤ slicesFx p q ∧ slicesFx p q ≤ 64 := by
  unfold slicesFx; exact ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

/-- `charge_slices`: the exposures of a depth change from the stored pressure `a`
to `b`, over a real one from `x` to `y`. -/
noncomputable def sliceExposures (f : ℤ → ℤ) (F : ℝ → ℝ) (a b : ℤ) (x y : ℝ) (t : ℕ) :
    List Exposure :=
  let n := slicesFx (f a) (f b)
  (List.range n).map fun i : ℕ =>
    { stored := f (a + ((b - a) * (2 * i + 1)).tdiv (2 * n))
      real := F (x + (y - x) * ((2 * i + 1) / (2 * n)))
      t := t * (i + 1) / n - t * i / n }

/-- Rounded-down shares of a whole add up to it. -/
theorem shares_sum (t n : ℕ) : ∀ m : ℕ,
    ((List.range m).map fun i => t * (i + 1) / n - t * i / n).sum = t * m / n := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    have : t * m / n ≤ t * (m + 1) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ m))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The slices share out all of the time. -/
theorem sliceExposures_time (f : ℤ → ℤ) (F : ℝ → ℝ) (a b : ℤ) (x y : ℝ) (t : ℕ) :
    ((sliceExposures f F a b x y t).map Exposure.t).sum = t := by
  have hn := (slicesFx_range (f a) (f b)).1
  unfold sliceExposures
  simp only [List.map_map, Function.comp_def]
  generalize slicesFx (f a) (f b) = n at hn
  rw [shares_sum, Nat.mul_div_cancel _ (by omega)]

/-- An exposure close enough for the clocks: everything `Exposure.OK` asks but the
side of the floor. -/
def Exposure.Near (s : Exposure) : Prop :=
  |(s.stored : ℝ) / 2 ^ 40 - s.real| ≤ 1 / 2 ^ 38 ∧ s.real ≤ 16

/-- A quotient that drops its remainder is within one of the real one. -/
theorem tdiv_real (u : ℤ) (d : ℕ) (hd : 0 < d) : |((u.tdiv d : ℤ) : ℝ) - u / d| ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := Int.mul_tdiv_add_tmod u d
  have h2 : |u.tmod d| < d := by
    rw [← Int.natCast_natAbs, Int.natAbs_tmod]
    exact_mod_cast Nat.mod_lt _ (by simpa using hd)
  have h1' : (d : ℝ) * (u.tdiv d : ℤ) + (u.tmod d : ℤ) = u := by exact_mod_cast h1
  have h2' : |((u.tmod d : ℤ) : ℝ)| ≤ d := by exact_mod_cast h2.le
  rw [show ((u.tdiv d : ℤ) : ℝ) - u / d = -((u.tmod d : ℤ) : ℝ) / d by
    rw [← h1']; field_simp; ring, abs_div, abs_neg, abs_of_pos hdR, div_le_one hdR]
  exact h2'

/-- Slices between two pressures each within a step and a half of the real one. -/
theorem sliceExposures_near (f : ℤ → ℤ) (F : ℝ → ℝ) (hf : Ppo2OK f F) (a b : ℤ) (x y : ℝ) (t : ℕ)
    (hx : |(a : ℝ) / 2 ^ 40 - x| ≤ 3 / 2 ^ 41) (hy : |(b : ℝ) / 2 ^ 40 - y| ≤ 3 / 2 ^ 41)
    (hx0 : 0 ≤ x ∧ x ≤ 16) (hy0 : 0 ≤ y ∧ y ≤ 16) :
    ∀ s ∈ sliceExposures f F a b x y t, s.Near := by
  intro s hs
  have hn := (slicesFx_range (f a) (f b)).1
  unfold sliceExposures at hs
  simp only at hs
  generalize slicesFx (f a) (f b) = n at hn hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_range] at hi
  have hnR : (0 : ℝ) < 2 * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hiR : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  set w := (2 * (i : ℝ) + 1) / (2 * n) with hw
  have w0 : 0 ≤ w := by positivity
  have w1 : w ≤ 1 := by rw [hw, div_le_one hnR]; linarith
  have hm0 : 0 ≤ x + (y - x) * w := by nlinarith [hx0.1, hy0.1]
  have hm1 : x + (y - x) * w ≤ 16 := by nlinarith [hx0.2, hy0.2]
  refine ⟨?_, (hf.2 _ hm0).trans hm1⟩
  refine (hf.1 _ _).trans ?_
  have hd := tdiv_real ((b - a) * (2 * i + 1)) (2 * n) (by omega)
  rw [show (((2 * n : ℕ) : ℤ)) = 2 * (n : ℤ) by push_cast; ring] at hd
  set q := ((b - a) * (2 * (i : ℤ) + 1)).tdiv (2 * n)
  have hd' : |((q : ℝ) - (b - a) * w) / 2 ^ 40| ≤ 1 / 2 ^ 40 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_of_eq_of_le ?_ hd
    congr 1; rw [hw]; push_cast; ring
  have hends : |((a : ℝ) / 2 ^ 40 - x) * (1 - w) + (b / 2 ^ 40 - y) * w| ≤ 3 / 2 ^ 41 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (by linarith : 0 ≤ 1 - w)]
    calc _ ≤ 3 / 2 ^ 41 * (1 - w) + 3 / 2 ^ 41 * w :=
          add_le_add (mul_le_mul_of_nonneg_right hx (by linarith)) (mul_le_mul_of_nonneg_right hy w0)
      _ = 3 / 2 ^ 41 := by ring
  have h1 : |((a + q : ℤ) : ℝ) / 2 ^ 40 - (x + (y - x) * w)| ≤ 1 / 2 ^ 40 + 3 / 2 ^ 41 := by
    rw [show ((a + q : ℤ) : ℝ) / 2 ^ 40 - (x + (y - x) * w) = (q - (b - a) * w) / 2 ^ 40 +
      ((a / 2 ^ 40 - x) * (1 - w) + (b / 2 ^ 40 - y) * w) by push_cast; ring]
    exact (abs_add_le _ _).trans (add_le_add hd' hends)
  refine (add_le_add le_rfl h1).trans ?_
  norm_num

/-! ### A depth change on a loop -/

/-- The real pressure `s` milliseconds into a leg of `t`. -/
noncomputable def realLeg (x y : ℝ) (t s : ℕ) : ℝ := x + (y - x) * (s / t)

/-- One turn of the loop over the cuts, as `loopCut`: the exposures so far, the
pressure reached and the milliseconds gone by. -/
noncomputable def loopCutExposures (f : ℤ → ℤ) (F : ℝ → ℝ) (a₁ a₂ : ℤ) (x y : ℝ) (t : ℕ)
    (state : List Exposure × ℤ × ℕ) (cut : ℤ) : List Exposure × ℤ × ℕ :=
  if (state.2.1 < cut ∧ cut < a₂) ∨ (cut < state.2.1 ∧ a₂ < cut) then
    let when_ := cutTime a₁ a₂ cut t state.2.2
    let reached := legPressure a₁ a₂ t when_
    (state.1 ++ sliceExposures f F state.2.1 reached (realLeg x y t state.2.2)
      (realLeg x y t when_) (when_ - state.2.2), reached, when_)
  else state

/-- `ramp_loop_unchecked`: a depth change on a loop with boundaries at `cs` and `cd`. -/
noncomputable def loopLegExposures (f : ℤ → ℤ) (F : ℝ → ℝ) (cs cd a₁ a₂ : ℤ) (x y : ℝ) (t : ℕ) :
    List Exposure :=
  if a₁ = a₂ then [{ stored := f a₁, real := F x, t := t }]
  else
    let cuts := if a₁ < a₂ then [cs, cd] else [cd, cs]
    let state := cuts.foldl (loopCutExposures f F a₁ a₂ x y t) ([], a₁, 0)
    state.1 ++ sliceExposures f F state.2.1 a₂ (realLeg x y t state.2.2) y (t - state.2.2)

/-- What every turn keeps: the exposures so far are close and take the time gone by,
and the pressure reached is the leg's at that time. -/
def LegState (a₁ a₂ : ℤ) (t : ℕ) (state : List Exposure × ℤ × ℕ) : Prop :=
  (∀ s ∈ state.1, s.Near) ∧ (state.1.map Exposure.t).sum = state.2.2 ∧ state.2.2 ≤ t ∧
    state.2.1 = legPressure a₁ a₂ t state.2.2

theorem legPressure_real (a₁ a₂ : ℤ) (x y : ℝ) (t s : ℕ) (ht : 0 < t) (ht1 : t ≤ 2 ^ 26) (hs : s ≤ t)
    (hd : |((a₂ - a₁ : ℤ) : ℝ)| ≤ 2 ^ 45) (hx : |(a₁ : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 41)
    (hy : |(a₂ : ℝ) / 2 ^ 40 - y| ≤ 1 / 2 ^ 41) (hx0 : 0 ≤ x ∧ x ≤ 16) (hy0 : 0 ≤ y ∧ y ≤ 16) :
    |(legPressure a₁ a₂ t s : ℝ) / 2 ^ 40 - realLeg x y t s| ≤ 3 / 2 ^ 41 ∧
      0 ≤ realLeg x y t s ∧ realLeg x y t s ≤ 16 := by
  have h1 := legPressure_error a₁ a₂ t s ht (by omega) hs hd
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hsR : (s : ℝ) ≤ t := by exact_mod_cast hs
  unfold realLeg
  set w := (s : ℝ) / t
  have w0 : 0 ≤ w := by positivity
  have w1 : w ≤ 1 := by rw [div_le_one htR]; exact hsR
  refine ⟨?_, by nlinarith [hx0.1, hy0.1], by nlinarith [hx0.2, hy0.2]⟩
  set P := (legPressure a₁ a₂ t s : ℝ)
  have h2 : |(P - (a₁ + ((a₂ - a₁ : ℤ) : ℝ) * w)) / 2 ^ 40| ≤ 1 / 2 ^ 40 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 40)]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have h3 : |((a₁ : ℝ) / 2 ^ 40 - x) * (1 - w) + (a₂ / 2 ^ 40 - y) * w| ≤ 1 / 2 ^ 41 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (by linarith : 0 ≤ 1 - w)]
    calc _ ≤ 1 / 2 ^ 41 * (1 - w) + 1 / 2 ^ 41 * w :=
          add_le_add (mul_le_mul_of_nonneg_right hx (by linarith)) (mul_le_mul_of_nonneg_right hy w0)
      _ = 1 / 2 ^ 41 := by ring
  rw [show P / 2 ^ 40 - (x + (y - x) * w) = (P - (a₁ + ((a₂ - a₁ : ℤ) : ℝ) * w)) / 2 ^ 40 +
    ((a₁ / 2 ^ 40 - x) * (1 - w) + (a₂ / 2 ^ 40 - y) * w) by push_cast; ring]
  refine ((abs_add_le _ _).trans (add_le_add h2 h3)).trans ?_
  norm_num

/-- A depth change on a loop: every exposure is close, and together they take all of
the leg's time. -/
theorem loopLeg_ok (f : ℤ → ℤ) (F : ℝ → ℝ) (hf : Ppo2OK f F) (cs cd a₁ a₂ : ℤ) (x y : ℝ) (t : ℕ)
    (ht : 0 < t) (ht1 : t ≤ 2 ^ 26) (hd : |((a₂ - a₁ : ℤ) : ℝ)| ≤ 2 ^ 45)
    (hx : |(a₁ : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 41) (hy : |(a₂ : ℝ) / 2 ^ 40 - y| ≤ 1 / 2 ^ 41)
    (hx0 : 0 ≤ x ∧ x ≤ 16) (hy0 : 0 ≤ y ∧ y ≤ 16) :
    (∀ s ∈ loopLegExposures f F cs cd a₁ a₂ x y t, s.Near) ∧
      ((loopLegExposures f F cs cd a₁ a₂ x y t).map Exposure.t).sum = t := by
  have leg := fun s hs => legPressure_real a₁ a₂ x y t s ht ht1 hs hd hx hy hx0 hy0
  have hstep : ∀ (state : List Exposure × ℤ × ℕ) (cut : ℤ), LegState a₁ a₂ t state →
      LegState a₁ a₂ t (loopCutExposures f F a₁ a₂ x y t state cut) := by
    intro state cut h
    obtain ⟨h1, h2, h3, h4⟩ := h
    unfold loopCutExposures
    split_ifs with hc
    · obtain ⟨c1, c2, -⟩ := cutTime_near a₁ a₂ cut t state.2.2 ht ht1 h3 hd (by
        unfold Between; rw [← h4]; exact hc.imp id And.symm)
      set when_ := cutTime a₁ a₂ cut t state.2.2
      refine ⟨fun s hs => ?_, ?_, c2, rfl⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact h1 s hs
        · obtain ⟨p1, p2⟩ := leg _ h3
          obtain ⟨q1, q2⟩ := leg _ c2
          rw [← h4] at p1
          exact sliceExposures_near f F hf _ _ _ _ _ p1 q1 p2 q2 s hs
      · simp only [List.map_append, List.sum_append, sliceExposures_time, h2]
        omega
    · exact ⟨h1, h2, h3, h4⟩
  have h31 : (1 : ℝ) / 2 ^ 41 ≤ 3 / 2 ^ 41 := by norm_num
  unfold loopLegExposures
  by_cases heq : a₁ = a₂
  · rw [ite_eq_left heq]
    refine ⟨fun s hs => ?_, by simp⟩
    rw [List.mem_singleton] at hs
    subst hs
    refine ⟨(hf.1 _ _).trans ((add_le_add le_rfl hx).trans (by norm_num)),
      (hf.2 x hx0.1).trans hx0.2⟩
  · rw [ite_eq_right heq]
    have h0 : LegState a₁ a₂ t ([], a₁, 0) :=
      ⟨by simp, by simp, Nat.zero_le _, (legPressure_start a₁ a₂ t ht (by omega)).symm⟩
    have hfold : ∀ (cuts : List ℤ) (state : List Exposure × ℤ × ℕ), LegState a₁ a₂ t state →
        LegState a₁ a₂ t (cuts.foldl (loopCutExposures f F a₁ a₂ x y t) state) := by
      intro cuts
      induction cuts with
      | nil => intro state h; exact h
      | cons c rest ih => intro state h; exact ih _ (hstep state c h)
    obtain ⟨h1, h2, h3, h4⟩ := hfold (if a₁ < a₂ then [cs, cd] else [cd, cs]) _ h0
    simp only
    generalize List.foldl (loopCutExposures f F a₁ a₂ x y t) ([], a₁, 0)
      (if a₁ < a₂ then [cs, cd] else [cd, cs]) = state at h1 h2 h3 h4
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases List.mem_append.mp hs with hs | hs
      · exact h1 s hs
      · obtain ⟨p1, p2⟩ := leg _ h3
        rw [← h4] at p1
        exact sliceExposures_near f F hf _ _ _ _ _ p1 (hy.trans h31) p2 hy0 s hs
    · rw [List.map_append, List.sum_append, sliceExposures_time, h2]; omega

/-! ### A dive -/

/-- The exposures the model charges for one segment of a dive, each with the real
pressure it stands for. -/
noncomputable def segmentExposures (surface : ℤ) (mpb : ℕ) : Segment → List Exposure
  | .stay d o2 _ t =>
    [{ stored := openPpo2Fx o2 (ambientFx surface mpb d)
       real := openPpo2 ((o2 : ℝ) / 2 ^ 31) (realAmbient surface mpb d), t := t }]
  | .move d₁ d₂ o2 _ t =>
    sliceExposures (openPpo2Fx o2) (openPpo2 ((o2 : ℝ) / 2 ^ 31)) (ambientFx surface mpb d₁)
      (ambientFx surface mpb d₂) (realAmbient surface mpb d₁) (realAmbient surface mpb d₂) t
  | .loopStay d sp o2 _ t =>
    [{ stored := loopPpo2Fx sp o2 (ambientFx surface mpb d)
       real := loopPpo2 ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) (realAmbient surface mpb d), t := t }]
  | .loopMove d₁ d₂ sp o2 _ t =>
    loopLegExposures (loopPpo2Fx sp o2) (loopPpo2 ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31))
      (shallowCutFx sp) (deepCutFx sp o2) (ambientFx surface mpb d₁) (ambientFx surface mpb d₂)
      (realAmbient surface mpb d₁) (realAmbient surface mpb d₂) t

/-- A segment's exposures are close to the real ones, and take its whole time. -/
theorem segmentExposures_ok (surface : ℤ) (mpb : ℕ) (W : ℝ) (hm : 0 < mpb) (hs : 0 ≤ surface)
    (seg : Segment) (hok : SegmentOK surface mpb W seg) :
    (∀ s ∈ segmentExposures surface mpb seg, s.Near) ∧
      ((segmentExposures surface mpb seg).map Exposure.t).sum = seg.duration := by
  have amb := fun d hd => depth_ambient surface d mpb hm hs hd
  have range : ∀ d, DepthOK surface mpb d →
      0 ≤ realAmbient surface mpb d ∧ realAmbient surface mpb d ≤ 16 := by
    intro d hd
    have h1 : (0 : ℝ) ≤ d := by exact_mod_cast hd.1
    have h2 : (0 : ℝ) ≤ surface := by exact_mod_cast hs
    exact ⟨by unfold realAmbient; positivity, hd.2⟩
  have h31 : (1 : ℝ) / 2 ^ 41 ≤ 3 / 2 ^ 41 := by norm_num
  have one : ∀ (f : ℤ → ℤ) (F : ℝ → ℝ) (d : ℤ) (t : ℕ), Ppo2OK f F → DepthOK surface mpb d →
      (Exposure.mk (f (ambientFx surface mpb d)) (F (realAmbient surface mpb d)) t).Near := by
    intro f F d t hf hd
    exact ⟨(hf.1 _ _).trans ((add_le_add le_rfl (amb d hd).1).trans (by norm_num)),
      (hf.2 _ (range d hd).1).trans (range d hd).2⟩
  cases seg with
  | stay d o2 he t =>
    obtain ⟨hd, hsum, -⟩ := hok
    refine ⟨fun s h => ?_, by simp [segmentExposures, Segment.duration]⟩
    rw [segmentExposures, List.mem_singleton] at h
    subst h
    exact one _ _ d t (openPpo2_ok o2 (by omega)) hd
  | move d₁ d₂ o2 he t =>
    obtain ⟨h1, h2, hsum, -⟩ := hok
    exact ⟨sliceExposures_near _ _ (openPpo2_ok o2 (by omega)) _ _ _ _ t ((amb d₁ h1).1.trans h31)
      ((amb d₂ h2).1.trans h31) (range d₁ h1) (range d₂ h2), sliceExposures_time _ _ _ _ _ _ t⟩
  | loopStay d sp o2 he t =>
    obtain ⟨hd, ⟨-, -, -, hsum⟩, -⟩ := hok
    refine ⟨fun s h => ?_, by simp [segmentExposures, Segment.duration]⟩
    rw [segmentExposures, List.mem_singleton] at h
    subst h
    exact one _ _ d t (loopPpo2_ok sp o2 (by omega)) hd
  | loopMove d₁ d₂ sp o2 he t =>
    obtain ⟨h1, h2, ⟨-, -, -, hsum⟩, ht0, ht, -⟩ := hok
    obtain ⟨a1, a2, a3⟩ := amb d₁ h1
    obtain ⟨b1, b2, b3⟩ := amb d₂ h2
    refine loopLeg_ok _ _ (loopPpo2_ok sp o2 (by omega)) _ _ _ _ _ _ t ht0 ht ?_ a1 b1
      (range d₁ h1) (range d₂ h2)
    have h : |ambientFx surface mpb d₂ - ambientFx surface mpb d₁| ≤ 2 ^ 45 := by
      rw [abs_le]; constructor <;> omega
    exact_mod_cast h

/-- Both oxygen clocks after a dive, against the real ones charged over the same
slices. The dive may start with clocks `cns₀` and `otu₀` within `e` of real ones.

`hside` asks that no exposure is so close to half a bar that the stored pressure
and the real one fall on different sides of it: there the real CNS clock itself
jumps between charging and recovering. `C` bounds the real CNS clock. -/
theorem dive_clocks (surface : ℤ) (mpb : ℕ) (W : ℝ) (hm : 0 < mpb) (hs : 0 ≤ surface)
    (segs : List Segment) (hok : ∀ s ∈ segs, SegmentOK surface mpb W s)
    (cns₀ otu₀ : ℤ) (R O e C : ℝ) (hc0 : 0 ≤ cns₀) (ho0 : 0 ≤ otu₀) (hR : 0 ≤ R) (hO : 0 ≤ O)
    (hcR : |(cns₀ : ℝ) / 2 ^ 40 - R| ≤ e) (hoO : |(otu₀ : ℝ) / 2 ^ 40 - O| ≤ e) :
    let l := segs.flatMap (segmentExposures surface mpb)
    (∀ s ∈ l, s.stored ≤ oxygenFloorFx ↔ s.real ≤ 1 / 2) →
    (C ≤ 2 ^ 22 → R + (l.map fun s => cnsAdded s.real s.t).sum ≤ C →
      e + (l.map (cnsBudget C)).sum ≤ 1 →
      |((runExposures (fun s => cnsStepFx s.stored s.t) l cns₀ : ℤ) : ℝ) / 2 ^ 40 -
        runExposures (fun s => cnsStep s.real s.t) l R| ≤ e + (l.map (cnsBudget C)).sum) ∧
    (O + (l.map fun s => otuAdded s.real s.t).sum ≤ 2 ^ 22 → e + (l.map otuBudget).sum ≤ 1 →
      |((runExposures (fun s => otuStepFx s.stored s.t) l otu₀ : ℤ) : ℝ) / 2 ^ 40 -
        runExposures (fun s => otuStep s.real s.t) l O| ≤ e + (l.map otuBudget).sum) := by
  intro l hside
  have hall : ∀ s ∈ l, s.OK := by
    intro s h
    obtain ⟨seg, h1, h2⟩ := List.mem_flatMap.mp h
    have := (segmentExposures_ok surface mpb W hm hs seg (hok seg h1)).1 s h2
    exact ⟨this.1, hside s h, this.2⟩
  exact ⟨fun hC hRC he => cnsRun_close C hC l cns₀ R e hall hc0 hR hcR hRC he,
    fun hOC he => otuRun_close l otu₀ O e hall ho0 hO hoO hOC he⟩

end DecoSpec
