import DecoSpec.FixedLegRun

/-! A dive as a list of segments, run in fixed point.

The dive is stated the way the library's API takes it: stays at a depth, moves
between two depths, and holds and depth changes on a rebreather loop, each on a
gas for a duration. Inputs are the integers the API stores: depths in
micrometres, setpoints in steps of `2^-40` bar, fractions in steps of `2^-31`,
durations in milliseconds.

The real model runs the tissue equation (`tensionRun`) with the real inspired
pressure along each segment (`realInput`). The computed model is the code's,
path for path. `run_close` bounds the difference after any list of segments: the
larger of the starting difference and the inspired pressure's own rounding, plus
each segment's budget. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- One segment of a dive. -/
inductive Segment
  | stay (depth : ℤ) (o2 he t : ℕ)
  | move (depth₁ depth₂ : ℤ) (o2 he t : ℕ)
  /-- A hold on a rebreather loop at setpoint `sp`, diluent `o2`/`he`. -/
  | loopStay (depth sp : ℤ) (o2 he t : ℕ)
  /-- A depth change on a rebreather loop. -/
  | loopMove (depth₁ depth₂ sp : ℤ) (o2 he t : ℕ)

def Segment.duration : Segment → ℕ
  | .stay _ _ _ t | .move _ _ _ _ t | .loopStay _ _ _ _ t | .loopMove _ _ _ _ _ t => t

/-- The real ambient pressure at a depth, in bar. -/
noncomputable def realAmbient (surface : ℤ) (mpb : ℕ) (depth : ℤ) : ℝ :=
  surface / 2 ^ 40 + depth / mpb

/-- The real inspired pressure of one gas, `τ` minutes into a segment. -/
noncomputable def realInput (surface : ℤ) (mpb : ℕ) (helium : Bool) : Segment → ℝ → ℝ
  | .stay d o2 he _, _ =>
    realFraction helium ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) *
      (realAmbient surface mpb d - 627 / 10000)
  | .move d₁ d₂ o2 he t, τ =>
    realFraction helium ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) *
      (realAmbient surface mpb d₁ + (realAmbient surface mpb d₂ - realAmbient surface mpb d₁) *
        (τ / minutes t) - 627 / 10000)
  | .loopStay d sp o2 he _, _ =>
    realLoopAt ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) helium
      (realAmbient surface mpb d)
  | .loopMove d₁ d₂ sp o2 he t, τ =>
    realLoopAt ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) helium
      (realAmbient surface mpb d₁ + (realAmbient surface mpb d₂ - realAmbient surface mpb d₁) *
        (τ / minutes t))

/-- One segment of the real model, for one gas in a compartment of half-time `h`
milliseconds. -/
noncomputable def realStep (surface : ℤ) (mpb h : ℕ) (helium : Bool) (s : Segment) (T : ℝ) : ℝ :=
  tensionRun T (realInput surface mpb helium s) (msRate h) (minutes s.duration)

/-- One segment as the code computes it. -/
def segmentFx (surface : ℤ) (mpb h : ℕ) (helium : Bool) : Segment → ℤ → ℤ
  | .stay d o2 he t, P =>
    let inspired := inspiredFx (ambientFx surface mpb d) (gasShare helium o2 he)
    fxStep P inspired inspired t h
  | .move d₁ d₂ o2 he t, P =>
    fxStep P (inspiredFx (ambientFx surface mpb d₁) (gasShare helium o2 he))
      (inspiredFx (ambientFx surface mpb d₂) (gasShare helium o2 he)) t h
  | .loopStay d sp o2 he t, P => loopHold sp o2 he helium h P (ambientFx surface mpb d) t
  | .loopMove d₁ d₂ sp o2 he t, P =>
    loopRamp sp o2 he helium h P (ambientFx surface mpb d₁) (ambientFx surface mpb d₂) t

/-- Run a list of segments from a starting tension. -/
def runDive {α : Type} (step : Segment → α → α) : List Segment → α → α
  | [], T => T
  | s :: rest, T => runDive step rest (step s T)

/-- How far a segment's computed inspired pressure may be from the real one. Such
an error does not add up from one segment to the next. -/
noncomputable def segmentFloor : Segment → ℝ
  | .stay .. | .move .. => 1 / 2 ^ 39
  | .loopStay .. | .loopMove .. => 1 / 2 ^ 26

/-- How much a segment can add to the difference between computed and real
tensions. `W` bounds the rate of depth changes on a loop, in bar a minute. -/
noncomputable def segmentBudget (W : ℝ) : Segment → ℝ
  | .stay _ _ _ t | .loopStay _ _ _ _ t => holdBudget t
  | .move _ _ _ _ t => rampBudget t
  | .loopMove _ _ _ _ _ t => 3 * pieceBudget W t

/-- A depth the model accepts: not above the surface, and at most 16 bar. -/
def DepthOK (surface : ℤ) (mpb : ℕ) (d : ℤ) : Prop := 0 ≤ d ∧ realAmbient surface mpb d ≤ 16

/-- A setpoint up to 8 bar, and a diluent of at most half oxygen. -/
def LoopOK (sp : ℤ) (o2 he : ℕ) : Prop :=
  0 ≤ sp ∧ sp ≤ 2 ^ 43 ∧ o2 ≤ 2 ^ 30 ∧ o2 + he ≤ 2 ^ 31

/-- The domain a segment must lie in: accepted depths, a valid gas, and a
duration up to `2^50` milliseconds; for a depth change on a loop from one to
`2^26` milliseconds (eighteen hours), no faster than `W` bar a minute. -/
def SegmentOK (surface : ℤ) (mpb : ℕ) (W : ℝ) : Segment → Prop
  | .stay d o2 he t => DepthOK surface mpb d ∧ o2 + he ≤ 2 ^ 31 ∧ t ≤ 2 ^ 50
  | .move d₁ d₂ o2 he t =>
    DepthOK surface mpb d₁ ∧ DepthOK surface mpb d₂ ∧ o2 + he ≤ 2 ^ 31 ∧ t ≤ 2 ^ 50
  | .loopStay d sp o2 he t => DepthOK surface mpb d ∧ LoopOK sp o2 he ∧ t ≤ 2 ^ 50
  | .loopMove d₁ d₂ sp o2 he t =>
    DepthOK surface mpb d₁ ∧ DepthOK surface mpb d₂ ∧ LoopOK sp o2 he ∧ 0 < t ∧ t ≤ 2 ^ 26 ∧
      |realAmbient surface mpb d₂ - realAmbient surface mpb d₁| ≤ W * minutes t

theorem segmentBudget_nonneg (W : ℝ) (hW : 0 ≤ W) (s : Segment) : 0 ≤ segmentBudget W s := by
  have h : ∀ t, 0 ≤ pieceBudget W t := fun t => by
    have := rampBudget_nonneg t
    unfold pieceBudget; positivity
  cases s <;> simp only [segmentBudget]
  · exact holdBudget_nonneg _
  · exact rampBudget_nonneg _
  · exact holdBudget_nonneg _
  · linarith [h ‹_›]

/-- The loop never delivers a negative pressure, nor more than the ambient one. -/
theorem realLoopAt_range (sp o2 he : ℝ) (helium : Bool) (hsp0 : 0 ≤ sp) (hhe : 0 ≤ he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) (X : ℝ) (hX : 0 ≤ X) :
    0 ≤ realLoopAt sp o2 he helium X ∧ realLoopAt sp o2 he helium X ≤ X := by
  rw [realLoopAt_eq_minmax sp o2 he helium hsp0 hhe hsum ho0 ho1]
  have hF : 0 ≤ realFraction helium o2 he ∧ realFraction helium o2 he ≤ 1 := by
    cases helium <;> simp only [realFraction, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith
  have hm : max (X - 627 / 10000) 0 ≤ X := max_le (by linarith) hX
  have hm0 := le_max_right (X - 627 / 10000) 0
  exact ⟨le_min (mul_nonneg hF.1 hm0) (le_max_left _ _),
    (min_le_left _ _).trans ((mul_le_of_le_one_left hm0 hF.2).trans hm)⟩

theorem realLoopAt_cont (sp o2 he : ℝ) (helium : Bool) (hsp0 : 0 ≤ sp) (hhe : 0 ≤ he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun τ => realLoopAt sp o2 he helium (f τ)) :=
  (realLoopAt_continuous sp o2 he helium hsp0 hhe hsum ho0 ho1).comp hf

/-- The computed ambient pressure at an accepted depth. -/
theorem depth_ambient (surface d : ℤ) (mpb : ℕ) (hm : 0 < mpb) (hs : 0 ≤ surface)
    (hd : DepthOK surface mpb d) :
    |(ambientFx surface mpb d : ℝ) / 2 ^ 40 - realAmbient surface mpb d| ≤ 1 / 2 ^ 41 ∧
      0 ≤ ambientFx surface mpb d ∧ ambientFx surface mpb d ≤ 17 * 2 ^ 40 := by
  obtain ⟨hd0, hd1⟩ := hd
  have hmR : (0 : ℝ) < mpb := by exact_mod_cast hm
  have hsR : (0 : ℝ) ≤ surface := by exact_mod_cast hs
  have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd0
  have hs40 : (0 : ℝ) ≤ (surface : ℝ) / 2 ^ 40 := by positivity
  have hfit : d ≤ 2 ^ 20 * mpb := by
    unfold realAmbient at hd1
    have h1 : (d : ℝ) ≤ 16 * mpb := (div_le_iff₀ hmR).mp (by linarith)
    have h2 : d ≤ 16 * mpb := by exact_mod_cast h1
    omega
  have he := ambientFx_error surface d mpb hd0 hfit hm
  refine ⟨he, ?_, ?_⟩
  · unfold ambientFx waterPressureFx
    have : 0 ≤ d.sign := Int.sign_nonneg_iff.mpr hd0
    positivity
  · have h1 : (ambientFx surface mpb d : ℝ) / 2 ^ 40 ≤ 17 := by
      have := (abs_le.mp he).2
      have h2 : (1 : ℝ) / 2 ^ 41 ≤ 1 := by norm_num
      unfold realAmbient at hd1; linarith
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 40)).mp h1
    exact_mod_cast h2

/-- The computed inspired pressure of an open-circuit gas. -/
theorem inspired_close (a : ℤ) (X : ℝ) (helium : Bool) (o2 he : ℕ) (hsum : o2 + he ≤ 2 ^ 31)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 17 * 2 ^ 40) (ha : |(a : ℝ) / 2 ^ 40 - X| ≤ 1 / 2 ^ 41) :
    |(inspiredFx a (gasShare helium o2 he) : ℝ) / 2 ^ 40 -
      realFraction helium ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) * (X - 627 / 10000)| ≤
        1 / 2 ^ 39 ∧
      -(2 * 2 ^ 40) ≤ (inspiredFx a (gasShare helium o2 he) : ℝ) ∧
      (inspiredFx a (gasShare helium o2 he) : ℝ) ≤ 17 * 2 ^ 40 + 1 := by
  have hle := gasShare_le helium o2 he hsum
  have h1 := inspiredFx_error a _ hle
  have hvv : vapourFx = 68939379062 := rfl
  have l1 : (-(2 * 2 ^ 40) + 1 : ℤ) ≤ a - vapourFx := by omega
  have l2 : a - vapourFx ≤ (17 * 2 ^ 40 : ℤ) := by omega
  have l1' : -(2 * 2 ^ 40) + 1 ≤ (a : ℝ) - vapourFx := by exact_mod_cast l1
  have l2' : (a : ℝ) - vapourFx ≤ 17 * 2 ^ 40 := by exact_mod_cast l2
  have hr := inspiredFx_range a _ hle _ _ (by norm_num) (by positivity) l1' l2'
  refine ⟨?_, by linarith [hr.1], hr.2⟩
  have hf0 : (0 : ℝ) ≤ (gasShare helium o2 he : ℝ) / 2 ^ 31 := by positivity
  have hf1 : (gasShare helium o2 he : ℝ) / 2 ^ 31 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h := (Nat.cast_le (α := ℝ)).mpr hle; cast_powers at h; exact h
  rw [← gasShare_real helium o2 he hsum]
  set f := (gasShare helium o2 he : ℝ) / 2 ^ 31
  have h2 : |f * ((a : ℝ) / 2 ^ 40 - X)| ≤ 1 * (1 / 2 ^ 41) := by
    rw [abs_mul, abs_of_nonneg hf0]; exact mul_le_mul hf1 ha (abs_nonneg _) (by norm_num)
  have := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [show ∀ I : ℝ, I - f * (X - 627 / 10000) = I - f * ((a : ℝ) / 2 ^ 40 - 627 / 10000) +
    f * ((a : ℝ) / 2 ^ 40 - X) from fun I => by ring]
  exact this.trans (by norm_num)

/-- The domain of the whole model: a site, a half-time and a rate. -/
structure SiteOK (surface : ℤ) (mpb h : ℕ) (W : ℝ) : Prop where
  scale : 0 < mpb
  surface : (627 : ℝ) / 10000 ≤ (surface : ℝ) / 2 ^ 40
  short : 60000 ≤ h
  long : h ≤ 2 ^ 26
  rate : 0 ≤ W

/-- The real inspired pressure is continuous and stays between nothing and 16 bar. -/
theorem realInput_ok (surface : ℤ) (mpb h : ℕ) (W : ℝ) (helium : Bool) (s : Segment)
    (hsite : SiteOK surface mpb h W) (hok : SegmentOK surface mpb W s) :
    Continuous (realInput surface mpb helium s) ∧ ∀ τ ∈ Set.Icc 0 (minutes s.duration),
      0 ≤ realInput surface mpb helium s τ ∧ realInput surface mpb helium s τ ≤ 16 := by
  have hmR : (0 : ℝ) < mpb := by exact_mod_cast hsite.scale
  have low : ∀ d, DepthOK surface mpb d → 627 / 10000 ≤ realAmbient surface mpb d := by
    intro d hd
    have h0 : (0 : ℝ) ≤ d := by exact_mod_cast hd.1
    have : (0 : ℝ) ≤ (d : ℝ) / mpb := by positivity
    unfold realAmbient; linarith [hsite.surface]
  have shares : ∀ o2 he : ℕ, o2 + he ≤ 2 ^ 31 →
      0 ≤ (o2 : ℝ) / 2 ^ 31 ∧ 0 ≤ (he : ℝ) / 2 ^ 31 ∧ (o2 : ℝ) / 2 ^ 31 + he / 2 ^ 31 ≤ 1 := by
    intro o2 he hsum
    have h := (Nat.cast_le (α := ℝ)).mpr hsum; cast_powers at h
    exact ⟨by positivity, by positivity, by rw [← add_div, div_le_one (by positivity)]; exact h⟩
  have frac : ∀ o2 he : ℕ, o2 + he ≤ 2 ^ 31 →
      0 ≤ realFraction helium ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) ∧
        realFraction helium ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) ≤ 1 := by
    intro o2 he hsum
    obtain ⟨a, b, c⟩ := shares o2 he hsum
    cases helium <;> simp only [realFraction, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith
  have half : ∀ o2 : ℕ, o2 ≤ 2 ^ 30 → (o2 : ℝ) / 2 ^ 31 ≤ 1 / 2 := by
    intro o2 ho
    have h := (Nat.cast_le (α := ℝ)).mpr ho; cast_powers at h
    rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ^ 30 = 1 / 2 * 2 ^ 31 by norm_num]
  have setp : ∀ sp : ℤ, 0 ≤ sp → (0 : ℝ) ≤ (sp : ℝ) / 2 ^ 40 := by
    intro sp h
    have : (0 : ℝ) ≤ sp := by exact_mod_cast h
    positivity
  -- A pressure on the way from one accepted depth to another.
  have between : ∀ (d₁ d₂ : ℤ) (t : ℕ) (τ : ℝ), DepthOK surface mpb d₁ → DepthOK surface mpb d₂ →
      τ ∈ Set.Icc 0 (minutes t) →
      627 / 10000 ≤ realAmbient surface mpb d₁ + (realAmbient surface mpb d₂ -
        realAmbient surface mpb d₁) * (τ / minutes t) ∧
      realAmbient surface mpb d₁ + (realAmbient surface mpb d₂ -
        realAmbient surface mpb d₁) * (τ / minutes t) ≤ 16 := by
    intro d₁ d₂ t τ h1 h2 hτ
    have g0 : 0 ≤ τ / minutes t := div_nonneg hτ.1 (minutes_nonneg t)
    have g1 : τ / minutes t ≤ 1 := div_le_one_of_le₀ hτ.2 (minutes_nonneg t)
    have a1 := low d₁ h1
    have a2 := low d₂ h2
    have b1 := h1.2
    have b2 := h2.2
    constructor <;> nlinarith
  have prod : ∀ F X : ℝ, 0 ≤ F → F ≤ 1 → 627 / 10000 ≤ X → X ≤ 16 →
      0 ≤ F * (X - 627 / 10000) ∧ F * (X - 627 / 10000) ≤ 16 := by
    intro F X h0 h1 h2 h3
    constructor
    · exact mul_nonneg h0 (by linarith)
    · nlinarith
  cases s with
  | stay d o2 he t =>
    obtain ⟨hd, hsum, -⟩ := hok
    obtain ⟨f0, f1⟩ := frac o2 he hsum
    exact ⟨by unfold realInput; fun_prop, fun τ _ => prod _ _ f0 f1 (low d hd) hd.2⟩
  | move d₁ d₂ o2 he t =>
    obtain ⟨h1, h2, hsum, -⟩ := hok
    obtain ⟨f0, f1⟩ := frac o2 he hsum
    exact ⟨by unfold realInput; fun_prop, fun τ hτ =>
      prod _ _ f0 f1 (between d₁ d₂ t τ h1 h2 hτ).1 (between d₁ d₂ t τ h1 h2 hτ).2⟩
  | loopStay d sp o2 he t =>
    obtain ⟨hd, ⟨hsp, -, ho, hsum⟩, -⟩ := hok
    obtain ⟨a, b, c⟩ := shares o2 he hsum
    refine ⟨by unfold realInput; fun_prop, fun τ _ => ?_⟩
    have := realLoopAt_range _ _ _ helium (setp sp hsp) b c a (half o2 ho) (realAmbient surface mpb d)
      (by linarith [low d hd])
    exact ⟨this.1, this.2.trans hd.2⟩
  | loopMove d₁ d₂ sp o2 he t =>
    obtain ⟨h1, h2, ⟨hsp, -, ho, hsum⟩, -⟩ := hok
    obtain ⟨a, b, c⟩ := shares o2 he hsum
    refine ⟨realLoopAt_cont _ _ _ helium (setp sp hsp) b c a (half o2 ho) _ (by fun_prop),
      fun τ hτ => ?_⟩
    have hb := between d₁ d₂ t τ h1 h2 hτ
    have := realLoopAt_range _ _ _ helium (setp sp hsp) b c a (half o2 ho) _
      (by linarith [hb.1] : 0 ≤ realAmbient surface mpb d₁ + (realAmbient surface mpb d₂ -
        realAmbient surface mpb d₁) * (τ / minutes t))
    exact ⟨this.1, this.2.trans hb.2⟩

/-- One segment of any kind. -/
theorem step_close (surface : ℤ) (mpb h : ℕ) (W : ℝ) (helium : Bool) (s : Segment)
    (hsite : SiteOK surface mpb h W) (hok : SegmentOK surface mpb W s) (P : ℤ) (R : ℝ)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 16)
    (hPR : max |(P : ℝ) / 2 ^ 40 - R| (segmentFloor s) + segmentBudget W s ≤ 1 / 2) :
    |(segmentFx surface mpb h helium s P : ℝ) / 2 ^ 40 - realStep surface mpb h helium s R| ≤
        max |(P : ℝ) / 2 ^ 40 - R| (segmentFloor s) + segmentBudget W s ∧
      0 ≤ realStep surface mpb h helium s R ∧ realStep surface mpb h helium s R ≤ 16 := by
  obtain ⟨hJc, hJr⟩ := realInput_ok surface mpb h W helium s hsite hok
  have hh0 : 0 < h := by have := hsite.short; omega
  have hk := msRate_pos h hh0
  refine ⟨?_, tensionRun_bounds R _ (msRate h) _ 0 16 hk (minutes_nonneg _) hJc ⟨hR0, hR1⟩ hJr⟩
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  have hb0 := segmentBudget_nonneg W hsite.rate s
  have hP : |(P : ℝ) / 2 ^ 40 - R| ≤ 1 / 2 := by
    linarith [le_max_left |(P : ℝ) / 2 ^ 40 - R| (segmentFloor s)]
  have hsurf : 0 ≤ surface := by
    have h1 : (0 : ℝ) < (surface : ℝ) / 2 ^ 40 := by linarith [hsite.surface]
    have h2 : (0 : ℝ) < surface := by
      rcases div_pos_iff.mp h1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · linarith
    have h3 : 0 < surface := by exact_mod_cast h2
    omega
  have hPr : -(1 / 2 * 2 ^ 40) ≤ (P : ℝ) ∧ (P : ℝ) ≤ 33 / 2 * 2 ^ 40 := by
    have := abs_le.mp hP
    constructor
    · have h := (le_div_iff₀ hu).mp (by linarith [this.1] : -(1 / 2) ≤ (P : ℝ) / 2 ^ 40); linarith
    · exact (div_le_iff₀ hu).mp (by linarith [this.2])
  have gap : ∀ A : ℤ, -(2 * 2 ^ 40) ≤ (A : ℝ) → (A : ℝ) ≤ 17 * 2 ^ 40 + 1 →
      |((A - P : ℤ) : ℝ)| ≤ 32 * 2 ^ 40 := by
    intro A h1 h2
    rw [Int.cast_sub, abs_le]; constructor <;> linarith [hPr.1, hPr.2]
  have amb := fun d hd => depth_ambient surface d mpb hsite.scale hsurf hd
  cases s with
  | stay d o2 he t =>
    obtain ⟨hd, hsum, ht⟩ := hok
    obtain ⟨a1, a2, a3⟩ := amb d hd
    obtain ⟨i1, i2, i3⟩ := inspired_close _ _ helium o2 he hsum a2 a3 a1
    have := fxStep_close_steady P _ (inspiredFx (ambientFx surface mpb d) (gasShare helium o2 he))
      t h R _ _ ht hh0 hsite.long (gap _ i2 i3) (by simp) hJc (fun τ _ => by
        rw [show ∀ (A : ℤ) (T : ℝ), fxLine A A T τ = (A : ℝ) / 2 ^ 40 from fun A T => by
          simp [fxLine]]
        exact i1)
    simpa [segmentFx, realStep, Segment.duration, segmentFloor, segmentBudget] using this
  | move d₁ d₂ o2 he t =>
    obtain ⟨h1, h2, hsum, ht⟩ := hok
    obtain ⟨a1, a2, a3⟩ := amb d₁ h1
    obtain ⟨b1, b2, b3⟩ := amb d₂ h2
    obtain ⟨i1, i2, i3⟩ := inspired_close _ _ helium o2 he hsum a2 a3 a1
    obtain ⟨j1, j2, j3⟩ := inspired_close _ _ helium o2 he hsum b2 b3 b1
    have := fxStep_close_steady P _ (inspiredFx (ambientFx surface mpb d₂) (gasShare helium o2 he))
      t h R _ _ ht hh0 hsite.long (gap _ i2 i3)
      (by rw [Int.cast_sub, abs_le]; constructor <;> linarith) hJc (fun τ hτ => by
        have := line_close (minutes t) _ _ _ _ _ τ hτ i1 j1
        simp only [realInput, fxLine]
        rw [show ∀ F X Y : ℝ, F * (X + (Y - X) * (τ / minutes t) - 627 / 10000) =
          F * (X - 627 / 10000) + (F * (Y - 627 / 10000) - F * (X - 627 / 10000)) / minutes t * τ
          from fun F X Y => by ring]
        exact this)
    refine this.trans ?_
    simp only [segmentBudget, segmentFloor]
    exact add_le_add le_rfl (stepBudget_le _ _ t t le_rfl)
  | loopStay d sp o2 he t =>
    obtain ⟨hd, ⟨hsp, hsp1, ho, hsum⟩, ht⟩ := hok
    obtain ⟨a1, a2, a3⟩ := amb d hd
    refine loopHold_close sp o2 he helium h _ t P R _ hsp hsp1 ho hsum hh0 hsite.long ht ⟨a2, a3⟩ hJc
      (fun τ _ => ?_) hR0 hR1 hP
    simp only [realInput]
    refine (realLoopAt_lipschitz _ _ _ helium ?_ (by positivity) ?_ (by positivity) ?_ _ _).trans ?_
    · have : (0 : ℝ) ≤ sp := by exact_mod_cast hsp
      positivity
    · have h := (Nat.cast_le (α := ℝ)).mpr hsum; cast_powers at h
      rw [← add_div, div_le_one (by positivity)]; exact h
    · have h := (Nat.cast_le (α := ℝ)).mpr ho; cast_powers at h
      rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ^ 30 = 1 / 2 * 2 ^ 31 by norm_num]
    · rw [abs_sub_comm]; exact a1.trans (by norm_num)
  | loopMove d₁ d₂ sp o2 he t =>
    obtain ⟨h1, h2, ⟨hsp, hsp1, ho, hsum⟩, ht0, ht, hrate⟩ := hok
    obtain ⟨a1, a2, a3⟩ := amb d₁ h1
    obtain ⟨b1, b2, b3⟩ := amb d₂ h2
    have hT : 1 / 60000 ≤ minutes t := by
      unfold minutes
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht0
      gcongr
    refine loopRamp_close sp o2 he helium h _ _ t P R W _ hsp hsp1 ho hsum hsite.short hsite.long ht0
      ht ⟨a2, a3⟩ ⟨b2, b3⟩ hsite.rate ?_ hJc (fun τ hτ => ?_) hJr hR0 hR1 hPR
    · rw [Int.cast_sub]
      set A := (ambientFx surface mpb d₁ : ℝ)
      set B := (ambientFx surface mpb d₂ : ℝ)
      have e : |B - A| / 2 ^ 40 = |B / 2 ^ 40 - A / 2 ^ 40| := by
        rw [← sub_div, abs_div, abs_of_pos hu]
      have hs : (1 : ℝ) / 2 ^ 41 + 1 / 2 ^ 41 ≤ 1 / 60000 := by norm_num
      rw [e]
      rw [abs_le] at a1 b1 hrate ⊢
      constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, hrate.1, hrate.2]
    · simp only [realInput]
      refine (realLoopAt_lipschitz _ _ _ helium ?_ (by positivity) ?_ (by positivity) ?_ _ _).trans ?_
      · have : (0 : ℝ) ≤ sp := by exact_mod_cast hsp
        positivity
      · have h := (Nat.cast_le (α := ℝ)).mpr hsum; cast_powers at h
        rw [← add_div, div_le_one (by positivity)]; exact h
      · have h := (Nat.cast_le (α := ℝ)).mpr ho; cast_powers at h
        rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ^ 30 = 1 / 2 * 2 ^ 31 by norm_num]
      · have := line_close (minutes t) _ _ _ _ _ τ hτ a1 b1
        rw [abs_sub_comm, Int.cast_sub]
        rw [show ∀ x y : ℝ, (x + (y - x) * (τ / minutes t)) / 2 ^ 40 =
          x / 2 ^ 40 + (y / 2 ^ 40 - x / 2 ^ 40) / minutes t * τ from fun x y => by ring,
          show ∀ x y : ℝ, x + (y - x) * (τ / minutes t) = x + (y - x) / minutes t * τ from
            fun x y => by ring]
        exact this.trans (by norm_num)

/-- A whole run, for one gas: the computed tension is within `e` plus the
segments' budgets of the real one, which stays between nothing and 16 bar. `e`
covers the starting difference and the inspired pressures' own rounding. -/
theorem run_close (surface : ℤ) (mpb h : ℕ) (W : ℝ) (helium : Bool)
    (hsite : SiteOK surface mpb h W) :
    ∀ (segs : List Segment) (P : ℤ) (R e : ℝ), (∀ s ∈ segs, SegmentOK surface mpb W s) →
      (∀ s ∈ segs, segmentFloor s ≤ e) → 0 ≤ R → R ≤ 16 → |(P : ℝ) / 2 ^ 40 - R| ≤ e →
      e + (segs.map (segmentBudget W)).sum ≤ 1 / 2 →
      |((runDive (segmentFx surface mpb h helium) segs P : ℤ) : ℝ) / 2 ^ 40 -
        runDive (realStep surface mpb h helium) segs R| ≤ e + (segs.map (segmentBudget W)).sum ∧
      0 ≤ runDive (realStep surface mpb h helium) segs R ∧
      runDive (realStep surface mpb h helium) segs R ≤ 16 := by
  intro segs
  induction segs with
  | nil =>
    intro P R e _ _ hR0 hR1 hPR _
    simp only [runDive, List.map_nil, List.sum_nil, add_zero]
    exact ⟨hPR, hR0, hR1⟩
  | cons s rest ih =>
    intro P R e hok hfl hR0 hR1 hPR hsum
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have hrest0 : 0 ≤ (rest.map (segmentBudget W)).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨s', -, rfl⟩ := List.mem_map.mp hx
        exact segmentBudget_nonneg W hsite.rate s')
    have hb0 := segmentBudget_nonneg W hsite.rate s
    have hmax : max |(P : ℝ) / 2 ^ 40 - R| (segmentFloor s) ≤ e :=
      max_le hPR (hfl s (List.mem_cons_self ..))
    obtain ⟨h1, h2, h3⟩ := step_close surface mpb h W helium s hsite (hok s (List.mem_cons_self ..))
      P R hR0 hR1 (by linarith)
    have := ih (segmentFx surface mpb h helium s P) (realStep surface mpb h helium s R)
      (e + segmentBudget W s) (fun s' hs' => hok s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => (hfl s' (List.mem_cons_of_mem _ hs')).trans (by linarith)) h2 h3
      (h1.trans (by linarith)) (by linarith)
    simp only [runDive]
    exact ⟨this.1.trans (by linarith), this.2⟩

end DecoSpec
