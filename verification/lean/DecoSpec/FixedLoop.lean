import DecoSpec.FixedPressure
import DecoSpec.FixedTissue
import DecoSpec.LoopInput

/-! How a rebreather loop loads the tissues at one ambient pressure, in fixed
point: `Rebreather::drive_at` in `src/ccr.rs`.

The code picks one of three straight lines by comparing the ambient pressure
with two computed cuts. The line it picks is within `2^-27` bar of the real one,
nearly all of which is the helium share rounded to 31 bits, and it leaves the
loop's real inspired pressure only as far as the pressure is past the cut. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- `oxygen_only_below`. -/
def shallowCutFx (sp : ℤ) : ℤ := sp + vapourFx

/-- `diluent_only_above`. A quotient past an `i64` is capped, as in the code;
the code's sum is then capped too, which no pressure can tell apart. -/
def deepCutFx (sp : ℤ) (o2 : ℕ) : ℤ := min (divideByShare sp o2 : ℤ) (2 ^ 63 - 1) + vapourFx

/-- `Rebreather::helium_share`. -/
def heliumShare (o2 he : ℕ) : ℕ := toShare (shareFx he (2 ^ 31 - o2))

/-- One inert gas's share of a mix, in steps of `2^-31`. -/
def gasShare (helium : Bool) (o2 he : ℕ) : ℕ := if helium then he else 2 ^ 31 - o2 - he

/-- `Rebreather::drive_at` for one gas: the pressure to take off, and the gas's
share of what is left. -/
def loopDrive (sp : ℤ) (o2 he : ℕ) (helium : Bool) (ambient : ℤ) : ℤ × ℕ :=
  if o2 = 2 ^ 31 ∨ ambient ≤ shallowCutFx sp then (0, 0)
  else if deepCutFx sp o2 ≤ ambient then (0, gasShare helium o2 he)
  else (sp, gasShare helium 0 (heliumShare o2 he))

theorem gasShare_le (helium : Bool) (o2 he : ℕ) (h : o2 + he ≤ 2 ^ 31) :
    gasShare helium o2 he ≤ 2 ^ 31 := by
  unfold gasShare; split_ifs <;> omega

theorem gasShare_real (helium : Bool) (o2 he : ℕ) (h : o2 + he ≤ 2 ^ 31) :
    (gasShare helium o2 he : ℝ) / 2 ^ 31 =
      realFraction helium ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) := by
  unfold gasShare realFraction
  cases helium
  · simp only [Bool.false_eq_true, ite_false]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    cast_powers
    field_simp
  · simp

theorem heliumShare_le (o2 he : ℕ) : heliumShare o2 he ≤ 2 ^ 31 :=
  toShare_le _ (shareFx_lt _ _)

/-- The rounded share of one gas in the inert part of the diluent. -/
theorem heliumShare_error (helium : Bool) (o2 he : ℕ) (ho : o2 ≤ 2 ^ 30) (h : o2 + he ≤ 2 ^ 31) :
    |(gasShare helium 0 (heliumShare o2 he) : ℝ) / 2 ^ 31 -
      realFraction helium ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) / (1 - (o2 : ℝ) / 2 ^ 31)| ≤
        1 / 2 ^ 32 + 1 / 2 ^ 64 := by
  have hle := heliumShare_le o2 he
  rw [gasShare_real helium 0 _ (by omega)]
  have h1 := toShare_error (shareFx he (2 ^ 31 - o2))
  have h2 := shareFx_error_small he (2 ^ 31 - o2) (by omega) (by omega) (by omega)
  have hw : ((2 ^ 31 - o2 : ℕ) : ℝ) = 2 ^ 31 - o2 := by
    rw [Nat.cast_sub (by omega)]; cast_powers
  have hoR : (o2 : ℝ) ≤ 2 ^ 30 := by
    have h := (Nat.cast_le (α := ℝ)).mpr ho; cast_powers at h; exact h
  have hpos : (0 : ℝ) < 2 ^ 31 - o2 := by
    have : (2 : ℝ) ^ 30 < 2 ^ 31 := by norm_num
    linarith
  have hpos' : (0 : ℝ) < 1 - (o2 : ℝ) / 2 ^ 31 := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hq : (he : ℝ) / ((2 ^ 31 - o2 : ℕ) : ℝ) = he / 2 ^ 31 / (1 - (o2 : ℝ) / 2 ^ 31) := by
    rw [hw]; field_simp
  rw [hq] at h2
  have h3 : |(heliumShare o2 he : ℝ) / 2 ^ 31 - he / 2 ^ 31 / (1 - (o2 : ℝ) / 2 ^ 31)| ≤
      1 / 2 ^ 32 + 1 / 2 ^ 64 := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  cases helium
  · unfold realFraction
    simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, zero_div, sub_zero]
    set x := (o2 : ℝ) / 2 ^ 31
    set y := (he : ℝ) / 2 ^ 31
    rw [show 1 - (heliumShare o2 he : ℝ) / 2 ^ 31 - (1 - x - y) / (1 - x) =
      -((heliumShare o2 he : ℝ) / 2 ^ 31 - y / (1 - x)) by field_simp; ring, abs_neg]
    exact h3
  · unfold realFraction
    simpa using h3

/-- The deep cut, in steps, against the real one: within two steps, or out of
reach of any pressure when the real one is. -/
theorem deepCutFx_spec (sp : ℤ) (o2 : ℕ) (hsp : 0 ≤ sp) (ho : 0 < o2) :
    (deepCutFx sp o2 ≤ 2 ^ 46 →
      |deepCut ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) * 2 ^ 40 - deepCutFx sp o2| ≤ 2) ∧
    (2 ^ 46 < deepCutFx sp o2 →
      (2 : ℝ) ^ 46 ≤ deepCut ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) * 2 ^ 40 + 2) := by
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hsp
  have hv := abs_le.mp vapourFx_error
  have hvv : (vapourFx : ℝ) = 68939379062 := by unfold vapourFx; norm_num
  have hoR : (0 : ℝ) < o2 := by exact_mod_cast ho
  have hD : deepCut (((s : ℤ) : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) * 2 ^ 40 =
      s / (o2 / 2 ^ 31) + 627 / 10000 * 2 ^ 40 := by
    unfold deepCut; rw [Int.cast_natCast]; field_simp
  rw [hD]
  unfold deepCutFx
  rw [Int.cast_add]
  have hVv : vapourFx = 68939379062 := rfl
  by_cases hfit : s * 2 ^ 31 < o2 * 2 ^ 64
  · obtain ⟨h1, h2⟩ := divideByShare_error s o2 ho hfit
    set q := divideByShare (s : ℤ) o2
    by_cases hq : (q : ℤ) ≤ 2 ^ 63 - 1
    · rw [min_eq_left hq, Int.cast_natCast]
      refine ⟨fun _ => ?_, fun hbig => ?_⟩
      · rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
      · have hb : (2 ^ 46 : ℤ) - vapourFx ≤ q := by omega
        have hb' : (2 : ℝ) ^ 46 - vapourFx ≤ q := by exact_mod_cast hb
        linarith [hv.1, hv.2]
    · push Not at hq
      rw [min_eq_right hq.le]
      refine ⟨fun hsm => ?_, fun _ => ?_⟩
      · rw [hVv] at hsm; norm_num at hsm
      · have hb : (2 ^ 46 : ℤ) ≤ q := by omega
        have hb' : (2 : ℝ) ^ 46 ≤ q := by exact_mod_cast hb
        have : (0 : ℝ) ≤ 627 / 10000 * 2 ^ 40 := by positivity
        linarith
  · push Not at hfit
    have hq : divideByShare (s : ℤ) o2 = 2 ^ 64 - 1 := by
      unfold divideByShare divideWide
      rw [Int.toNat_natCast, ite_eq_left ((Nat.le_div_iff_mul_le (Nat.two_pow_pos 64)).mpr hfit)]
    rw [hq]
    have hb : (2 : ℝ) ^ 64 ≤ s / (o2 / 2 ^ 31) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hfit
      cast_powers at h
      rw [div_div_eq_mul_div, le_div_iff₀ hoR]; linarith
    refine ⟨fun hsm => ?_, fun _ => ?_⟩
    · rw [hVv] at hsm; norm_num at hsm
    · have h1 : (0 : ℝ) ≤ 627 / 10000 * 2 ^ 40 := by positivity
      have h2 : (2 : ℝ) ^ 46 ≤ 2 ^ 64 := by norm_num
      linarith

/-- The cuts are in order. -/
theorem cuts_ordered (sp : ℤ) (o2 : ℕ) (hsp : 0 ≤ sp) (hsp1 : sp ≤ 2 ^ 62) (ho : o2 ≤ 2 ^ 31) :
    shallowCutFx sp ≤ deepCutFx sp o2 := by
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hsp
  have h : s ≤ divideByShare (s : ℤ) o2 := by
    unfold divideByShare divideWide
    rw [Int.toNat_natCast]
    split_ifs with h
    · omega
    · push Not at h
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact Nat.mul_le_mul_left _ ho
  unfold shallowCutFx deepCutFx
  omega

/-- How far, in steps, a pressure is past the cuts on the wrong side of the line
picked at pressure `m`. -/
noncomputable def overrun (cs cd m : ℤ) (x : ℝ) : ℝ :=
  if m ≤ cs then max 0 (x - cs)
  else if cd ≤ m then max 0 (cd - x)
  else max 0 (cs - x) + max 0 (x - cd)

theorem max_shift (a b c : ℝ) (h : a ≤ b + c) (hc : 0 ≤ c) : max 0 a ≤ max 0 b + c :=
  max_le (by linarith [le_max_left 0 b]) (by linarith [le_max_right 0 b])

/-- The line picked at pressure `m`: how the code computes it, and how far it is
from what the loop really delivers. -/
theorem loopDrive_spec (sp : ℤ) (o2 he : ℕ) (helium : Bool) (m : ℤ) (hsp : 0 ≤ sp)
    (hsp1 : sp ≤ 2 ^ 43) (ho : o2 ≤ 2 ^ 30) (hsum : o2 + he ≤ 2 ^ 31) (hm : m ≤ 2 ^ 46) :
    ∃ w σ : ℝ,
      (∀ x : ℤ, 0 ≤ x → x ≤ 17 * 2 ^ 40 →
        |(inspiredFx (x - (loopDrive sp o2 he helium m).1) (loopDrive sp o2 he helium m).2 : ℝ) /
          2 ^ 40 - loopLine w σ (x / 2 ^ 40)| ≤ 1 / 2 ^ 27) ∧
      (∀ x : ℝ, x ≤ 17 * 2 ^ 40 → |loopLine w σ (x / 2 ^ 40) -
        realLoopAt ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) helium (x / 2 ^ 40)| ≤
          (overrun (shallowCutFx sp) (deepCutFx sp o2) m x + 4) / 2 ^ 40) := by
  have hv := abs_le.mp vapourFx_error
  set SP := (sp : ℝ) / 2 ^ 40
  set O := (o2 : ℝ) / 2 ^ 31
  set H := (he : ℝ) / 2 ^ 31
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  have hSP : 0 ≤ SP := by
    have : (0 : ℝ) ≤ sp := by exact_mod_cast hsp
    positivity
  have hSP1 : SP ≤ 8 := by
    have h : (sp : ℝ) ≤ 2 ^ 43 := by exact_mod_cast hsp1
    rw [div_le_iff₀ hu]; linarith [show (2 : ℝ) ^ 43 = 8 * 2 ^ 40 by norm_num]
  have hO : 0 ≤ O := by positivity
  have hO1 : O ≤ 1 / 2 := by
    have h := (Nat.cast_le (α := ℝ)).mpr ho; cast_powers at h
    rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ^ 30 = 1 / 2 * 2 ^ 31 by norm_num]
  have hH : 0 ≤ H := by positivity
  have hOH : O + H ≤ 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsum; cast_powers at h
    rw [← add_div, div_le_one (by positivity)]; exact h
  -- The two cuts, in steps.
  have hcs : |shallowCut SP * 2 ^ 40 - shallowCutFx sp| ≤ 1 := by
    have : shallowCut SP * 2 ^ 40 = sp + 627 / 10000 * 2 ^ 40 := by
      unfold shallowCut; simp only [SP]; field_simp
    rw [this]; unfold shallowCutFx; rw [Int.cast_add, abs_le]; constructor <;> linarith
  have hcs' := abs_le.mp hcs
  have scale0 : ∀ a b : ℝ, max 0 (a / 2 ^ 40 - b) = max 0 (a - b * 2 ^ 40) / 2 ^ 40 := by
    intro a b
    rw [show a / 2 ^ 40 - b = (a - b * 2 ^ 40) / 2 ^ 40 by field_simp,
      ← max_div_div_right hu.le, zero_div]
  have scale1 : ∀ a b : ℝ, max 0 (b - a / 2 ^ 40) = max 0 (b * 2 ^ 40 - a) / 2 ^ 40 := by
    intro a b
    rw [show b - a / 2 ^ 40 = (b * 2 ^ 40 - a) / 2 ^ 40 by field_simp,
      ← max_div_div_right hu.le, zero_div]
  unfold loopDrive overrun
  by_cases h1 : m ≤ shallowCutFx sp
  · -- Pure oxygen.
    refine ⟨0, 0, fun x _ _ => ?_, fun x _ => ?_⟩
    · rw [ite_eq_left (Or.inr h1)]
      have h0 : inspiredFx (x - 0) 0 = 0 := by simp [inspiredFx, portionFx, scaleFx]
      simp only [h0, loopLine]; norm_num
    · rw [ite_eq_left h1]
      refine (loop_gap_oxygen SP O H helium hSP hH hOH hO hO1 _).trans ?_
      rw [scale0]
      exact div_le_div_of_nonneg_right (max_shift _ _ _ (by linarith) (by norm_num)) hu.le
  · have hne : ¬(o2 = 2 ^ 31 ∨ m ≤ shallowCutFx sp) := by
      rintro (h | h); exacts [by omega, h1 h]
    by_cases h2 : deepCutFx sp o2 ≤ m
    · -- Plain diluent.
      have hopos : 0 < o2 := by
        by_contra h0
        have h0 : o2 = 0 := by omega
        subst h0
        have : deepCutFx sp 0 = 2 ^ 63 - 1 + vapourFx := by
          unfold deepCutFx divideByShare divideWide; simp
        rw [this] at h2; unfold vapourFx at h2; omega
      have hOpos : 0 < O := by
        have : (0 : ℝ) < o2 := by exact_mod_cast hopos
        positivity
      have hcd : -2 ≤ deepCut SP O * 2 ^ 40 - deepCutFx sp o2 ∧
          deepCut SP O * 2 ^ 40 - deepCutFx sp o2 ≤ 2 :=
        abs_le.mp ((deepCutFx_spec sp o2 hsp hopos).1 (h2.trans hm))
      refine ⟨realFraction helium O H, 0, fun x _ _ => ?_, fun x _ => ?_⟩
      · rw [ite_eq_right hne, ite_eq_left h2]
        have := inspiredFx_error (x - 0) _ (gasShare_le helium o2 he hsum)
        rw [gasShare_real helium o2 he hsum, sub_zero] at this
        rw [sub_zero, show loopLine (realFraction helium O H) 0 ((x : ℝ) / 2 ^ 40) =
          realFraction helium O H * ((x : ℝ) / 2 ^ 40 - 627 / 10000) by unfold loopLine; ring]
        exact this.trans (by norm_num)
      · rw [ite_eq_right h1, ite_eq_left h2]
        refine (loop_gap_diluent SP O H helium hSP hH hOH hO hO1 hOpos _).trans ?_
        rw [scale1]
        exact div_le_div_of_nonneg_right (max_shift _ _ _ (by linarith) (by norm_num)) hu.le
    · -- The setpoint is held.
      refine ⟨realFraction helium O H / (1 - O), SP, fun x hx0 hx1 => ?_, fun x hx1 => ?_⟩
      · rw [ite_eq_right hne, ite_eq_right h2]
        have hle := gasShare_le helium 0 _ (by simpa using heliumShare_le o2 he)
        have e1 := inspiredFx_error (x - sp) _ hle
        have e2 := heliumShare_error helium o2 he ho hsum
        have hx0' : (0 : ℝ) ≤ (x : ℝ) / 2 ^ 40 := by
          have : (0 : ℝ) ≤ x := by exact_mod_cast hx0
          positivity
        have hx1' : (x : ℝ) / 2 ^ 40 ≤ 17 := by
          have h : (x : ℝ) ≤ 17 * 2 ^ 40 := by exact_mod_cast hx1
          rw [div_le_iff₀ hu]; exact h
        rw [Int.cast_sub, sub_div] at e1
        set g := (gasShare helium 0 (heliumShare o2 he) : ℝ) / 2 ^ 31
        set w := realFraction helium O H / (1 - O)
        set y := (x : ℝ) / 2 ^ 40
        have e3 : |(g - w) * (y - SP - 627 / 10000)| ≤ (1 / 2 ^ 32 + 1 / 2 ^ 64) * 17 := by
          rw [abs_mul]
          refine mul_le_mul e2 ?_ (abs_nonneg _) (by positivity)
          rw [abs_le]; constructor <;> linarith
        unfold loopLine
        have := abs_add_le _ _ |>.trans (add_le_add e1 e3)
        rw [show ∀ I : ℝ, I - g * (y - SP - 627 / 10000) + (g - w) * (y - SP - 627 / 10000) =
          I - w * (y - SP - 627 / 10000) from fun I => by ring] at this
        exact this.trans (by norm_num)
      · rw [ite_eq_right h1, ite_eq_right h2]
        refine (loop_gap_band SP O H helium hSP hH hOH hO hO1 _).trans ?_
        have hA : max 0 (shallowCut SP - x / 2 ^ 40) ≤
            (max 0 ((shallowCutFx sp : ℝ) - x) + 1) / 2 ^ 40 := by
          rw [scale1]
          exact div_le_div_of_nonneg_right (max_shift _ _ _ (by linarith) (by norm_num)) hu.le
        have hB : (if 0 < O then max 0 (x / 2 ^ 40 - deepCut SP O) else 0) ≤
            (max 0 (x - (deepCutFx sp o2 : ℝ)) + 3) / 2 ^ 40 := by
          have hr0 := le_max_left 0 (x - (deepCutFx sp o2 : ℝ))
          split_ifs with hOpos
          · have hopos : 0 < o2 := by
              by_contra h0
              have h0 : o2 = 0 := by omega
              simp [O, h0] at hOpos
            rw [scale0]
            refine div_le_div_of_nonneg_right ?_ hu.le
            obtain ⟨c1, c2⟩ := deepCutFx_spec sp o2 hsp hopos
            rcases le_or_gt (deepCutFx sp o2) (2 ^ 46) with hc | hc
            · have hcd : -2 ≤ deepCut SP O * 2 ^ 40 - deepCutFx sp o2 := (abs_le.mp (c1 hc)).1
              exact max_shift _ _ _ (by linarith) (by norm_num)
            · have hcd : (2 : ℝ) ^ 46 ≤ deepCut SP O * 2 ^ 40 + 2 := c2 hc
              refine max_le (by linarith) ?_
              have : (17 : ℝ) * 2 ^ 40 + 2 ≤ 2 ^ 46 := by norm_num
              linarith
          · exact div_nonneg (by linarith) hu.le
        refine (add_le_add hA hB).trans (le_of_eq ?_)
        ring

end DecoSpec
