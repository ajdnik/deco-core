import DecoSpec.Loop
import DecoSpec.Basic

/-! The inert pressure of one gas on a rebreather loop, over the reals.

As a function of ambient pressure it follows one of three straight lines:
nothing, the diluent's own, or the line of an oxygen-free mix breathed at the
ambient pressure less the setpoint. `loopLine` is one of them carried on past
its own stretch, and the `loop_gap` theorems say it leaves the real pressure no
faster than the ambient pressure moves past the cut. That is what bounds a leg
that runs a millisecond past a cut on the wrong line. -/
namespace DecoSpec

/-- One inert gas's fraction of a mix, `helium` selecting which. -/
noncomputable def realFraction (helium : Bool) (o2 he : ℝ) : ℝ :=
  if helium then he else 1 - o2 - he

/-- The real inspired pressure of one gas on the loop at ambient pressure `X`. -/
noncomputable def realLoopAt (sp o2 he : ℝ) (helium : Bool) (X : ℝ) : ℝ :=
  if X ≤ sp + 627 / 10000 then 0
  else if 0 < o2 ∧ sp / o2 + 627 / 10000 ≤ X then realFraction helium o2 he * (X - 627 / 10000)
  else (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) * (X - sp - 627 / 10000)

/-- The loop's real inspired pressure as a minimum and maximum of lines: the
plain diluent's line, and the equivalent gas's line floored at zero. -/
theorem realLoopAt_eq_minmax (sp o2 he : ℝ) (helium : Bool) (hsp0 : 0 ≤ sp) (hhe : 0 ≤ he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) (X : ℝ) :
    realLoopAt sp o2 he helium X =
      min (realFraction helium o2 he * max (X - 627 / 10000) 0)
        (max 0 (realFraction helium o2 he / (1 - o2) * (X - sp - 627 / 10000))) := by
  set F := realFraction helium o2 he
  have hI : 1 / 2 ≤ 1 - o2 := by linarith
  have hF : 0 ≤ F ∧ F ≤ 1 - o2 := by
    cases helium <;> simp only [F, realFraction, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith
  have hq : (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) = F / (1 - o2) := by
    cases helium <;> simp only [F, realFraction, Bool.false_eq_true, ite_false, ite_true]
  have hq0 : 0 ≤ F / (1 - o2) := div_nonneg hF.1 (by linarith)
  have hq1 : F / (1 - o2) ≤ 1 := (div_le_one (by linarith)).mpr hF.2
  -- The diluent's line lies above the equivalent gas's below the deep boundary,
  -- and below it above.
  have hdiff : F * (X - 627 / 10000) - F / (1 - o2) * (X - sp - 627 / 10000) =
      F / (1 - o2) * (sp - o2 * (X - 627 / 10000)) := by
    have : (1 - o2) ≠ 0 := by intro h; linarith
    field_simp; ring
  unfold realLoopAt
  rw [hq]
  split_ifs with h1 h2
  · -- Oxygen: the equivalent gas's line is not positive.
    have : F / (1 - o2) * (X - sp - 627 / 10000) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)
    rw [max_eq_left this, min_eq_right (mul_nonneg hF.1 (le_max_right _ _))]
  · -- Plain diluent: at or past the deep boundary, its line is the lower.
    obtain ⟨hop, hX⟩ := h2
    have hX' : sp ≤ o2 * (X - 627 / 10000) := by
      have := (div_le_iff₀ hop).mp (show sp / o2 ≤ X - 627 / 10000 by linarith)
      linarith
    have hv : 0 ≤ X - 627 / 10000 := by
      have : 0 ≤ sp / o2 := div_nonneg hsp0 hop.le
      linarith
    rw [max_eq_left hv]
    have hle : F * (X - 627 / 10000) ≤ F / (1 - o2) * (X - sp - 627 / 10000) := by
      have : F / (1 - o2) * (sp - o2 * (X - 627 / 10000)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)
      linarith
    have h0 : 0 ≤ F * (X - 627 / 10000) := mul_nonneg hF.1 hv
    rw [max_eq_right (h0.trans hle), min_eq_left hle]
  · -- In between: the equivalent gas's line, positive and the lower.
    push Not at h1
    have hv : 0 ≤ X - 627 / 10000 := by linarith
    rw [max_eq_left hv]
    have hpos : 0 ≤ F / (1 - o2) * (X - sp - 627 / 10000) := mul_nonneg hq0 (by linarith)
    rw [max_eq_right hpos]
    have hle : F / (1 - o2) * (X - sp - 627 / 10000) ≤ F * (X - 627 / 10000) := by
      by_cases hop : 0 < o2
      · have hlt : X < sp / o2 + 627 / 10000 := by
          by_contra hh; push Not at hh; exact h2 ⟨hop, hh⟩
        have : o2 * (X - 627 / 10000) < sp := by
          have := (lt_div_iff₀ hop).mp (show X - 627 / 10000 < sp / o2 by linarith)
          linarith
        have : 0 ≤ F / (1 - o2) * (sp - o2 * (X - 627 / 10000)) := mul_nonneg hq0 (by linarith)
        linarith
      · have ho : o2 = 0 := le_antisymm (not_lt.mp hop) ho0
        subst ho
        simp only [sub_zero, div_one]
        nlinarith [hF.1]
    rw [min_eq_right hle]

/-- The loop's real inspired pressure never falls as the ambient pressure rises,
and rises no faster than it. -/
theorem realLoopAt_mono_lip (sp o2 he : ℝ) (helium : Bool) (hsp0 : 0 ≤ sp) (hhe : 0 ≤ he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) (x y : ℝ) (hxy : x ≤ y) :
    realLoopAt sp o2 he helium x ≤ realLoopAt sp o2 he helium y ∧
      realLoopAt sp o2 he helium y - realLoopAt sp o2 he helium x ≤ y - x := by
  rw [realLoopAt_eq_minmax sp o2 he helium hsp0 hhe hsum ho0 ho1 x,
    realLoopAt_eq_minmax sp o2 he helium hsp0 hhe hsum ho0 ho1 y]
  set F := realFraction helium o2 he
  have hI : 1 / 2 ≤ 1 - o2 := by linarith
  have hF : 0 ≤ F ∧ F ≤ 1 - o2 := by
    cases helium <;> simp only [F, realFraction, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith
  have hF1 : F ≤ 1 := by linarith
  have hq0 : 0 ≤ F / (1 - o2) := div_nonneg hF.1 (by linarith)
  have hq1 : F / (1 - o2) ≤ 1 := (div_le_one (by linarith)).mpr hF.2
  -- Each line rises, by at most the rise in ambient pressure.
  have hm1 : max (x - 627 / 10000) 0 ≤ max (y - 627 / 10000) 0 := max_le_max (by linarith) le_rfl
  have hm1' : max (y - 627 / 10000) 0 - max (x - 627 / 10000) 0 ≤ y - x := by
    rcases le_total (x - 627 / 10000) 0 with h | h <;> rcases le_total (y - 627 / 10000) 0 with h' | h'
    all_goals simp only [max_eq_left, max_eq_right, h, h']; linarith
  have ha1 : F * max (x - 627 / 10000) 0 ≤ F * max (y - 627 / 10000) 0 :=
    mul_le_mul_of_nonneg_left hm1 hF.1
  have ha2 : F * max (y - 627 / 10000) 0 - F * max (x - 627 / 10000) 0 ≤ y - x := by
    rw [← mul_sub]
    calc F * (max (y - 627 / 10000) 0 - max (x - 627 / 10000) 0) ≤ 1 * (y - x) :=
          mul_le_mul hF1 hm1' (by linarith) (by norm_num)
      _ = y - x := by ring
  have hb1 : F / (1 - o2) * (x - sp - 627 / 10000) ≤ F / (1 - o2) * (y - sp - 627 / 10000) :=
    mul_le_mul_of_nonneg_left (by linarith) hq0
  have hb2 : F / (1 - o2) * (y - sp - 627 / 10000) - F / (1 - o2) * (x - sp - 627 / 10000) ≤
      y - x := by
    rw [← mul_sub]
    calc F / (1 - o2) * (y - sp - 627 / 10000 - (x - sp - 627 / 10000)) ≤ 1 * (y - x) :=
          mul_le_mul hq1 (by linarith) (by linarith) (by norm_num)
      _ = y - x := by ring
  set a := F * max (x - 627 / 10000) 0
  set a' := F * max (y - 627 / 10000) 0
  set b := F / (1 - o2) * (x - sp - 627 / 10000)
  set b' := F / (1 - o2) * (y - sp - 627 / 10000)
  have hmax : max 0 b ≤ max 0 b' := max_le_max le_rfl hb1
  have hmax' : max 0 b' - max 0 b ≤ y - x := by
    rcases le_total b 0 with h | h <;> rcases le_total b' 0 with h' | h'
    all_goals simp only [max_eq_left, max_eq_right, h, h']; linarith
  refine ⟨min_le_min ha1 hmax, ?_⟩
  rcases le_total a (max 0 b) with h | h <;> rcases le_total a' (max 0 b') with h' | h'
  · rw [min_eq_left h, min_eq_left h']; linarith
  · rw [min_eq_left h, min_eq_right h']; linarith
  · rw [min_eq_right h, min_eq_left h']; linarith
  · rw [min_eq_right h, min_eq_right h']; linarith

/-- The loop's real inspired pressure is continuous in the ambient pressure. -/
theorem realLoopAt_continuous (sp o2 he : ℝ) (helium : Bool) (hsp0 : 0 ≤ sp) (hhe : 0 ≤ he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) :
    Continuous (realLoopAt sp o2 he helium) := by
  have : realLoopAt sp o2 he helium = fun X =>
      min (realFraction helium o2 he * max (X - 627 / 10000) 0)
        (max 0 (realFraction helium o2 he / (1 - o2) * (X - sp - 627 / 10000))) :=
    funext (realLoopAt_eq_minmax sp o2 he helium hsp0 hhe hsum ho0 ho1)
  rw [this]
  fun_prop

/-- The ambient pressures where the loop changes character. -/
noncomputable def shallowCut (sp : ℝ) : ℝ := sp + 627 / 10000
noncomputable def deepCut (sp o2 : ℝ) : ℝ := sp / o2 + 627 / 10000

/-- A straight line of inspired pressure: a share `w` of the ambient pressure less
water vapour and a shift. -/
noncomputable def loopLine (w shift X : ℝ) : ℝ := w * (X - shift - 627 / 10000)

section Gaps

variable (sp o2 he : ℝ) (helium : Bool)

/-- Everything the gap theorems need about the shares and the two lines. -/
private theorem lines (hhe : 0 ≤ he) (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2)
    (X : ℝ) :
    let F := realFraction helium o2 he
    let q := F / (1 - o2)
    0 ≤ F ∧ F ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧
      loopLine F 0 X - loopLine q sp X = q * (sp - o2 * (X - 627 / 10000)) := by
  intro F q
  have hF : 0 ≤ F ∧ F ≤ 1 - o2 := by
    cases helium <;> simp only [F, realFraction, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith
  refine ⟨hF.1, by linarith, div_nonneg hF.1 (by linarith), (div_le_one (by linarith)).mpr hF.2, ?_⟩
  have : (1 - o2) ≠ 0 := by intro h; linarith
  simp only [loopLine, q]
  field_simp; ring

variable (hsp0 : 0 ≤ sp) (hhe : 0 ≤ he) (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2)

include hsp0 hhe hsum ho0 ho1

private theorem realLoopAt_lines (X : ℝ) :
    realLoopAt sp o2 he helium X =
      min (realFraction helium o2 he * max (X - 627 / 10000) 0)
        (max 0 (loopLine (realFraction helium o2 he / (1 - o2)) sp X)) :=
  realLoopAt_eq_minmax sp o2 he helium hsp0 hhe hsum ho0 ho1 X

/-- Pure oxygen, carried on deeper than the shallow cut. -/
theorem loop_gap_oxygen (X : ℝ) :
    |loopLine 0 0 X - realLoopAt sp o2 he helium X| ≤ max 0 (X - shallowCut sp) := by
  obtain ⟨hF0, -, hq0, hq1, -⟩ := lines sp o2 he helium hhe hsum ho0 ho1 X
  rw [realLoopAt_lines sp o2 he helium hsp0 hhe hsum ho0 ho1]
  set F := realFraction helium o2 he
  have h0 : 0 ≤ min (F * max (X - 627 / 10000) 0) (max 0 (loopLine (F / (1 - o2)) sp X)) :=
    le_min (mul_nonneg hF0 (le_max_right _ _)) (le_max_left _ _)
  rw [show loopLine 0 0 X = 0 by simp [loopLine], zero_sub, abs_neg, abs_of_nonneg h0]
  refine (min_le_right _ _).trans (max_le (le_max_left _ _) ?_)
  unfold loopLine shallowCut
  rcases le_total (X - sp - 627 / 10000) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hq0 h).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    nlinarith

/-- The diluent's line, carried on shallower than the deep cut. -/
theorem loop_gap_diluent (ho : 0 < o2) (X : ℝ) :
    |loopLine (realFraction helium o2 he) 0 X - realLoopAt sp o2 he helium X| ≤
      max 0 (deepCut sp o2 - X) := by
  obtain ⟨hF0, hF1, hq0, hq1, hdiff⟩ := lines sp o2 he helium hhe hsum ho0 ho1 X
  rw [realLoopAt_lines sp o2 he helium hsp0 hhe hsum ho0 ho1]
  set F := realFraction helium o2 he
  set d := loopLine F 0 X
  set e := loopLine (F / (1 - o2)) sp X
  have hd : d = F * (X - 627 / 10000) := by simp only [d, loopLine]; ring
  have hcut : F / (1 - o2) * (sp - o2 * (X - 627 / 10000)) =
      F / (1 - o2) * o2 * (deepCut sp o2 - X) := by
    unfold deepCut; field_simp; ring
  rw [hcut] at hdiff
  have hqo0 : 0 ≤ F / (1 - o2) * o2 := mul_nonneg hq0 ho0
  have hqo1 : F / (1 - o2) * o2 ≤ 1 := by nlinarith
  have hc2 : 627 / 10000 ≤ deepCut sp o2 := by
    unfold deepCut; have : 0 ≤ sp / o2 := by positivity
    linarith
  rcases le_total (X - 627 / 10000) 0 with hv | hv
  · rw [max_eq_right hv, mul_zero, min_eq_left (le_max_left _ _), sub_zero, hd, abs_mul,
      abs_of_nonneg hF0, abs_of_nonpos hv]
    refine le_trans ?_ (le_max_right _ _)
    nlinarith
  · rw [max_eq_left hv, ← hd]
    have hd0 : 0 ≤ d := by rw [hd]; exact mul_nonneg hF0 hv
    rcases le_total (deepCut sp o2) X with hX | hX
    · have : d ≤ e := by nlinarith
      rw [min_eq_left (this.trans (le_max_right _ _)), sub_self, abs_zero]
      exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : d - e ≤ deepCut sp o2 - X := by rw [hdiff]; nlinarith
      rw [abs_of_nonneg (by linarith [min_le_left d (max 0 e)])]
      rcases min_cases d (max 0 e) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; linarith
      · rw [h]; linarith [le_max_right 0 e]

/-- The oxygen-free mix's line, carried on past either cut. -/
theorem loop_gap_band (X : ℝ) :
    |loopLine (realFraction helium o2 he / (1 - o2)) sp X - realLoopAt sp o2 he helium X| ≤
      max 0 (shallowCut sp - X) + if 0 < o2 then max 0 (X - deepCut sp o2) else 0 := by
  obtain ⟨hF0, hF1, hq0, hq1, hdiff⟩ := lines sp o2 he helium hhe hsum ho0 ho1 X
  rw [realLoopAt_lines sp o2 he helium hsp0 hhe hsum ho0 ho1]
  set F := realFraction helium o2 he
  set d := loopLine F 0 X
  set e := loopLine (F / (1 - o2)) sp X
  have hd : d = F * (X - 627 / 10000) := by simp only [d, loopLine]; ring
  have he' : e = F / (1 - o2) * (X - shallowCut sp) := by
    simp only [e, loopLine, shallowCut]; ring
  have hr0 : 0 ≤ if 0 < o2 then max 0 (X - deepCut sp o2) else 0 := by
    split_ifs; exacts [le_max_left _ _, le_rfl]
  rcases le_total X (shallowCut sp) with hX | hX
  · have he0 : e ≤ 0 := by rw [he']; exact mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith)
    rw [max_eq_left he0, min_eq_right (mul_nonneg hF0 (le_max_right _ _)), sub_zero,
      abs_of_nonpos he0]
    have := le_max_right 0 (shallowCut sp - X)
    rw [he']; nlinarith
  · have he0 : 0 ≤ e := by rw [he']; exact mul_nonneg hq0 (by linarith)
    have hv : 0 ≤ X - 627 / 10000 := by unfold shallowCut at hX; linarith
    rw [max_eq_right he0, max_eq_left hv, ← hd]
    have h0 := le_max_left 0 (shallowCut sp - X)
    rw [abs_of_nonneg (by linarith [min_le_right d e])]
    rcases min_cases d e with ⟨h, hle⟩ | ⟨h, -⟩
    · rw [h]
      by_cases ho : 0 < o2
      · rw [ite_eq_left ho]
        have hcut : F / (1 - o2) * (sp - o2 * (X - 627 / 10000)) =
            F / (1 - o2) * o2 * (deepCut sp o2 - X) := by
          unfold deepCut; field_simp; ring
        rw [hcut] at hdiff
        have hqo0 : 0 ≤ F / (1 - o2) * o2 := mul_nonneg hq0 ho0
        have hqo1 : F / (1 - o2) * o2 ≤ 1 := by nlinarith
        have h1 := le_max_left 0 (X - deepCut sp o2)
        have h2 := le_max_right 0 (X - deepCut sp o2)
        nlinarith
      · have ho2 : o2 = 0 := le_antisymm (not_lt.mp ho) ho0
        have hgap : 0 ≤ F / (1 - o2) * (sp - o2 * (X - 627 / 10000)) :=
          mul_nonneg hq0 (by rw [ho2, zero_mul, sub_zero]; exact hsp0)
        rw [ite_eq_right ho]
        linarith
    · rw [h]; linarith

theorem realLoopAt_lipschitz (x y : ℝ) :
    |realLoopAt sp o2 he helium x - realLoopAt sp o2 he helium y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · have := realLoopAt_mono_lip sp o2 he helium hsp0 hhe hsum ho0 ho1 x y h
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this.2
  · have := realLoopAt_mono_lip sp o2 he helium hsp0 hhe hsum ho0 ho1 y x h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact this.2

end Gaps

/-- Where a line chosen at the middle of a piece is still in use past a cut. The
piece runs from `p` to `q`, its middle `m` is on the shallow side of the cut `c`,
and a cut inside the piece is within `G` of one of its ends. Then no point of the
piece is more than `2 G + 5 ζ` past the cut, and none further than that from both
ends is past it at all. -/
theorem cut_overrun (p q m x c G ζ : ℝ) (hζ : 0 < ζ) (hG : 0 ≤ G)
    (hm : |m - (p + q) / 2| ≤ ζ) (hmc : m ≤ c)
    (hx : (p ≤ x ∧ x ≤ q) ∨ (q ≤ x ∧ x ≤ p))
    (hcut : (p < c ∧ c < q) ∨ (q < c ∧ c < p) → |c - p| ≤ G ∨ |c - q| ≤ G) :
    x - c ≤ G + 2 * ζ ∧
      (G + 2 * ζ ≤ |x - p| → G + 2 * ζ ≤ |x - q| → x ≤ c) := by
  have key : ∀ lo hi : ℝ, |m - (lo + hi) / 2| ≤ ζ → lo ≤ x → x ≤ hi →
      (lo < c → c < hi → |c - lo| ≤ G ∨ |c - hi| ≤ G) →
      x - c ≤ G + 2 * ζ ∧
        (G + 2 * ζ ≤ |x - lo| → G + 2 * ζ ≤ |x - hi| → x ≤ c) := by
    intro lo hi hm h1 h2 hcut
    have hm' := (abs_le.mp hm).1
    rw [abs_of_nonneg (by linarith : 0 ≤ x - lo), abs_sub_comm x hi,
      abs_of_nonneg (by linarith : 0 ≤ hi - x)]
    by_cases hxc : x ≤ c
    · exact ⟨by linarith, fun _ _ => hxc⟩
    push Not at hxc
    rcases le_or_gt c lo with hlo | hlo
    · exact ⟨by linarith, fun h h' => by linarith⟩
    · rcases hcut hlo (by linarith) with h | h
      · rw [abs_of_pos (by linarith)] at h
        exact ⟨by linarith, fun h' h'' => by linarith⟩
      · rw [abs_sub_comm, abs_of_pos (by linarith)] at h
        exact ⟨by linarith, fun _ h' => by linarith⟩
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key p q hm h1 h2 (fun a b => hcut (Or.inl ⟨a, b⟩))
  · obtain ⟨r1, r2⟩ := key q p (by rwa [add_comm]) h1 h2
      (fun a b => (hcut (Or.inr ⟨a, b⟩)).symm)
    exact ⟨r1, fun a b => r2 b a⟩

/-- The same with the middle on the deep side of the cut. -/
theorem cut_overrun_deep (p q m x c G ζ : ℝ) (hζ : 0 < ζ) (hG : 0 ≤ G)
    (hm : |m - (p + q) / 2| ≤ ζ) (hmc : c ≤ m)
    (hx : (p ≤ x ∧ x ≤ q) ∨ (q ≤ x ∧ x ≤ p))
    (hcut : (p < c ∧ c < q) ∨ (q < c ∧ c < p) → |c - p| ≤ G ∨ |c - q| ≤ G) :
    c - x ≤ G + 2 * ζ ∧
      (G + 2 * ζ ≤ |x - p| → G + 2 * ζ ≤ |x - q| → c ≤ x) := by
  have neg : ∀ a b : ℝ, |(-a) - (-b)| = |a - b| := fun a b => by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  have h := cut_overrun (-p) (-q) (-m) (-x) (-c) G ζ hζ hG
    (by rw [show -m - (-p + -q) / 2 = -(m - (p + q) / 2) by ring, abs_neg]; exact hm)
    (by linarith)
    (by rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; constructor <;> linarith
        · left; constructor <;> linarith)
    (by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [neg, neg]; exact hcut (Or.inr ⟨by linarith, by linarith⟩)
        · rw [neg, neg]; exact hcut (Or.inl ⟨by linarith, by linarith⟩))
  rw [neg, neg] at h
  exact ⟨by linarith [h.1], fun a b => by linarith [h.2 a b]⟩

end DecoSpec
