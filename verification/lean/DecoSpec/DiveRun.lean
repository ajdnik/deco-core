import DecoSpec.LoopLeg

/-! A dive as a list of segments, run under binary64 rounding: each segment's
step, a whole run, and the reported ceiling after it. The segments and both
models are defined in `DecoSpec/DiveModel.lean`; a rebreather loop's depth
changes are bounded in `DecoSpec/LoopLeg.lean`. -/
namespace DecoSpec

/-- A computed ambient pressure stays on the range of the real ones. -/
theorem fpAmbient_range (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (surface depth mpb : ℝ)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2) (hd0 : 0 ≤ depth / mpb) (hd1 : depth / mpb ≤ 14) :
    1 / 2 ≤ fpAmbient rnd surface depth mpb ∧ fpAmbient rnd surface depth mpb ≤ 16 := by
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have h14 : Binary64Value (14 : ℝ) := ⟨14, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h16 : Binary64Value (16 : ℝ) := ⟨16, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hhalf : Binary64Value ((1 : ℝ) / 2) := ⟨1, -1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hn := hr (depth / mpb) (hdom _ (by rw [abs_le]; constructor <;> linarith))
  have r0 : 0 ≤ rnd (depth / mpb) := nearest_ge_of_representable _ _ _ binary64Value_zero hd0 hn
  have r1 : rnd (depth / mpb) ≤ 14 := nearest_le_of_representable _ _ _ h14 hd1 hn
  have hm := hr (surface + rnd (depth / mpb)) (hdom _ (by rw [abs_le]; constructor <;> linarith))
  unfold fpAmbient
  exact ⟨nearest_ge_of_representable _ _ _ hhalf (by linarith) hm,
    nearest_le_of_representable _ _ _ h16 (by linarith) hm⟩

-- 2^-1074 and binary64Max are past Lean's default limits on literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- One segment, either kind: the computed result is a binary64 value, it moves
the difference between computed and real tensions by at most the larger of it
and `2^-41` plus the segment's budget, and the real tension stays in range. -/
theorem step_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour surface mpb h W0 : ℝ) (helium : Bool) (s : Segment)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hvapv : Binary64Value vapour)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2) (hh0 : 1 ≤ h) (hh1 : h ≤ 640)
    (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192) (hok : SegmentOK surface mpb W0 s)
    (C R : ℝ) (hC : Binary64Value C) (hC0 : 0 ≤ C) (hC1 : C ≤ 15 / 2)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 37 / 5) (hCR : |C - R| ≤ 1 / 40) :
    Binary64Value (fpStep rnd exp2c vapour surface mpb h helium s C) ∧
      |fpStep rnd exp2c vapour surface mpb h helium s C - realStep surface mpb h helium s R| ≤
        max |C - R| (1 / 2 ^ 41) + segmentBudget W0 s ∧
      0 ≤ realStep surface mpb h helium s R ∧ realStep surface mpb h helium s R ≤ 37 / 5 := by
  have hk : 0 < decayRate h := decayRate_positive h (by linarith)
  have hmax : ∀ x y : ℝ, y ≤ 1 / 2 ^ 41 → max |C - R| y ≤ max |C - R| (1 / 2 ^ 41) :=
    fun x y hy => max_le_max le_rfl hy
  cases s with
  | stay d o2 he t =>
    obtain ⟨hd0, hd1, ho, hhe, hsum, ht0, ht1, hins⟩ := hok
    obtain ⟨-, -, -, -, -, hAr0, hAc0, hAc⟩ :=
      segment_inspired rnd hr vapour surface mpb helium o2 he d hvap hs0 hs1 hd0 hd1 ho hhe hsum
    set Ar := realInspired surface mpb helium o2 he d
    set Ac := fpInspired rnd vapour (fpFraction rnd helium o2 he) (fpAmbient rnd surface d mpb)
    have hAr1 := hins helium
    have hAc1 : Ac ≤ 15 / 2 := by linarith [(abs_le.mp hAc).2, show (1 : ℝ) / 2 ^ 41 ≤ 1 / 10 by norm_num]
    obtain ⟨hv, hb⟩ := stay_close rnd exp2c hr hexp2 vapour h helium o2 he
      (fpAmbient rnd surface d mpb) t C R Ac Ar hh0 ht0 ht1 rfl hAc0 hAc1 hC hC0 hC1
    have hcont := haldane_containment R Ar (decayRate h) t hk.le ht0
    refine ⟨hv, ?_, le_trans (le_min hR0 hAr0) hcont.1, le_trans hcont.2 (max_le hR1 hAr1)⟩
    simp only [segmentBudget]
    have := hmax |C - R| |Ac - Ar| hAc
    exact hb.trans (by linarith)
  | move d₁ d₂ o2 he t =>
    obtain ⟨hd10, hd11, hd20, hd21, ho, hhe, hsum, ht0, ht1, hins, hsteep⟩ := hok
    have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
    obtain ⟨hfr0, hfr1, hfc0, hfc, ha1, hAr0, hAc0, hAc⟩ :=
      segment_inspired rnd hr vapour surface mpb helium o2 he d₁ hvap hs0 hs1 hd10 hd11 ho hhe hsum
    obtain ⟨-, -, -, -, ha2, hAr20, -, -⟩ :=
      segment_inspired rnd hr vapour surface mpb helium o2 he d₂ hvap hs0 hs1 hd20 hd21 ho hhe hsum
    set Ar := realInspired surface mpb helium o2 he d₁
    set Ac := fpInspired rnd vapour (fpFraction rnd helium o2 he) (fpAmbient rnd surface d₁ mpb)
    set fr := realFraction helium o2 he
    set fc := fpFraction rnd helium o2 he
    set a₁ := fpAmbient rnd surface d₁ mpb
    set a₂ := fpAmbient rnd surface d₂ mpb
    set A₁ := realAmbient surface mpb d₁
    set A₂ := realAmbient surface mpb d₂
    set Rr := fr * (A₂ - A₁) / t
    have hAr1 := (hins helium).1
    have hAr21 := (hins helium).2
    have hAc1 : Ac ≤ 15 / 2 := by linarith [(abs_le.mp hAc).2, show (1 : ℝ) / 2 ^ 41 ≤ 1 / 10 by norm_num]
    -- The real transit ends at the real inspired pressure of the end depth.
    have hend : Ar + Rr * t = realInspired surface mpb helium o2 he d₂ := by
      simp only [Ar, Rr, realInspired, A₁, A₂]; field_simp; ring
    have hbounds := schreiner_bounds_nonnegative_time R Ar Rr (decayRate h) t 0 (37 / 5) hk htp.le
      hR0 hR1 hAr0 hAr1 (by rw [hend]; exact hAr20) (by rw [hend]; exact hAr21)
    have hreal : realStep surface mpb h helium (.move d₁ d₂ o2 he t) R =
        schreiner R Ar Rr (decayRate h) t := rfl
    rw [hreal]
    -- The real rate: its pressure change and steepness.
    have hA1r : 1 / 2 ≤ A₁ ∧ A₁ ≤ 16 := by simp only [A₁, realAmbient]; constructor <;> linarith
    have hA2r : 1 / 2 ≤ A₂ ∧ A₂ ≤ 16 := by simp only [A₂, realAmbient]; constructor <;> linarith
    have hΔ : |A₂ - A₁| ≤ 14 := by
      simp only [A₁, A₂, realAmbient]; rw [abs_le]; constructor <;> linarith
    have hRrt : |Rr| * t = fr * |A₂ - A₁| := by
      simp only [Rr]; rw [abs_div, abs_mul, abs_of_nonneg hfr0, abs_of_pos htp]; field_simp
    have hRrt' : |Rr| * t ≤ 14 := by
      rw [hRrt]; calc fr * |A₂ - A₁| ≤ 1 * 14 := mul_le_mul hfr1 hΔ (abs_nonneg _) (by norm_num)
        _ = 14 := by norm_num
    have hRrh : |Rr| * h ≤ W0 := by
      have : |Rr| * t * h ≤ |A₂ - A₁| * 640 := by
        rw [hRrt]
        calc fr * |A₂ - A₁| * h ≤ 1 * |A₂ - A₁| * 640 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hfr1 (abs_nonneg _)) hh1 (by linarith)
                (by positivity)
          _ = |A₂ - A₁| * 640 := by ring
      have : |Rr| * h * t ≤ W0 * t := by nlinarith
      exact le_of_mul_le_mul_right this htp
    -- The computed rate.
    set Rc := rnd (rnd (fc * rnd (rnd (a₂ - vapour) - rnd (a₁ - vapour))) / t)
    have hρ : t * |Rc - Rr| ≤ 1 / 2 ^ 40 :=
      fpRate_error rnd hr vapour fc fr a₁ A₁ a₂ A₂ t hfc hfr0 hfr1 ha1 ha2 hA1r hA2r hvap' ht0 ht1
    have hinvt : 1 / t ≤ 2 ^ 40 := by
      rw [div_le_iff₀ htp]; have := mul_le_mul_of_nonneg_left ht0 (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
      norm_num at this ⊢; linarith
    have hRcd : |Rc - Rr| ≤ 1 := by
      have : |Rc - Rr| = t * |Rc - Rr| * (1 / t) := by field_simp
      rw [this]
      calc t * |Rc - Rr| * (1 / t) ≤ 1 / 2 ^ 40 * 2 ^ 40 :=
            mul_le_mul hρ hinvt (by positivity) (by positivity)
        _ = 1 := by norm_num
    have hRct : |Rc| * t ≤ 16 := by
      have : |Rc| ≤ |Rr| + |Rc - Rr| := by
        have := abs_sub_abs_le_abs_sub Rc Rr; linarith
      have : |Rc| * t ≤ |Rr| * t + t * |Rc - Rr| := by nlinarith
      have : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
      linarith
    have hRch : |Rc| * h ≤ W0 + 640 := by
      have : |Rc| ≤ |Rr| + |Rc - Rr| := by
        have := abs_sub_abs_le_abs_sub Rc Rr; linarith
      have : |Rc - Rr| * h ≤ 1 * 640 := mul_le_mul hRcd hh1 (by linarith) (by norm_num)
      nlinarith
    have hCb : C ≤ 16 := by linarith
    have hAcb : Ac ≤ 16 := by linarith
    refine ⟨?_, ?_, hbounds.1, hbounds.2⟩ <;> simp only [fpStep, htp, ite_true] <;>
      split_ifs with heq
    · -- Equal computed ends: the stay path.
      exact (stay_close rnd exp2c hr hexp2 vapour h helium o2 he a₁ t C R Ac Ar hh0 htp.le ht1 rfl
        hAc0 hAc1 hC hC0 hC1).1
    · obtain ⟨hdiv, hexp, -⟩ := segment_decay rnd exp2c hr hexp2 t h htp.le ht1 hh0
      have htmax : t ≤ binary64Max := by
        refine ht1.trans ?_
        unfold binary64Max
        have h1 : (2 : ℝ) ^ (40 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h2 : (2 : ℝ) ^ (40 : ℤ) = 2 ^ 40 := by norm_num
        nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
      have hd := binary64_decay_error rnd hr t h _ _ htp.le htmax hh0 hdiv hexp
      exact (fpSchreiner_error_and_value rnd hr exp2P1 C Ac Rc t h _ (W0 + 640) (1 / 2 ^ 46)
        exp2P1_near_log_two (by linarith) hAcb
        (by rw [abs_le]; constructor <;> linarith) hh0 hh1 htp.le ht1 hRct hRch (by linarith) hd
        (by norm_num)).1
    · -- Equal computed ends: the stay path, against the real ramp.
      have hstay := (stay_close rnd exp2c hr hexp2 vapour h helium o2 he a₁ t C C Ac Ac hh0 htp.le
        ht1 rfl hAc0 hAc1 hC hC0 hC1).2
      simp only [sub_self, abs_zero, max_self, zero_add] at hstay
      have hclose := schreiner_close C R Ac Ar 0 Rr (decayRate h) t hk htp.le
      rw [schreiner_stationary] at hclose
      -- The real ramp's whole pressure change is within `4·2^-47`.
      have hRr : t * |0 - Rr| ≤ 4 / 2 ^ 47 := by
        rw [zero_sub, abs_neg, mul_comm, hRrt]
        have : |A₂ - A₁| ≤ 4 / 2 ^ 47 := by
          have h12 : a₁ = a₂ := heq
          have hid : A₂ - A₁ = (A₂ - a₂) + (a₁ - A₁) := by rw [h12]; ring
          rw [hid]
          have := abs_add_le (A₂ - a₂) (a₁ - A₁)
          rw [abs_sub_comm] at ha2
          linarith
        calc fr * |A₂ - A₁| ≤ 1 * (4 / 2 ^ 47) := mul_le_mul hfr1 this (abs_nonneg _) (by norm_num)
          _ = 4 / 2 ^ 47 := by ring
      have := abs_sub_le (fpStay rnd exp2c vapour h helium o2 he a₁ t C)
        (haldane C Ac (decayRate h) t) (schreiner R Ar Rr (decayRate h) t)
      have := hmax |C - R| |Ac - Ar| hAc
      simp only [segmentBudget]
      have : (1 : ℝ) / (4 * 10 ^ 12) + 4 / 2 ^ 47 ≤ (W0 + 656) / 2 ^ 44 + 1 / 2 ^ 40 := by
        have : (0 : ℝ) ≤ (W0 + 656) / 2 ^ 44 := by positivity
        have : (1 : ℝ) / (4 * 10 ^ 12) + 4 / 2 ^ 47 ≤ 1 / 2 ^ 40 := by norm_num
        linarith
      linarith
    · obtain ⟨hdiv, hexp, -⟩ := segment_decay rnd exp2c hr hexp2 t h htp.le ht1 hh0
      have hstep := transit_step_close rnd hr C R Ac Ar Rc Rr t h _ _ (W0 + 640) (1 / 2 ^ 40) hC0 hCb
        hAc0 hAcb hh0 hh1 htp.le ht1 hRct hRch (by linarith) hρ hdiv hexp
      have := hmax |C - R| |Ac - Ar| hAc
      simp only [segmentBudget]
      have : (W0 + 640 + 16) / 2 ^ 44 = (W0 + 656) / 2 ^ 44 := by ring
      linarith
  | loopStay d sp o2 he t =>
    obtain ⟨hloop, ht0, ht1, hins⟩ := hok
    obtain ⟨o2', he', a', heq, hAc0, hAr0, hAc⟩ :=
      loop_inspired_close rnd hr vapour surface mpb helium sp o2 he d hvap hvapv hs0 hs1 hloop
    set Ac := fpInspired rnd vapour (fpFraction rnd helium o2' he') a'
    set Ar := realLoopInspired surface mpb sp helium o2 he d
    have hAr1 := hins helium
    have hAc1 : Ac ≤ 15 / 2 := by
      linarith [(abs_le.mp hAc).2, show (1 : ℝ) / 2 ^ 37 ≤ 1 / 10 by norm_num]
    have hfp : fpStep rnd exp2c vapour surface mpb h helium (.loopStay d sp o2 he t) C =
        fpStay rnd exp2c vapour h helium o2' he' a' t C := heq exp2c h t C
    obtain ⟨hv, hb⟩ := stay_close rnd exp2c hr hexp2 vapour h helium o2' he' a' t C R Ac Ar hh0 ht0
      ht1 rfl hAc0 hAc1 hC hC0 hC1
    have hcont := haldane_containment R Ar (decayRate h) t hk.le ht0
    refine ⟨hfp ▸ hv, ?_, le_trans (le_min hR0 hAr0) hcont.1, le_trans hcont.2 (max_le hR1 hAr1)⟩
    rw [hfp]
    simp only [segmentBudget]
    have hm : max |C - R| |Ac - Ar| ≤ max |C - R| (1 / 2 ^ 41) + 1 / 2 ^ 37 := by
      have h1 : |C - R| ≤ max |C - R| (1 / 2 ^ 41) := le_max_left _ _
      have h2 : (0 : ℝ) ≤ max |C - R| (1 / 2 ^ 41) := le_trans (abs_nonneg _) h1
      exact max_le (by linarith) (by linarith)
    exact hb.trans (by linarith)
  | loopMove d₁ d₂ sp o2 he t =>
    obtain ⟨⟨hd10, hd11, hsp0, hsp1, hhe, hhev, hsum, ho⟩, ⟨hd20, hd21, -⟩, ⟨hsep₁, hsep₁'⟩,
      ⟨hsep₂, hsep₂'⟩, hspan, ht1, hfast, hsteep, hins⟩ := hok
    have ha₁ := fpAmbient_error rnd hr surface d₁ mpb hs0 hs1 hd10 hd11
    have ha₂ := fpAmbient_error rnd hr surface d₂ mpb hs0 hs1 hd20 hd21
    have hin₁ := (hins helium).1
    have hin₂ := (hins helium).2
    rw [realLoopInspired_eq] at hin₁ hin₂
    obtain ⟨hv, hb, hR'0, hR'1⟩ := loopLeg_close rnd exp2c hr hexp2 vapour h W0 helium sp o2 he
      (fpAmbient rnd surface d₁ mpb) (fpAmbient rnd surface d₂ mpb) (realAmbient surface mpb d₁)
      (realAmbient surface mpb d₂) t C R hvap hvap' hh0 hh1 hW0 hW1 hsp0 hsp1 hhe hhev hsum ho
      ha₁ ha₂ (fpAmbient_range rnd hr surface d₁ mpb hs0 hs1 hd10 hd11)
      (fpAmbient_range rnd hr surface d₂ mpb hs0 hs1 hd20 hd21)
      (by unfold realAmbient; constructor <;> linarith)
      (by unfold realAmbient; constructor <;> linarith) hsep₁ hsep₂ hsep₁' hsep₂'
      hspan ht1 hfast hsteep hin₁ hin₂ hR0 hR1 hCR
    have hfp : fpStep rnd exp2c vapour surface mpb h helium (.loopMove d₁ d₂ sp o2 he t) C =
        fpLoopRamp rnd exp2c vapour h helium sp o2 he (fpAmbient rnd surface d₁ mpb)
          (fpAmbient rnd surface d₂ mpb) t C := rfl
    have hre : realStep surface mpb h helium (.loopMove d₁ d₂ sp o2 he t) R =
        tensionRun R (legInput sp o2 he helium (realAmbient surface mpb d₁)
          (realAmbient surface mpb d₂) t) (decayRate h) t := rfl
    rw [hfp, hre]
    refine ⟨hv, ?_, hR'0, hR'1⟩
    simp only [segmentBudget]
    have hm : max |C - R| (1 / 2 ^ 37) ≤ max |C - R| (1 / 2 ^ 41) + 1 / 2 ^ 37 := by
      have h1 : |C - R| ≤ max |C - R| (1 / 2 ^ 41) := le_max_left _ _
      have h2 : (0 : ℝ) ≤ max |C - R| (1 / 2 ^ 41) := le_trans (abs_nonneg _) h1
      exact max_le (by linarith) (by linarith)
    linarith

/-- A whole run, for one gas: the computed tension is a binary64 value in
`[0, 7.5]` (nonnegative because the model accepted every update), within
`e + Σ budget` of the real one, and the real one stays in `[0, 7.4]`. -/
theorem run_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour surface mpb h W0 : ℝ) (helium : Bool)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hvapv : Binary64Value vapour)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2) (hh0 : 1 ≤ h) (hh1 : h ≤ 640)
    (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192) :
    ∀ (segs : List Segment) (C R e : ℝ), (∀ s ∈ segs, SegmentOK surface mpb W0 s) →
      Binary64Value C → 0 ≤ R → R ≤ 37 / 5 → |C - R| ≤ e → 1 / 2 ^ 41 ≤ e →
      e + (segs.map (segmentBudget W0)).sum ≤ 1 / 40 →
      AcceptedRun (fpStep rnd exp2c vapour surface mpb h helium) segs C →
      Binary64Value (runDive (fpStep rnd exp2c vapour surface mpb h helium) segs C) ∧
      |runDive (fpStep rnd exp2c vapour surface mpb h helium) segs C -
        runDive (realStep surface mpb h helium) segs R| ≤ e + (segs.map (segmentBudget W0)).sum ∧
      0 ≤ runDive (fpStep rnd exp2c vapour surface mpb h helium) segs C ∧
      runDive (fpStep rnd exp2c vapour surface mpb h helium) segs C ≤ 15 / 2 ∧
      0 ≤ runDive (realStep surface mpb h helium) segs R ∧
      runDive (realStep surface mpb h helium) segs R ≤ 37 / 5 := by
  intro segs
  induction segs with
  | nil =>
    intro C R e _ hC hR0 hR1 hCR _ hsum hacc
    simp only [runDive, List.map_nil, List.sum_nil, add_zero] at hsum ⊢
    have := (abs_le.mp hCR).2
    exact ⟨hC, hCR, hacc, by linarith, hR0, hR1⟩
  | cons s rest ih =>
    intro C R e hok hC hR0 hR1 hCR he hsum hacc
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    obtain ⟨hC0, hacc'⟩ := hacc
    have hrest0 : 0 ≤ (rest.map (segmentBudget W0)).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨s', -, rfl⟩ := List.mem_map.mp hx
        exact segmentBudget_nonneg W0 hW0 s')
    have hb0 := segmentBudget_nonneg W0 hW0 s
    have hC1 : C ≤ 15 / 2 := by have := (abs_le.mp hCR).2; linarith
    have hCR40 : |C - R| ≤ 1 / 40 := by
      have : 0 ≤ segmentBudget W0 s + (rest.map (segmentBudget W0)).sum := by linarith
      linarith
    obtain ⟨hv, hstep, hR'0, hR'1⟩ := step_close rnd exp2c hr hexp2 vapour surface mpb h W0 helium s
      hvap hvap' hvapv hs0 hs1 hh0 hh1 hW0 hW1 (hok s (List.mem_cons_self ..)) C R hC hC0 hC1 hR0 hR1
      hCR40
    have hmax : max |C - R| (1 / 2 ^ 41) ≤ e := max_le hCR he
    have := ih (fpStep rnd exp2c vapour surface mpb h helium s C)
      (realStep surface mpb h helium s R) (e + segmentBudget W0 s)
      (fun s' hs' => hok s' (List.mem_cons_of_mem _ hs')) hv hR'0 hR'1 (by linarith) (by linarith)
      (by linarith) hacc'
    simp only [runDive]
    refine ⟨this.1, ?_, this.2.2⟩
    linarith [this.2.1]

/-- A dive given as a list of stays and moves, run on both inert gases of one
compartment from its stored tensions, then a ceiling, all in binary64: at the
ceiling the model reports, and at every deeper pressure up to 16 bar, the real
model on the real tensions falls short of its allowance by at most
`2^-30 + 140 δ` bar, for `δ = 2^-41 + Σ budget`. The GF reference is the one
the model refreshes in f64. -/
theorem fpDive_model_ceiling (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c)
    (vapour surface mpb low high aN aHe bN bHe hN hHe W0 n0 he0 : ℝ) (segs : List Segment)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hvapv : Binary64Value vapour)
    (hs : Binary64Value surface) (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2)
    (hl0 : 0 ≤ low) (hlh : low ≤ high) (hh1 : high ≤ 1)
    (haN : 1 / 5 ≤ aN ∧ aN ≤ 9 / 5) (haHe : 1 / 5 ≤ aHe ∧ aHe ≤ 9 / 5)
    (hbN : 21 / 50 ≤ bN ∧ bN ≤ 49 / 50) (hbHe : 21 / 50 ≤ bHe ∧ bHe ≤ 49 / 50)
    (hda : |aHe - aN| ≤ 1 / 2) (hdb : |bHe - bN| ≤ 1 / 10)
    (hhN : 1 ≤ hN ∧ hN ≤ 640) (hhHe : 1 ≤ hHe ∧ hHe ≤ 640)
    (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192)
    -- The dive: every segment in the domain, with budgets summing to at most `2^-20 - 2^-41`.
    (hok : ∀ s ∈ segs, SegmentOK surface mpb W0 s)
    (hbudget : 1 / 2 ^ 41 + (segs.map (segmentBudget W0)).sum ≤ 1 / 2 ^ 20)
    -- The stored state: binary64 tensions in range, and the model accepted every update.
    (hn0 : Binary64Value n0) (hn0' : 0 ≤ n0 ∧ n0 ≤ 37 / 5)
    (hh0 : Binary64Value he0) (hh0' : 0 ≤ he0 ∧ he0 ≤ 37 / 5)
    (haccN : AcceptedRun (fpStep rnd exp2c vapour surface mpb hN false) segs n0)
    (haccH : AcceptedRun (fpStep rnd exp2c vapour surface mpb hHe true) segs he0)
    -- The compartment has breathed air: its real total is at least a quarter bar.
    (hτ : 1 / 4 ≤ runDive (realStep surface mpb hN false) segs n0 +
      runDive (realStep surface mpb hHe true) segs he0)
    -- The reference, refreshed in f64 from the computed state of all compartments.
    {m : ℕ} (i : Fin m) (Tm am bm : Fin m → ℝ) (owes : Bool) (previous : Option ℝ)
    (hTi : Tm i = rnd (runDive (fpStep rnd exp2c vapour surface mpb hN false) segs n0 +
      runDive (fpStep rnd exp2c vapour surface mpb hHe true) segs he0))
    (hai : am i = fpBlend rnd (runDive (fpStep rnd exp2c vapour surface mpb hN false) segs n0)
      (runDive (fpStep rnd exp2c vapour surface mpb hHe true) segs he0) aN aHe)
    (hbi : bm i = fpBlend rnd (runDive (fpStep rnd exp2c vapour surface mpb hN false) segs n0)
      (runDive (fpStep rnd exp2c vapour surface mpb hHe true) segs he0) bN bHe)
    (hTm : ∀ j, 0 ≤ Tm j ∧ Tm j ≤ 16) (ham : ∀ j, 0 ≤ am j ∧ am j ≤ 2)
    (hbm : ∀ j, 2 / 5 ≤ bm j ∧ bm j ≤ 1)
    (hfirst : Binary64Value (effectiveReference surface
        (fpRefreshReference rnd low surface Tm am bm owes previous)) ∧
      0 ≤ effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous) ∧
      effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous) ≤ 16) :
    let nC := runDive (fpStep rnd exp2c vapour surface mpb hN false) segs n0
    let hC := runDive (fpStep rnd exp2c vapour surface mpb hHe true) segs he0
    let nR := runDive (realStep surface mpb hN false) segs n0
    let hR := runDive (realStep surface mpb hHe true) segs he0
    let first := effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous)
    let c := fpCompartmentCeiling rnd low high first surface (fpBlend rnd nC hC aN aHe)
      (fpBlend rnd nC hC bN bHe) (rnd (nC + hC))
    ∀ p, c ≤ p → p ≤ 16 →
      nR + hR - (1 / 2 ^ 30 + 140 * (1 / 2 ^ 41 + (segs.map (segmentBudget W0)).sum)) ≤
        slidingAllowed low high first surface (blendedCoefficient nR hR aN aHe)
          (blendedCoefficient nR hR bN bHe) p := by
  intro nC hC nR hR first c p hcp hp16
  obtain ⟨hfv, hf0, hf1⟩ := hfirst
  have hsum : 1 / 2 ^ 41 + (segs.map (segmentBudget W0)).sum ≤ 1 / 40 :=
    hbudget.trans (by norm_num)
  obtain ⟨hvN, heN, hCN0, hCN1, hRN0, -⟩ := run_close rnd exp2c hr hexp2 vapour surface mpb hN W0
    false hvap hvap' hvapv hs0 hs1 hhN.1 hhN.2 hW0 hW1 segs n0 n0 (1 / 2 ^ 41) hok hn0 hn0'.1 hn0'.2
    (by simp) le_rfl hsum haccN
  obtain ⟨hvH, heH, hCH0, hCH1, hRH0, -⟩ := run_close rnd exp2c hr hexp2 vapour surface mpb hHe W0
    true hvap hvap' hvapv hs0 hs1 hhHe.1 hhHe.2 hW0 hW1 segs he0 he0 (1 / 2 ^ 41) hok hh0 hh0'.1 hh0'.2
    (by simp) le_rfl hsum haccH
  have href : surface < first → rnd (nC + hC) - 1 / 2 ^ 31 ≤
      allowedTension (fpBlend rnd nC hC aN aHe) (fpBlend rnd nC hC bN bHe) low first := by
    intro hsf
    cases hrr : fpRefreshReference rnd low surface Tm am bm owes previous with
    | none =>
      simp only [first, effectiveReference, hrr, Option.getD_none] at hsf
      exact absurd hsf (lt_irrefl _)
    | some r =>
      simp only [first, effectiveReference, hrr, Option.getD_some] at hsf ⊢
      have := fpRefreshReference_covers rnd hr low surface Tm am bm owes previous hl0
        (hlh.trans hh1) hTm ham hbm r hrr hsf i
      rwa [hTi, hai, hbi] at this
  exact fpCeiling_safe_of_close rnd hr low high first surface aN aHe bN bHe nR hR nC hC _
    hl0 hlh hh1 haN haHe hbN hbHe hda hdb hfv hs hs0 (by linarith) hf0 hf1 hRN0 hRH0 hτ hvN hvH
    hCN0 (by linarith) hCH0 (by linarith) (by
      have : 0 ≤ (segs.map (segmentBudget W0)).sum :=
        List.sum_nonneg (fun x hx => by
          obtain ⟨s', -, rfl⟩ := List.mem_map.mp hx
          exact segmentBudget_nonneg W0 hW0 s')
      positivity) hbudget heN heH href p hcp hp16

end DecoSpec
