import DecoSpec.DiveModel

/-! A rebreather loop leg in any position, under binary64 rounding.

`ramp_loop_unchecked` cuts a leg at each computed boundary strictly inside it
and runs each piece as a transit on the equivalent gas at the regime of its
rounded midpoint. The real leg breathes the loop's inspired pressure along a
linear depth change (`tensionRun`), which is continuous across the boundaries.
This file bounds the computed leg against the real one, including legs that
cross a boundary. -/
namespace DecoSpec

/-- `fpInspired_error_loose` with no margin above water vapour: the real driving
pressure may sit just below it, as at a piece that starts on a computed
boundary. -/
theorem fpInspired_error_any (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour fc fr ac ar : ℝ) (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56)
    (hfc0 : 0 ≤ fc) (hf : |fc - fr| ≤ 1 / 2 ^ 42) (hfr1 : fr ≤ 1)
    (ha : |ac - ar| ≤ 4 / 2 ^ 47) (har0 : 0 ≤ ar) (har1 : ar ≤ 16) :
    |fpInspired rnd vapour fc ac - fr * (ar - 627 / 10000)| ≤ 600 / 2 ^ 47 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hva := abs_le.mp hvap
  have haa := abs_le.mp ha
  have hbd : |ac - vapour| ≤ 64 := by rw [abs_le]; constructor <;> linarith
  have r1 := e (ac - vapour) hbd
  set B := rnd (ac - vapour)
  set Br := ar - 627 / 10000
  have hBr : |Br| ≤ 16 := by simp only [Br]; rw [abs_le]; constructor <;> linarith
  have hB : |B - Br| ≤ 6 / 2 ^ 47 := by
    have hid : B - Br = (B - (ac - vapour)) + (ac - ar) - (vapour - 627 / 10000) := by
      simp only [Br]; ring
    rw [hid]
    have := abs_sub ((B - (ac - vapour)) + (ac - ar)) (vapour - 627 / 10000)
    have := abs_add_le (B - (ac - vapour)) (ac - ar)
    have : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 := by norm_num
    linarith
  have hfc1 : fc ≤ 2 := by linarith [(abs_le.mp hf).2, show (1 : ℝ) / 2 ^ 42 ≤ 1 by norm_num]
  have hBb : |B| ≤ 17 := by
    have := abs_sub_abs_le_abs_sub B Br
    have : (6 : ℝ) / 2 ^ 47 ≤ 1 := by norm_num
    linarith
  have hprod : |fc * B| ≤ 64 := by
    rw [abs_mul, abs_of_nonneg hfc0]; nlinarith [abs_nonneg B]
  have r2 := e (fc * B) hprod
  unfold fpInspired
  have hid : rnd (fc * B) - fr * Br = (rnd (fc * B) - fc * B) + fc * (B - Br) + (fc - fr) * Br := by
    ring
  rw [hid]
  have h1 : |fc * (B - Br)| ≤ 2 * (6 / 2 ^ 47) := by
    rw [abs_mul, abs_of_nonneg hfc0]; exact mul_le_mul hfc1 hB (abs_nonneg _) (by norm_num)
  have h2 : |(fc - fr) * Br| ≤ 1 / 2 ^ 42 * 16 := by
    rw [abs_mul]; exact mul_le_mul hf hBr (abs_nonneg _) (by positivity)
  have := abs_add_le ((rnd (fc * B) - fc * B) + fc * (B - Br)) ((fc - fr) * Br)
  have := abs_add_le (rnd (fc * B) - fc * B) (fc * (B - Br))
  have : (1 : ℝ) / 2 ^ 47 + 2 * (6 / 2 ^ 47) + 1 / 2 ^ 42 * 16 ≤ 600 / 2 ^ 47 := by norm_num
  linarith

-- 2^-1074 and binary64Max are past Lean's default limits on literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- One piece of a loop leg: a transit between computed shifted ambient pressures
`p₁ ≠ p₂`, each within `4·2^-47` of `P₁`, `P₂` (at least `1/20` bar, and at
least `2^-31` bar apart), on a gas whose computed fraction is within `2^-42` of
`fr`. Its tension may start slightly negative, as an intermediate piece's can.
The result is a binary64 value within the larger of the incoming difference and
`2^-37`, plus `(W + 5136)/2^44 + 2^-37`, of the real Schreiner update. -/
theorem loopPiece_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour h W : ℝ) (helium : Bool)
    (o2 he p₁ p₂ P₁ P₂ fr t C R : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (hW1 : W ≤ 2 ^ 20 - 5120)
    (ht0 : 1 / 2 ^ 40 ≤ t) (ht1 : t ≤ 2 ^ 40)
    (hfc0 : 0 ≤ fpFraction rnd helium o2 he) (hfc : |fpFraction rnd helium o2 he - fr| ≤ 1 / 2 ^ 42)
    (hfr0 : 0 ≤ fr) (hfr1 : fr ≤ 1)
    (hp₁ : |p₁ - P₁| ≤ 4 / 2 ^ 47) (hp₂ : |p₂ - P₂| ≤ 4 / 2 ^ 47)
    (hP₁ : 1 / 20 ≤ P₁ ∧ P₁ ≤ 16) (hP₂ : 1 / 20 ≤ P₂ ∧ P₂ ≤ 16)
    (hsep : 1 / 2 ^ 31 ≤ |P₂ - P₁|) (hsteep : |P₂ - P₁| * 640 ≤ W * t)
    (hin : fr * (P₁ - 627 / 10000) ≤ 15 / 2)
    (hC0 : -1 / 10 ≤ C) (hC1 : C ≤ 15 / 2) :
    Binary64Value (fpTransitAt rnd exp2c vapour h helium o2 he p₁ p₂ t C) ∧
      |fpTransitAt rnd exp2c vapour h helium o2 he p₁ p₂ t C -
        schreiner R (fr * (P₁ - 627 / 10000)) (fr * (P₂ - P₁) / t) (decayRate h) t| ≤
        max |C - R| (1 / 2 ^ 37) + ((W + 5136) / 2 ^ 44 + 1 / 2 ^ 37) := by
  have hk : 0 < decayRate h := decayRate_positive h (by linarith)
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
  have hne : p₁ ≠ p₂ := by
    intro heq
    have h1 := abs_le.mp hp₁
    have h2 := abs_le.mp hp₂
    have : |P₂ - P₁| ≤ 8 / 2 ^ 47 := by rw [abs_le]; constructor <;> linarith
    have : (8 : ℝ) / 2 ^ 47 < 1 / 2 ^ 31 := by norm_num
    linarith
  set fc := fpFraction rnd helium o2 he
  have hAc := fpInspired_error_any rnd hr vapour fc fr p₁ P₁ hvap hfc0 hfc hfr1 hp₁ (by linarith)
    hP₁.2
  set Ac := fpInspired rnd vapour fc p₁
  set Ar := fr * (P₁ - 627 / 10000)
  have hAr : -1 / 50 ≤ Ar := by
    have : -1 / 50 ≤ P₁ - 627 / 10000 := by linarith
    simp only [Ar]; nlinarith
  have hAca := abs_le.mp hAc
  obtain ⟨hdiv, hexp, -⟩ := segment_decay rnd exp2c hr hexp2 t h htp.le ht1 hh0
  have hρ := fpRate_error_loose rnd hr vapour fc fr p₁ P₁ p₂ P₂ t hfc hfr0 hfr1 hp₁ hp₂
    ⟨by linarith, hP₁.2⟩ ⟨by linarith, hP₂.2⟩ hvap' ht0 ht1
  set Rc := rnd (rnd (fc * rnd (rnd (p₂ - vapour) - rnd (p₁ - vapour))) / t)
  set Rr := fr * (P₂ - P₁) / t
  have hinvt : 1 / t ≤ 2 ^ 40 := by
    rw [div_le_iff₀ htp]; have := mul_le_mul_of_nonneg_left ht0 (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
    norm_num at this ⊢; linarith
  have hRcd : |Rc - Rr| ≤ 8 := by
    have : |Rc - Rr| = t * |Rc - Rr| * (1 / t) := by field_simp
    rw [this]
    calc t * |Rc - Rr| * (1 / t) ≤ 1 / 2 ^ 37 * 2 ^ 40 :=
          mul_le_mul hρ hinvt (by positivity) (by positivity)
      _ = 8 := by norm_num
  have hRrt : |Rr| * t = fr * |P₂ - P₁| := by
    simp only [Rr]; rw [abs_div, abs_mul, abs_of_nonneg hfr0, abs_of_pos htp]; field_simp
  have hΔ : |P₂ - P₁| ≤ 16 - 1 / 20 := by rw [abs_le]; constructor <;> linarith
  have hRrt' : |Rr| * t ≤ 16 - 1 / 20 := by
    rw [hRrt]
    calc fr * |P₂ - P₁| ≤ 1 * (16 - 1 / 20) := mul_le_mul hfr1 hΔ (abs_nonneg _) (by norm_num)
      _ = 16 - 1 / 20 := by ring
  have hRrh : |Rr| * h ≤ W := by
    have : |Rr| * t * h ≤ |P₂ - P₁| * 640 := by
      rw [hRrt]
      calc fr * |P₂ - P₁| * h ≤ 1 * |P₂ - P₁| * 640 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfr1 (abs_nonneg _)) hh1 (by linarith)
              (by positivity)
        _ = |P₂ - P₁| * 640 := by ring
    have : |Rr| * h * t ≤ W * t := by nlinarith
    exact le_of_mul_le_mul_right this htp
  have hRct : |Rc| * t ≤ 16 := by
    have : |Rc| ≤ |Rr| + |Rc - Rr| := by have := abs_sub_abs_le_abs_sub Rc Rr; linarith
    have : |Rc| * t ≤ |Rr| * t + t * |Rc - Rr| := by nlinarith
    have : (1 : ℝ) / 2 ^ 37 ≤ 1 / 20 := by norm_num
    linarith
  have hRch : |Rc| * h ≤ W + 5120 := by
    have : |Rc| ≤ |Rr| + |Rc - Rr| := by have := abs_sub_abs_le_abs_sub Rc Rr; linarith
    have : |Rc - Rr| * h ≤ 8 * 640 := mul_le_mul hRcd hh1 (by linarith) (by norm_num)
    nlinarith
  have htmax : t ≤ binary64Max := by
    refine ht1.trans ?_
    unfold binary64Max
    have h1 : (2 : ℝ) ^ (40 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (40 : ℤ) = 2 ^ 40 := by norm_num
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
  have hd := binary64_decay_error rnd hr t h _ _ htp.le htmax hh0 hdiv hexp
  have hsmall : (600 : ℝ) / 2 ^ 47 ≤ 1 / 100 := by norm_num
  -- The rounded kernel against the real one from the same state and inputs; its
  -- rate's coefficient is in `[0, t]`, so a rate a little off `16/t` stays near.
  have hcore := fpSchreiner_error_and_value rnd hr exp2P1 C Ac Rc t h _ (W + 5120) (1 / 2 ^ 46)
    exp2P1_near_log_two (by linarith) (by linarith) (by rw [abs_le]; constructor <;> linarith)
    hh0 hh1 htp.le ht1 hRct hRch (by linarith) hd (by norm_num)
  have hclose := schreiner_close C R Ac Ar Rc Rr (decayRate h) t hk htp.le
  have hAA : |Ac - Ar| ≤ 1 / 2 ^ 37 := hAc.trans (by norm_num)
  have hm : max |C - R| |Ac - Ar| ≤ max |C - R| (1 / 2 ^ 37) := max_le_max le_rfl hAA
  have hfp : fpTransitAt rnd exp2c vapour h helium o2 he p₁ p₂ t C =
      fpSchreiner rnd exp2P1 C Ac Rc t h (exp2c (rnd (-t / h))) := by
    unfold fpTransitAt; rw [ite_eq_left htp, ite_eq_right hne]
  rw [hfp]
  refine ⟨hcore.1, ?_⟩
  have := abs_sub_le (fpSchreiner rnd exp2P1 C Ac Rc t h (exp2c (rnd (-t / h))))
    (schreiner C Ac Rc (decayRate h) t) (schreiner R Ar Rr (decayRate h) t)
  have hc2 := hcore.2
  have : (16 + 2 * (W + 5120)) * (1 / 2 ^ 46) + (W + 5120 + 16) / 2 ^ 45 ≤ (W + 5136) / 2 ^ 44 := by
    have : (16 + 2 * (W + 5120)) * (1 / 2 ^ 46) + (W + 5120 + 16) / 2 ^ 45 =
        (W + 5132) / 2 ^ 44 := by ring
    rw [this]; apply div_le_div_of_nonneg_right (by linarith) (by norm_num)
  linarith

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

/-- The regime `drive_at` takes at a computed ambient pressure `x`, compared with
the rounded boundaries: its shift is exact, and its gas fraction is within
`2^-42` of the regime's real share. -/
theorem loop_drive_any (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour : ℝ) (helium : Bool) (sp o2 he x : ℝ)
    (hhe : 0 ≤ he) (hhev : Binary64Value he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) :
    ∃ fr, 0 ≤ fr ∧ fr ≤ 1 ∧
      0 ≤ fpFraction rnd helium (fpLoopDrive rnd vapour sp o2 he x).2.1
        (fpLoopDrive rnd vapour sp o2 he x).2.2 ∧
      |fpFraction rnd helium (fpLoopDrive rnd vapour sp o2 he x).2.1
        (fpLoopDrive rnd vapour sp o2 he x).2.2 - fr| ≤ 1 / 2 ^ 42 ∧
      ((x ≤ rnd (sp + vapour) ∧ (fpLoopDrive rnd vapour sp o2 he x).1 = 0 ∧ fr = 0) ∨
        (¬ x ≤ rnd (sp + vapour) ∧ 0 < o2 ∧ rnd (rnd (sp / o2) + vapour) ≤ x ∧
          (fpLoopDrive rnd vapour sp o2 he x).1 = 0 ∧ fr = realFraction helium o2 he) ∨
        (¬ x ≤ rnd (sp + vapour) ∧ ¬ (0 < o2 ∧ rnd (rnd (sp / o2) + vapour) ≤ x) ∧
          (fpLoopDrive rnd vapour sp o2 he x).1 = sp ∧
          fr = if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2))) := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  obtain ⟨hn0, hn⟩ := fpNitrogenFraction_error rnd hr o2 he ho0 hhe hsum
  set n2 := fpNitrogenFraction rnd o2 he
  have hni : |n2 + he| ≤ 64 := by
    have := abs_le.mp hn; rw [abs_le]; constructor <;> linarith
  have ri := e (n2 + he) hni
  set inert := rnd (n2 + he)
  have hinert : |inert - (1 - o2)| ≤ 3 / 2 ^ 47 := by
    have hid : inert - (1 - o2) = (inert - (n2 + he)) + (n2 - (1 - o2 - he)) := by ring
    rw [hid]; have := abs_add_le (inert - (n2 + he)) (n2 - (1 - o2 - he)); linarith
  have hin : 9 / 20 ≤ inert := by
    have := (abs_le.mp hinert).1; have : (3 : ℝ) / 2 ^ 47 ≤ 1 / 20 := by norm_num
    linarith
  have hinert0 : ¬ inert ≤ 0 := by intro h; linarith
  by_cases hox : x ≤ rnd (sp + vapour)
  · have hd : fpLoopDrive rnd vapour sp o2 he x = (0, 1, 0) := by
      unfold fpLoopDrive; rw [ite_eq_left (Or.inr hox)]
    have h0 : fpFraction rnd helium 1 0 = 0 := by
      cases helium <;> simp only [fpFraction, fpNitrogenFraction, ite_true, Bool.false_eq_true,
        ite_false, add_zero]
      rw [binary64_nearest_exact _ _ binary64Value_one (hr 1 (by norm_num)), sub_self,
        binary64_nearest_exact _ _ binary64Value_zero (hr 0 (by norm_num))]
    refine ⟨0, le_rfl, zero_le_one, ?_, ?_, Or.inl ⟨hox, by rw [hd], rfl⟩⟩
    · rw [hd]; simp only [h0, le_refl]
    · rw [hd]; simp only [h0, sub_zero, abs_zero]; positivity
  have hcomp : ¬ (inert ≤ 0 ∨ x ≤ rnd (sp + vapour)) := by
    rintro (h | h)
    · exact hinert0 h
    · exact hox h
  by_cases hdil : 0 < o2 ∧ rnd (rnd (sp / o2) + vapour) ≤ x
  · have hd : fpLoopDrive rnd vapour sp o2 he x = (0, o2, he) := by
      unfold fpLoopDrive; rw [ite_eq_right hcomp, ite_eq_left hdil]
    obtain ⟨hf0, hf1, hfc0, hfc⟩ : 0 ≤ realFraction helium o2 he ∧ realFraction helium o2 he ≤ 1 ∧
        0 ≤ fpFraction rnd helium o2 he ∧
        |fpFraction rnd helium o2 he - realFraction helium o2 he| ≤ 2 / 2 ^ 47 := by
      cases helium with
      | true =>
        simp only [realFraction, fpFraction, ite_true, sub_self, abs_zero]
        exact ⟨hhe, by linarith, hhe, by positivity⟩
      | false =>
        simp only [realFraction, fpFraction, Bool.false_eq_true, ite_false]
        exact ⟨by linarith, by linarith, hn0, hn⟩
    refine ⟨realFraction helium o2 he, hf0, hf1, ?_, ?_,
      Or.inr (Or.inl ⟨hox, hdil.1, hdil.2, by rw [hd], rfl⟩)⟩
    · rw [hd]; exact hfc0
    · rw [hd]; exact hfc.trans (by norm_num)
  have hd : fpLoopDrive rnd vapour sp o2 he x = (sp, 0, rnd (he / inert)) := by
    unfold fpLoopDrive; rw [ite_eq_right hcomp, ite_eq_right hdil]
  have hheI : he ≤ inert := nearest_ge_of_representable _ _ _ hhev (by linarith)
    (hr _ (hdom _ hni))
  have hq : |he / inert| ≤ 64 := by
    rw [abs_of_nonneg (div_nonneg hhe (by linarith))]
    rw [div_le_iff₀ (by linarith)]; linarith
  have rs := e (he / inert) hq
  set share := rnd (he / inert)
  have hsv : Binary64Value share := (hr _ (hdom _ hq)).1
  have hs0' : 0 ≤ share := nearest_ge_of_representable _ _ _ binary64Value_zero
    (div_nonneg hhe (by linarith)) (hr _ (hdom _ hq))
  have hs1' : share ≤ 1 := nearest_le_of_representable _ _ _ binary64Value_one
    ((div_le_one (by linarith)).mpr hheI) (hr _ (hdom _ hq))
  have hI : 0 < 1 - o2 := by linarith
  have hshare : |share - he / (1 - o2)| ≤ 16 / 2 ^ 47 := by
    have hdiff : |he / inert - he / (1 - o2)| ≤ 15 / 2 ^ 47 := by
      rw [div_sub_div _ _ (by linarith) (ne_of_gt hI), abs_div,
        abs_of_pos (mul_pos (by linarith) hI), div_le_iff₀ (mul_pos (by linarith) hI)]
      rw [show he * (1 - o2) - inert * he = he * ((1 - o2) - inert) by ring, abs_mul,
        abs_of_nonneg hhe, abs_sub_comm]
      have h1 : he * |inert - (1 - o2)| ≤ 1 * (3 / 2 ^ 47) :=
        mul_le_mul (by linarith) hinert (abs_nonneg _) (by norm_num)
      have h2 : 1 / 5 ≤ inert * (1 - o2) := by nlinarith
      have h3 : (1 : ℝ) * (3 / 2 ^ 47) ≤ 15 / 2 ^ 47 * (1 / 5) := by norm_num
      have h4 : 15 / 2 ^ 47 * (1 / 5) ≤ 15 / 2 ^ 47 * (inert * (1 - o2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have := abs_sub_le share (he / inert) (he / (1 - o2))
    linarith
  have hshr1 : he / (1 - o2) ≤ 1 := (div_le_one hI).mpr (by linarith)
  have hshr0 : 0 ≤ he / (1 - o2) := div_nonneg hhe hI.le
  obtain ⟨hfc0, hfc, hfr1, hfr0⟩ : 0 ≤ fpFraction rnd helium 0 share ∧
      |fpFraction rnd helium 0 share -
        (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2))| ≤ 1 / 2 ^ 42 ∧
      (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) ≤ 1 ∧
      0 ≤ (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) := by
    cases helium with
    | true =>
      simp only [fpFraction, ite_true]
      exact ⟨hs0', hshare.trans (by norm_num), hshr1, hshr0⟩
    | false =>
      simp only [fpFraction, fpNitrogenFraction, Bool.false_eq_true, ite_false, zero_add]
      rw [binary64_nearest_exact _ _ hsv (hr _ (hdom _ (by rw [abs_of_nonneg hs0']; linarith)))]
      have hn2r : (1 - o2 - he) / (1 - o2) = 1 - he / (1 - o2) := by field_simp
      rw [hn2r]
      have h1 := e (1 - share) (by rw [abs_le]; constructor <;> linarith)
      refine ⟨nearest_ge_of_representable _ _ _ binary64Value_zero (by linarith)
        (hr _ (hdom _ (by rw [abs_le]; constructor <;> linarith))), ?_, by linarith, by linarith⟩
      have := abs_sub_le (rnd (1 - share)) (1 - share) (1 - he / (1 - o2))
      rw [show 1 - share - (1 - he / (1 - o2)) = -(share - he / (1 - o2)) by ring, abs_neg] at this
      have : (1 : ℝ) / 2 ^ 47 + 16 / 2 ^ 47 ≤ 1 / 2 ^ 42 := by norm_num
      linarith
  refine ⟨_, hfr0, hfr1, ?_, ?_, Or.inr (Or.inr ⟨hox, hdil, by rw [hd], rfl⟩)⟩
  · rw [hd]; exact hfc0
  · rw [hd]; exact hfc

/-- A computed piece `[p, q]` with no computed boundary strictly inside, its
regime taken at a midpoint `m` within `3·2^-47` of the true one: every point of
it lies within `9·2^-47` bar of that regime's real range, given computed
boundaries within `3·2^-47` of the real ones. -/
theorem piece_regime_slack (p q m x k₁ c₁ : ℝ)
    (hm : |m - (p + q) / 2| ≤ 3 / 2 ^ 47) (hk : |k₁ - c₁| ≤ 3 / 2 ^ 47)
    (hside : k₁ ≤ min p q ∨ max p q ≤ k₁) (hx : min p q ≤ x ∧ x ≤ max p q) :
    (m ≤ k₁ → x ≤ c₁ + 9 / 2 ^ 47) ∧ (k₁ ≤ m → c₁ - 9 / 2 ^ 47 ≤ x) := by
  have hma := abs_le.mp hm
  have hka := abs_le.mp hk
  have h1 := min_le_left p q
  have h2 := min_le_right p q
  have h3 := le_max_left p q
  have h4 := le_max_right p q
  have hmm : min p q + max p q = p + q := min_add_max p q
  constructor
  · intro hmk
    rcases hside with h | h <;> linarith
  · intro hmk
    rcases hside with h | h <;> linarith

/-- The loop's real inspired pressure moves no more than the ambient pressure. -/
theorem realLoopAt_lip (sp o2 he : ℝ) (helium : Bool) (hsp0 : 0 ≤ sp) (hhe : 0 ≤ he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) (x y : ℝ) :
    |realLoopAt sp o2 he helium x - realLoopAt sp o2 he helium y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := realLoopAt_mono_lip sp o2 he helium hsp0 hhe hsum ho0 ho1 x y h
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h2
  · obtain ⟨h1, h2⟩ := realLoopAt_mono_lip sp o2 he helium hsp0 hhe hsum ho0 ho1 y x h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h2

/-- A property of every consecutive pair along `p, rest`. -/
def ChainOK (P : ℝ → ℝ → Prop) : ℝ → List ℝ → Prop
  | _, [] => True
  | p, q :: rest => P p q ∧ ChainOK P q rest

/-- A piece's duration as `loop_piece_unchecked` computes it. -/
noncomputable def pieceDur (rnd : ℝ → ℝ) (pace p q : ℝ) : ℝ := rnd (|rnd (q - p)| * pace)

/-- The pieces of a loop leg through the breakpoints `p, rest`, one after another. -/
noncomputable def fpLoopChain (rnd exp2c : ℝ → ℝ) (vapour h : ℝ) (helium : Bool)
    (sp o2 he pace : ℝ) : ℝ → List ℝ → ℝ → ℝ
  | _, [], C => C
  | p, q :: rest, C =>
    fpLoopChain rnd exp2c vapour h helium sp o2 he pace q rest
      (fpLoopPiece rnd exp2c vapour h helium sp o2 he pace p q C)

/-- The total duration of those pieces. -/
noncomputable def chainDur (rnd : ℝ → ℝ) (pace : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | p, q :: rest => pieceDur rnd pace p q + chainDur rnd pace q rest

/-- A piece's computed duration is within `2^-50` of its length times the pace. -/
theorem pieceDur_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (pace p q : ℝ)
    (hpace : 1 / 2 ^ 8 ≤ pace) (hpace1 : pace ≤ 2 ^ 55) (hL0 : 1 / 2 ^ 31 ≤ |q - p|)
    (hL1 : |q - p| ≤ 16) :
    |pieceDur rnd pace p q - |q - p| * pace| ≤ |q - p| * pace / 2 ^ 50 := by
  have hpp : 0 < pace := lt_of_lt_of_le (by positivity) hpace
  have e1 := rnd_rel_error_normal rnd hr (q - p) (by linarith)
    (by linarith [show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 31 by norm_num])
  set L := |q - p|
  have hL : |rnd (q - p)| ≤ L + L / 2 ^ 52 ∧ L - L / 2 ^ 52 ≤ |rnd (q - p)| := by
    have := abs_sub_abs_le_abs_sub (rnd (q - p)) (q - p)
    have := abs_sub_abs_le_abs_sub (q - p) (rnd (q - p))
    have : |q - p - rnd (q - p)| = |rnd (q - p) - (q - p)| := abs_sub_comm _ _
    constructor <;> linarith
  set y := |rnd (q - p)| * pace
  have hy0 : 0 < y := by
    have : 0 < |rnd (q - p)| := by
      have : (0 : ℝ) < L - L / 2 ^ 52 := by
        have : L / 2 ^ 52 < L := div_lt_self (lt_of_lt_of_le (by positivity) hL0) (by norm_num)
        linarith
      linarith [hL.2]
    exact mul_pos this hpp
  have hy : |y - L * pace| ≤ L * pace / 2 ^ 52 := by
    simp only [y]
    rw [← sub_mul, abs_mul, abs_of_pos hpp]
    have : |(|rnd (q - p)| - L)| ≤ L / 2 ^ 52 := by
      rw [abs_le]; constructor <;> linarith [hL.1, hL.2]
    calc |(|rnd (q - p)| - L)| * pace ≤ L / 2 ^ 52 * pace := mul_le_mul_of_nonneg_right this hpp.le
      _ = L * pace / 2 ^ 52 := by ring
  have hyb : y ≤ 2 * (L * pace) := by
    have := (abs_le.mp hy).2
    have : L * pace / 2 ^ 52 ≤ L * pace := div_le_self (by positivity) (by norm_num)
    linarith
  have hyl : 1 / 2 ^ 100 ≤ y := by
    have := (abs_le.mp hy).1
    have : L * pace / 2 ^ 52 ≤ L * pace / 2 := div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by norm_num)
    have : 1 / 2 ^ 39 ≤ L * pace := by
      calc (1 : ℝ) / 2 ^ 39 = 1 / 2 ^ 31 * (1 / 2 ^ 8) := by norm_num
        _ ≤ L * pace := mul_le_mul hL0 hpace (by positivity) (by positivity)
    have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 39 / 2 := by norm_num
    linarith
  have e2 := rnd_rel_error_normal rnd hr y (by
      rw [abs_of_pos hy0]
      have : L * pace ≤ 16 * 2 ^ 55 := mul_le_mul hL1 hpace1 hpp.le (by norm_num)
      have : (2 : ℝ) * (16 * 2 ^ 55) ≤ 2 ^ 60 := by norm_num
      linarith)
    (by rw [abs_of_pos hy0]; exact hyl)
  rw [abs_of_pos hy0] at e2
  unfold pieceDur
  have := abs_sub_le (rnd y) y (L * pace)
  have : y / 2 ^ 52 ≤ 2 * (L * pace) / 2 ^ 52 := div_le_div_of_nonneg_right hyb (by norm_num)
  have : 2 * (L * pace) / 2 ^ 52 + L * pace / 2 ^ 52 ≤ L * pace / 2 ^ 50 := by
    have : 2 * (L * pace) / 2 ^ 52 + L * pace / 2 ^ 52 = (3 / 4) * (L * pace / 2 ^ 50) := by ring
    rw [this]; have : 0 ≤ L * pace / 2 ^ 50 := by positivity
    linarith
  linarith


/-- A computed point whose progress along the leg matches the time on the pace's
clock, against the real leg at that time. -/
theorem leg_position (σ a₁ A₁ A₂ tt pace y τ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hdir : σ * (A₂ - A₁) = |A₂ - A₁|) (hS : abs (tt / pace - |A₂ - A₁|) ≤ 8 / 2 ^ 47)
    (hS17 : tt / pace ≤ 17) (ha₁ : |a₁ - A₁| ≤ 2 / 2 ^ 47) (htt0 : 0 < tt) (hpp : 0 < pace)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tt) (hy : |σ * (y - a₁) - τ / pace| ≤ τ / (pace * 2 ^ 49)) :
    |y - (A₁ + (A₂ - A₁) * τ / tt)| ≤ 16 / 2 ^ 47 := by
  have hσa : ∀ z : ℝ, |σ * z| = |z| := by
    intro z; rcases hσ with rfl | rfl <;> simp
  rw [← hσa]
  have hid : σ * (y - (A₁ + (A₂ - A₁) * τ / tt)) = (σ * (y - a₁) - τ / pace) + σ * (a₁ - A₁) +
      τ / tt * (tt / pace - σ * (A₂ - A₁)) := by
    field_simp; ring
  rw [hid, hdir]
  have h1 : |τ / tt * (tt / pace - |A₂ - A₁|)| ≤ 8 / 2 ^ 47 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hτ0 htt0.le)]
    have : τ / tt ≤ 1 := (div_le_one htt0).mpr hτ1
    calc τ / tt * abs (tt / pace - |A₂ - A₁|) ≤ 1 * (8 / 2 ^ 47) :=
          mul_le_mul this hS (abs_nonneg _) (by norm_num)
      _ = 8 / 2 ^ 47 := by ring
  have h2 : τ / (pace * 2 ^ 49) ≤ 17 / 2 ^ 49 := by
    have : τ / pace ≤ 17 := le_trans (div_le_div_of_nonneg_right hτ1 hpp.le) hS17
    rw [← div_div]; exact div_le_div_of_nonneg_right this (by norm_num)
  have h3 := hσa (a₁ - A₁)
  have := abs_add_le (σ * (y - a₁) - τ / pace + σ * (a₁ - A₁)) (τ / tt * (tt / pace - |A₂ - A₁|))
  have := abs_add_le (σ * (y - a₁) - τ / pace) (σ * (a₁ - A₁))
  have : (17 : ℝ) / 2 ^ 49 + 2 / 2 ^ 47 + 8 / 2 ^ 47 ≤ 16 / 2 ^ 47 := by norm_num
  linarith

/-- Along a computed piece, the line of the regime taken at its midpoint is within
`9·2^-47` of the real inspired pressure, and its driving pressure is in range. -/
theorem piece_form (sp o2 he p q m k₁ k₂ fr s : ℝ) (helium : Bool)
    (hsp0 : 1 / 10 ≤ sp) (hhe : 0 ≤ he) (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2)
    (ho1 : o2 ≤ 1 / 2) (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 16) (hq0 : 1 / 2 ≤ q) (hq1 : q ≤ 16)
    (hm : |m - (p + q) / 2| ≤ 3 / 2 ^ 47)
    (hk1 : |k₁ - (sp + 627 / 10000)| ≤ 3 / 2 ^ 47)
    (hk2 : 0 < o2 → |k₂ - (sp / o2 + 627 / 10000)| ≤ 3 / 2 ^ 47)
    (hc1 : k₁ ≤ min p q ∨ max p q ≤ k₁) (hc2 : 0 < o2 → (k₂ ≤ min p q ∨ max p q ≤ k₂))
    (hcase : (m ≤ k₁ ∧ s = 0 ∧ fr = 0) ∨
      (¬ m ≤ k₁ ∧ 0 < o2 ∧ k₂ ≤ m ∧ s = 0 ∧ fr = realFraction helium o2 he) ∨
      (¬ m ≤ k₁ ∧ ¬ (0 < o2 ∧ k₂ ≤ m) ∧ s = sp ∧
        fr = if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)))
    (y : ℝ) (hy0 : min p q ≤ y) (hy1 : y ≤ max p q) :
    |fr * (y - s - 627 / 10000) - realLoopAt sp o2 he helium y| ≤ 9 / 2 ^ 47 ∧
      1 / 20 ≤ y - s ∧ y - s ≤ 16 := by
  have hy05 : 1 / 2 ≤ y := le_trans (le_min hp0 hq0) hy0
  have hy16 : y ≤ 16 := le_trans hy1 (max_le hp1 hq1)
  obtain ⟨-, hgox, hgeq, hgdil⟩ := loop_regime_gap sp o2 he y (9 / 2 ^ 47) helium hsp0 hhe hsum
    ho0 ho1 (by positivity) (by norm_num) hy05
  have s1 := piece_regime_slack p q m y k₁ (sp + 627 / 10000) hm hk1 hc1 ⟨hy0, hy1⟩
  rcases hcase with ⟨hmk, hs, hfr⟩ | ⟨hmk, hop, hk2m, hs, hfr⟩ | ⟨hmk, hnd, hs, hfr⟩
  · rw [hs, hfr]
    refine ⟨?_, by linarith, by linarith⟩
    rw [zero_mul, zero_sub, abs_neg]
    exact hgox (s1.1 hmk)
  · rw [hs, hfr]
    have s2 := piece_regime_slack p q m y k₂ (sp / o2 + 627 / 10000) hm (hk2 hop) (hc2 hop)
      ⟨hy0, hy1⟩
    refine ⟨?_, by linarith, by linarith⟩
    rw [sub_zero, abs_sub_comm]
    exact hgdil hop (s2.2 hk2m)
  · rw [hs, hfr]
    have hlo := s1.2 (le_of_lt (not_le.mp hmk))
    refine ⟨?_, by linarith, by linarith⟩
    rw [abs_sub_comm]
    refine hgeq hlo (fun hop => ?_)
    have s2 := piece_regime_slack p q m y k₂ (sp / o2 + 627 / 10000) hm (hk2 hop) (hc2 hop)
      ⟨hy0, hy1⟩
    exact s2.1 (le_of_lt (not_le.mp (fun h => hnd ⟨hop, h⟩)))

/-- A consecutive pair of breakpoints of a computed loop leg: on the ambient
range, at least `2^-31` bar apart in the direction `σ` of travel, with no
computed boundary strictly between them. -/
def LegPair (σ k₁ k₂ o2 p q : ℝ) : Prop :=
  1 / 2 ≤ p ∧ p ≤ 16 ∧ 1 / 2 ≤ q ∧ q ≤ 16 ∧ 1 / 2 ^ 31 ≤ σ * (q - p) ∧
    (k₁ ≤ min p q ∨ max p q ≤ k₁) ∧ (0 < o2 → (k₂ ≤ min p q ∨ max p q ≤ k₂))

theorem legPair_len (σ k₁ k₂ o2 p q : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (h : LegPair σ k₁ k₂ o2 p q) : σ * (q - p) = |q - p| ∧ 1 / 2 ^ 31 ≤ |q - p| ∧ |q - p| ≤ 16 := by
  obtain ⟨hp0, hp1, hq0, hq1, hL, -, -⟩ := h
  have hpos : 0 ≤ σ * (q - p) := le_trans (by positivity) hL
  have heq : σ * (q - p) = |q - p| := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact (abs_of_nonneg hpos).symm
    · rw [neg_one_mul] at hpos ⊢; rw [abs_of_nonpos (by linarith)]
  refine ⟨heq, heq ▸ hL, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem chainDur_nonneg (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (pace σ k₁ k₂ o2 : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hpace : 1 / 2 ^ 8 ≤ pace) (hpace1 : pace ≤ 2 ^ 55) :
    ∀ (rest : List ℝ) (p : ℝ), ChainOK (LegPair σ k₁ k₂ o2) p rest →
      0 ≤ chainDur rnd pace p rest := by
  intro rest
  induction rest with
  | nil => intro p _; simp [chainDur]
  | cons q rest ih =>
    intro p hch
    obtain ⟨hpq, hch'⟩ := hch
    obtain ⟨-, hL0, hL1⟩ := legPair_len σ k₁ k₂ o2 p q hσ hpq
    have hd := abs_le.mp (pieceDur_close rnd hr pace p q hpace hpace1 hL0 hL1)
    have : |q - p| * pace / 2 ^ 50 ≤ |q - p| * pace := div_le_self (by positivity) (by norm_num)
    simp only [chainDur]
    linarith [ih q hch']

/-- The real leg's inspired pressure, at time `s` of a run lasting `tt`. -/
noncomputable def legInput (sp o2 he : ℝ) (helium : Bool) (A₁ A₂ tt : ℝ) : ℝ → ℝ :=
  fun s => realLoopAt sp o2 he helium (A₁ + (A₂ - A₁) * s / tt)

-- 2^-1074 and binary64Max are past Lean's default limits on literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- One computed piece of a loop leg against the real leg over the piece's time:
it adds at most `(W0 + 5137)/2^44 + 2^-37 + 25·2^-47` to the larger of the
incoming difference and `2^-37`, and the next breakpoint keeps pace. -/
theorem loopChain_step (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour h W0 : ℝ) (helium : Bool)
    (sp o2 he pace a₁ A₁ A₂ tt x σ p q C T0 : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192)
    (hsp0 : 1 / 10 ≤ sp) (hsp1 : sp ≤ 3) (hhe : 0 ≤ he) (hhev : Binary64Value he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2)
    (hk1 : |rnd (sp + vapour) - (sp + 627 / 10000)| ≤ 3 / 2 ^ 47)
    (hk2 : 0 < o2 → |rnd (rnd (sp / o2) + vapour) - (sp / o2 + 627 / 10000)| ≤ 3 / 2 ^ 47)
    (hpace : 1 / 2 ^ 8 ≤ pace) (hpace1 : pace ≤ 2 ^ 55) (hsteepP : 640 ≤ (W0 + 1 / 2) * pace)
    (htt0 : 0 < tt) (htt1 : tt ≤ 2 ^ 40) (hS : abs (tt / pace - |A₂ - A₁|) ≤ 8 / 2 ^ 47)
    (hS17 : tt / pace ≤ 17) (ha₁ : |a₁ - A₁| ≤ 2 / 2 ^ 47) (hσ : σ = 1 ∨ σ = -1)
    (hdir : σ * (A₂ - A₁) = |A₂ - A₁|) (hx : 0 ≤ x ∧ x ≤ 37 / 5)
    (hJ : ∀ s ∈ Set.Icc 0 tt, 0 ≤ legInput sp o2 he helium A₁ A₂ tt s ∧
      legInput sp o2 he helium A₁ A₂ tt s ≤ 37 / 5)
    (hpq : LegPair σ (rnd (sp + vapour)) (rnd (rnd (sp / o2) + vapour)) o2 p q)
    (hT0 : 0 ≤ T0) (hT1 : T0 + pieceDur rnd pace p q ≤ tt)
    (hpos : |σ * (p - a₁) - T0 / pace| ≤ T0 / (pace * 2 ^ 49))
    (hCΨ : |C - tensionRun x (legInput sp o2 he helium A₁ A₂ tt) (decayRate h) T0| ≤ 1 / 20) :
    Binary64Value (fpLoopPiece rnd exp2c vapour h helium sp o2 he pace p q C) ∧
      |fpLoopPiece rnd exp2c vapour h helium sp o2 he pace p q C -
        tensionRun x (legInput sp o2 he helium A₁ A₂ tt) (decayRate h) (T0 + pieceDur rnd pace p q)| ≤
        max |C - tensionRun x (legInput sp o2 he helium A₁ A₂ tt) (decayRate h) T0| (1 / 2 ^ 37) +
          ((W0 + 5137) / 2 ^ 44 + 1 / 2 ^ 37 + 25 / 2 ^ 47) ∧
      |σ * (q - a₁) - (T0 + pieceDur rnd pace p q) / pace| ≤
        (T0 + pieceDur rnd pace p q) / (pace * 2 ^ 49) ∧
      0 ≤ pieceDur rnd pace p q := by
  set k := decayRate h
  have hk : 0 < k := decayRate_positive h (by linarith)
  set J := legInput sp o2 he helium A₁ A₂ tt with hJdef
  have hpp : 0 < pace := lt_of_lt_of_le (by positivity) hpace
  have hJc : Continuous J := by
    have := realLoopAt_continuous sp o2 he helium (by linarith) hhe hsum ho0 ho1
    exact this.comp (by fun_prop)
  set k₁ := rnd (sp + vapour)
  set k₂ := rnd (rnd (sp / o2) + vapour)
  have e := fun y hy => rnd_error_64 rnd (2 ^ 60) y hr (by norm_num) hy
  have hlip := realLoopAt_lip sp o2 he helium (by linarith) hhe hsum ho0 ho1
  have hpq' := hpq
  obtain ⟨hp0, hp1, hq0, hq1, -, hc1, hc2⟩ := hpq'
  obtain ⟨hLeq, hL0, hL1⟩ := legPair_len σ k₁ k₂ o2 p q hσ hpq
  set L := |q - p|
  set tj := pieceDur rnd pace p q
  have hd := abs_le.mp (pieceDur_close rnd hr pace p q hpace hpace1 hL0 hL1)
  have hLp0 : 1 / 2 ^ 39 ≤ L * pace := by
    calc (1 : ℝ) / 2 ^ 39 = 1 / 2 ^ 31 * (1 / 2 ^ 8) := by norm_num
      _ ≤ L * pace := mul_le_mul hL0 hpace (by positivity) (by positivity)
  have hLp50 : L * pace / 2 ^ 50 ≤ L * pace / 2 := div_le_div_of_nonneg_left (by positivity)
    (by norm_num) (by norm_num)
  have htj0 : 1 / 2 ^ 40 ≤ tj := by
    have : L * pace / 2 ^ 50 ≤ L * pace / 2 ^ 40 := div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by norm_num)
    have : (1 : ℝ) / 2 ^ 40 ≤ L * pace - L * pace / 2 ^ 40 := by
      have : L * pace - L * pace / 2 ^ 40 = L * pace * (1 - 1 / 2 ^ 40) := by ring
      rw [this]
      calc (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ 39 * (1 - 1 / 2 ^ 40) := by norm_num
        _ ≤ L * pace * (1 - 1 / 2 ^ 40) := mul_le_mul_of_nonneg_right hLp0 (by norm_num)
    linarith
  have htp : 0 < tj := lt_of_lt_of_le (by positivity) htj0
  have htj1 : tj ≤ 2 ^ 40 := by linarith
  have htjL : L * pace / 2 ≤ tj := by linarith
  -- The real leg's tension at the piece's start.
  set Ψ := tensionRun x J k T0
  have hΨ := tensionRun_bounds x J k T0 0 (37 / 5) hk hT0 hJc hx
    (fun s hs => hJ s ⟨hs.1, hs.2.trans (by linarith)⟩)
  have hCa := abs_le.mp hCΨ
  -- The midpoint and the regime there.
  have r1 := abs_le.mp (e (p / 2) (by rw [abs_le]; constructor <;> linarith))
  have r2 := abs_le.mp (e (q / 2) (by rw [abs_le]; constructor <;> linarith))
  have r3 := abs_le.mp (e (rnd (p / 2) + rnd (q / 2)) (by rw [abs_le]; constructor <;> linarith))
  set m := rnd (rnd (p / 2) + rnd (q / 2))
  have hm : |m - (p + q) / 2| ≤ 3 / 2 ^ 47 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨fr, hfr0, hfr1, hfc0, hfc, hcase⟩ :=
    loop_drive_any rnd hr vapour helium sp o2 he m hhe hhev hsum ho0 ho1
  set g := fpLoopDrive rnd vapour sp o2 he m
  have hform := piece_form sp o2 he p q m k₁ k₂ fr g.1 helium hsp0 hhe hsum ho0 ho1
    hp0 hp1 hq0 hq1 hm hk1 hk2 hc1 hc2 hcase
  obtain ⟨hfp, hP1lo, hP1hi⟩ := hform p (min_le_left _ _) (le_max_left _ _)
  obtain ⟨-, hP2lo, hP2hi⟩ := hform q (min_le_right _ _) (le_max_right _ _)
  -- The regime's line at the piece's start is at most `15/2`.
  have hin : fr * (p - g.1 - 627 / 10000) ≤ 15 / 2 := by
    have hX := leg_position σ a₁ A₁ A₂ tt pace p T0 hσ hdir hS hS17 ha₁ htt0 hpp hT0 (by linarith)
      hpos
    have hJ0 := (hJ T0 ⟨hT0, by linarith⟩).2
    have := (abs_le.mp hfp).2
    have := (abs_le.mp (hlip p (A₁ + (A₂ - A₁) * T0 / tt))).2
    have : legInput sp o2 he helium A₁ A₂ tt T0 =
        realLoopAt sp o2 he helium (A₁ + (A₂ - A₁) * T0 / tt) := rfl
    have : (37 : ℝ) / 5 + 16 / 2 ^ 47 + 9 / 2 ^ 47 ≤ 15 / 2 := by norm_num
    linarith
  -- The shifted ends, computed.
  have hs03 : 0 ≤ g.1 ∧ g.1 ≤ 3 := by
    simp only [g, fpLoopDrive]
    split_ifs <;> constructor <;> linarith
  have hb1 : |rnd (p - g.1) - (p - g.1)| ≤ 4 / 2 ^ 47 :=
    (e (p - g.1) (by rw [abs_le]; constructor <;> linarith)).trans (by norm_num)
  have hb2 : |rnd (q - g.1) - (q - g.1)| ≤ 4 / 2 ^ 47 :=
    (e (q - g.1) (by rw [abs_le]; constructor <;> linarith)).trans (by norm_num)
  have hsep : 1 / 2 ^ 31 ≤ |q - g.1 - (p - g.1)| := by
    rw [show q - g.1 - (p - g.1) = q - p by ring]; exact hL0
  have hsteep : |q - g.1 - (p - g.1)| * 640 ≤ (W0 + 1) * tj := by
    rw [show q - g.1 - (p - g.1) = q - p by ring]
    have h1 : L * 640 ≤ L * ((W0 + 1 / 2) * pace) := mul_le_mul_of_nonneg_left hsteepP (abs_nonneg _)
    have h2 : L * pace - L * pace / 2 ^ 50 ≤ tj := by linarith
    have h3 : (W0 + 1 / 2) * (L * pace) ≤ (W0 + 1) * (L * pace - L * pace / 2 ^ 50) := by
      have : (W0 + 1) * (L * pace / 2 ^ 50) ≤ 1 / 2 * (L * pace) := by
        rw [show (W0 + 1) * (L * pace / 2 ^ 50) = (W0 + 1) / 2 ^ 50 * (L * pace) by ring]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_iff₀ (by norm_num)]; linarith
      nlinarith
    nlinarith
  obtain ⟨hv, hb⟩ := loopPiece_close rnd exp2c hr hexp2 vapour h (W0 + 1) helium g.2.1 g.2.2
    (rnd (p - g.1)) (rnd (q - g.1)) (p - g.1) (q - g.1) fr tj C Ψ hvap hvap' hh0 hh1
    (by linarith) htj0 htj1 hfc0 hfc hfr0 hfr1 hb1 hb2 ⟨hP1lo, hP1hi⟩ ⟨hP2lo, hP2hi⟩ hsep hsteep
    hin (by linarith) (by linarith)
  have hpiece : fpLoopPiece rnd exp2c vapour h helium sp o2 he pace p q C =
      fpTransitAt rnd exp2c vapour h helium g.2.1 g.2.2 (rnd (p - g.1)) (rnd (q - g.1)) tj C := rfl
  -- Where `q` is.
  have hq : |L - tj / pace| ≤ tj / (pace * 2 ^ 49) := by
    rw [show L - tj / pace = (L * pace - tj) / pace by field_simp, abs_div, abs_of_pos hpp,
      div_le_div_iff₀ hpp (by positivity)]
    have : |L * pace - tj| ≤ L * pace / 2 ^ 50 := by rw [abs_le]; constructor <;> linarith
    calc |L * pace - tj| * (pace * 2 ^ 49) ≤ L * pace / 2 ^ 50 * (pace * 2 ^ 49) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = L * pace / 2 * pace := by ring
      _ ≤ tj * pace := mul_le_mul_of_nonneg_right htjL hpp.le
  have hposq : |σ * (q - a₁) - (T0 + tj) / pace| ≤ (T0 + tj) / (pace * 2 ^ 49) := by
    have hid : σ * (q - a₁) - (T0 + tj) / pace = (σ * (p - a₁) - T0 / pace) + (L - tj / pace) := by
      rw [← hLeq]; field_simp; ring
    rw [hid]
    have := abs_add_le (σ * (p - a₁) - T0 / pace) (L - tj / pace)
    have : (T0 + tj) / (pace * 2 ^ 49) = T0 / (pace * 2 ^ 49) + tj / (pace * 2 ^ 49) := by ring
    linarith
  -- The real leg over the piece's time, against the regime's line.
  have hline : ∀ u ∈ Set.Icc 0 tj,
      |(fr * (p - g.1 - 627 / 10000) + fr * (q - g.1 - (p - g.1)) / tj * u) - J (T0 + u)| ≤
        25 / 2 ^ 47 := by
    intro u hu
    have hut0 : 0 ≤ u / tj := div_nonneg hu.1 htp.le
    have hut1 : u / tj ≤ 1 := (div_le_one htp).mpr hu.2
    set y := p + (q - p) * (u / tj) with hydef
    have hy : min p q ≤ y ∧ y ≤ max p q := by
      have h1 := min_le_left p q
      have h2 := min_le_right p q
      have h3 := le_max_left p q
      have h4 := le_max_right p q
      rcases le_total p q with h | h
      · rw [min_eq_left h, max_eq_right h]
        constructor <;> nlinarith
      · rw [min_eq_right h, max_eq_left h]
        constructor <;> nlinarith
    have hexpr : fr * (p - g.1 - 627 / 10000) + fr * (q - g.1 - (p - g.1)) / tj * u =
        fr * (y - g.1 - 627 / 10000) := by
      rw [hydef]; field_simp; ring
    rw [hexpr]
    have h1 := (hform y hy.1 hy.2).1
    have hqq : |L / tj - 1 / pace| ≤ 1 / (pace * 2 ^ 49) := by
      have : L / tj - 1 / pace = (L - tj / pace) / tj := by field_simp
      rw [this, abs_div, abs_of_pos htp, div_le_iff₀ htp]
      calc |L - tj / pace| ≤ tj / (pace * 2 ^ 49) := hq
        _ = 1 / (pace * 2 ^ 49) * tj := by ring
    have hposy : |σ * (y - a₁) - (T0 + u) / pace| ≤ (T0 + u) / (pace * 2 ^ 49) := by
      have hid : σ * (y - a₁) - (T0 + u) / pace =
          (σ * (p - a₁) - T0 / pace) + u * (L / tj - 1 / pace) := by
        rw [hydef, ← hLeq]; field_simp; ring
      rw [hid]
      have := abs_add_le (σ * (p - a₁) - T0 / pace) (u * (L / tj - 1 / pace))
      have : |u * (L / tj - 1 / pace)| ≤ u * (1 / (pace * 2 ^ 49)) := by
        rw [abs_mul, abs_of_nonneg hu.1]; exact mul_le_mul_of_nonneg_left hqq hu.1
      have : (T0 + u) / (pace * 2 ^ 49) = T0 / (pace * 2 ^ 49) + u * (1 / (pace * 2 ^ 49)) := by
        ring
      linarith
    have hX := leg_position σ a₁ A₁ A₂ tt pace y (T0 + u) hσ hdir hS hS17 ha₁ htt0 hpp
      (by linarith [hu.1]) (by linarith [hu.2]) hposy
    have h2 := hlip y (A₁ + (A₂ - A₁) * (T0 + u) / tt)
    have hJu : J (T0 + u) = realLoopAt sp o2 he helium (A₁ + (A₂ - A₁) * (T0 + u) / tt) := rfl
    rw [hJu]
    have := abs_sub_le (fr * (y - g.1 - 627 / 10000)) (realLoopAt sp o2 he helium y)
      (realLoopAt sp o2 he helium (A₁ + (A₂ - A₁) * (T0 + u) / tt))
    linarith
  have hclose := tensionRun_close Ψ Ψ (fun u => fr * (p - g.1 - 627 / 10000) +
      fr * (q - g.1 - (p - g.1)) / tj * u) (fun u => J (T0 + u)) k tj (25 / 2 ^ 47) hk htp.le
    (by fun_prop) (hJc.comp (by fun_prop)) hline
  rw [tensionRun_linear _ _ _ _ _ hk, sub_self, abs_zero,
    max_eq_right (by positivity), ← tensionRun_split x J k T0 tj hJc] at hclose
  refine ⟨hv, ?_, hposq, htp.le⟩
  rw [hpiece]
  have := abs_sub_le (fpTransitAt rnd exp2c vapour h helium g.2.1 g.2.2 (rnd (p - g.1))
    (rnd (q - g.1)) tj C)
    (schreiner Ψ (fr * (p - g.1 - 627 / 10000)) (fr * (q - g.1 - (p - g.1)) / tj) k tj)
    (tensionRun x J k (T0 + tj))
  have : (W0 + 1 + 5136) / 2 ^ 44 = (W0 + 5137) / 2 ^ 44 := by ring
  linarith

/-- The computed pieces of a loop leg, one after another, against the real leg
run on the time the computed pieces take: each piece adds at most
`β = (W0 + 5137)/2^44 + 2^-37 + 25·2^-47` to the larger of the incoming
difference and `2^-37`. -/
theorem loopChain_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour h W0 : ℝ) (helium : Bool)
    (sp o2 he pace a₁ A₁ A₂ tt x σ : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192)
    (hsp0 : 1 / 10 ≤ sp) (hsp1 : sp ≤ 3) (hhe : 0 ≤ he) (hhev : Binary64Value he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2)
    (hk1 : |rnd (sp + vapour) - (sp + 627 / 10000)| ≤ 3 / 2 ^ 47)
    (hk2 : 0 < o2 → |rnd (rnd (sp / o2) + vapour) - (sp / o2 + 627 / 10000)| ≤ 3 / 2 ^ 47)
    (hpace : 1 / 2 ^ 8 ≤ pace) (hpace1 : pace ≤ 2 ^ 55) (hsteepP : 640 ≤ (W0 + 1 / 2) * pace)
    (htt0 : 0 < tt) (htt1 : tt ≤ 2 ^ 40) (hS : abs (tt / pace - |A₂ - A₁|) ≤ 8 / 2 ^ 47)
    (hS17 : tt / pace ≤ 17) (ha₁ : |a₁ - A₁| ≤ 2 / 2 ^ 47) (hσ : σ = 1 ∨ σ = -1)
    (hdir : σ * (A₂ - A₁) = |A₂ - A₁|) (hx : 0 ≤ x ∧ x ≤ 37 / 5)
    (hJ : ∀ s ∈ Set.Icc 0 tt, 0 ≤ legInput sp o2 he helium A₁ A₂ tt s ∧
      legInput sp o2 he helium A₁ A₂ tt s ≤ 37 / 5) :
    ∀ (rest : List ℝ) (p C T0 : ℝ),
      ChainOK (LegPair σ (rnd (sp + vapour)) (rnd (rnd (sp / o2) + vapour)) o2) p rest →
      0 ≤ T0 → T0 + chainDur rnd pace p rest = tt →
      |σ * (p - a₁) - T0 / pace| ≤ T0 / (pace * 2 ^ 49) →
      max |C - tensionRun x (legInput sp o2 he helium A₁ A₂ tt) (decayRate h) T0| (1 / 2 ^ 37) +
        rest.length * ((W0 + 5137) / 2 ^ 44 + 1 / 2 ^ 37 + 25 / 2 ^ 47) ≤ 1 / 20 →
      (rest ≠ [] → Binary64Value (fpLoopChain rnd exp2c vapour h helium sp o2 he pace p rest C)) ∧
      |fpLoopChain rnd exp2c vapour h helium sp o2 he pace p rest C -
        tensionRun x (legInput sp o2 he helium A₁ A₂ tt) (decayRate h) tt| ≤
        max |C - tensionRun x (legInput sp o2 he helium A₁ A₂ tt) (decayRate h) T0| (1 / 2 ^ 37) +
          rest.length * ((W0 + 5137) / 2 ^ 44 + 1 / 2 ^ 37 + 25 / 2 ^ 47) := by
  set β := (W0 + 5137) / 2 ^ 44 + 1 / 2 ^ 37 + 25 / 2 ^ 47
  have hβ : 0 ≤ β := by positivity
  set Ψ := fun T => tensionRun x (legInput sp o2 he helium A₁ A₂ tt) (decayRate h) T
  intro rest
  induction rest with
  | nil =>
    intro p C T0 _ _ hsumT _ _
    simp only [chainDur, add_zero] at hsumT
    subst hsumT
    simp only [fpLoopChain, List.length_nil, CharP.cast_eq_zero, zero_mul, add_zero]
    exact ⟨fun h => absurd rfl h, le_max_left _ _⟩
  | cons q rest ih =>
    intro p C T0 hch hT0 hsumT hpos hpre
    obtain ⟨hpq, hch'⟩ := hch
    have hrest0 := chainDur_nonneg rnd hr pace σ _ _ o2 hσ hpace hpace1 rest q hch'
    have hsumT' : (T0 + pieceDur rnd pace p q) + chainDur rnd pace q rest = tt := by
      simp only [chainDur] at hsumT; linarith
    have hlen : ((q :: rest).length : ℝ) = rest.length + 1 := by simp
    rw [hlen] at hpre
    have hlenβ : (0 : ℝ) ≤ rest.length * β := by positivity
    have hCΨ : |C - Ψ T0| ≤ 1 / 20 := by
      have := le_max_left |C - Ψ T0| (1 / 2 ^ 37)
      nlinarith
    obtain ⟨hv, hb, hposq, htj0⟩ := loopChain_step rnd exp2c hr hexp2 vapour h W0 helium sp o2 he
      pace a₁ A₁ A₂ tt x σ p q C T0 hvap hvap' hh0 hh1 hW0 hW1 hsp0 hsp1 hhe hhev hsum ho0 ho1 hk1 hk2
      hpace hpace1 hsteepP htt0 htt1 hS hS17 ha₁ hσ hdir hx hJ hpq hT0 (by linarith) hpos hCΨ
    set C' := fpLoopPiece rnd exp2c vapour h helium sp o2 he pace p q C
    have hmax : max |C' - Ψ (T0 + pieceDur rnd pace p q)| (1 / 2 ^ 37) ≤
        max |C - Ψ T0| (1 / 2 ^ 37) + β := by
      apply max_le hb
      have := le_max_right |C - Ψ T0| (1 / 2 ^ 37)
      linarith
    obtain ⟨ihv, ihb⟩ := ih q C' (T0 + pieceDur rnd pace p q) hch' (by linarith) hsumT' hposq
      (by nlinarith)
    have hchain : fpLoopChain rnd exp2c vapour h helium sp o2 he pace p (q :: rest) C =
        fpLoopChain rnd exp2c vapour h helium sp o2 he pace q rest C' := rfl
    rw [hchain, hlen]
    refine ⟨fun _ => ?_, by nlinarith⟩
    rcases rest with _ | ⟨r, rest'⟩
    · exact hv
    · exact ihv (List.cons_ne_nil _ _)

/-- Travelling in direction `σ` from `p` to `a₂`, a boundary is ahead exactly
when it lies strictly between them along the way. -/
theorem cutAhead_iff (σ c p a₂ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hdir : σ * p < σ * a₂) :
    CutAhead c p a₂ ↔ σ * p < σ * c ∧ σ * c < σ * a₂ := by
  unfold CutAhead
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hdir ⊢
    constructor
    · rintro (h | h)
      · exact h
      · exact absurd (h.1.trans (hdir.trans h.2)) (lt_irrefl _)
    · intro h; exact Or.inl h
  · simp only [neg_one_mul, neg_lt_neg_iff] at hdir ⊢
    constructor
    · rintro (h | h)
      · exact absurd (h.1.trans (h.2.trans hdir)) (lt_irrefl _)
      · exact ⟨h.1, h.2⟩
    · intro h; exact Or.inr ⟨h.1, h.2⟩

/-- `ramp_loop_unchecked`'s walk over the boundaries, in the order the diver
meets them, is the chain of pieces through the boundaries ahead. -/
theorem loopRamp_fold (rnd exp2c : ℝ → ℝ) (vapour h : ℝ) (helium : Bool) (sp o2 he pace a₂ σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    ∀ (cs : List ℝ) (p C : ℝ), cs.Pairwise (fun c c' => σ * c < σ * c') → σ * p < σ * a₂ →
      (fun st : ℝ × ℝ => fpLoopPiece rnd exp2c vapour h helium sp o2 he pace st.1 a₂ st.2)
        (cs.foldl (fun (st : ℝ × ℝ) cut => if CutAhead cut st.1 a₂ then
          (cut, fpLoopPiece rnd exp2c vapour h helium sp o2 he pace st.1 cut st.2) else st) (p, C)) =
      fpLoopChain rnd exp2c vapour h helium sp o2 he pace p
        (cs.filter (fun c => decide (CutAhead c p a₂)) ++ [a₂]) C := by
  intro cs
  induction cs with
  | nil => intro p C _ _; rfl
  | cons c cs ih =>
    intro p C hs hdir
    rw [List.pairwise_cons] at hs
    obtain ⟨hc, hs'⟩ := hs
    rw [List.foldl_cons, List.filter_cons]
    by_cases hA : CutAhead c p a₂
    · have hA' := (cutAhead_iff σ c p a₂ hσ hdir).mp hA
      simp only [hA, ↓reduceIte, decide_true, List.cons_append]
      have hih := ih c (fpLoopPiece rnd exp2c vapour h helium sp o2 he pace p c C) hs' hA'.2
      beta_reduce at hih
      rw [hih]
      have hf : cs.filter (fun c' => decide (CutAhead c' c a₂)) =
          cs.filter (fun c' => decide (CutAhead c' p a₂)) := by
        refine List.filter_congr (fun c' hc' => ?_)
        have h1 := hc c' hc'
        rw [decide_eq_decide, cutAhead_iff σ c' c a₂ hσ hA'.2, cutAhead_iff σ c' p a₂ hσ hdir]
        constructor
        · rintro ⟨_, h⟩; exact ⟨hA'.1.trans h1, h⟩
        · rintro ⟨_, h⟩; exact ⟨h1, h⟩
      rw [hf]
      rfl
    · simp only [hA, ↓reduceIte, decide_false]
      have hih := ih p C hs' hdir
      beta_reduce at hih
      exact hih

/-- `σ`-order places a point outside a pair. -/
private theorem side_of_sigma (σ p q k : ℝ) (hσ : σ = 1 ∨ σ = -1) (hpq : σ * p ≤ σ * q)
    (h : σ * k ≤ σ * p ∨ σ * q ≤ σ * k) : k ≤ min p q ∨ max p q ≤ k := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hpq h
    rw [min_eq_left hpq, max_eq_right hpq]; exact h
  · simp only [neg_one_mul, neg_le_neg_iff] at hpq h
    rw [min_eq_right hpq, max_eq_left hpq]
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h

/-- The breakpoints of a computed leg, sorted along the way with gaps of at least
`2^-31` and on the ambient range, form a chain of well-formed pieces when each
boundary lies behind the start, beyond the end, or among the breakpoints. -/
theorem chain_legPair (σ k₁ k₂ o2 a₂ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∀ (F : List ℝ) (p : ℝ), (p :: (F ++ [a₂])).Pairwise (fun c c' => σ * c + 1 / 2 ^ 31 ≤ σ * c') →
      (∀ y ∈ p :: (F ++ [a₂]), 1 / 2 ≤ y ∧ y ≤ 16) →
      (σ * k₁ ≤ σ * p ∨ σ * a₂ ≤ σ * k₁ ∨ k₁ ∈ F) →
      (0 < o2 → σ * k₂ ≤ σ * p ∨ σ * a₂ ≤ σ * k₂ ∨ k₂ ∈ F) →
      ChainOK (LegPair σ k₁ k₂ o2) p (F ++ [a₂]) := by
  have hpair : ∀ p q, σ * p + 1 / 2 ^ 31 ≤ σ * q → (1 / 2 ≤ p ∧ p ≤ 16) → (1 / 2 ≤ q ∧ q ≤ 16) →
      (σ * k₁ ≤ σ * p ∨ σ * q ≤ σ * k₁) → (0 < o2 → σ * k₂ ≤ σ * p ∨ σ * q ≤ σ * k₂) →
      LegPair σ k₁ k₂ o2 p q := by
    intro p q hpq hp hq h1 h2
    refine ⟨hp.1, hp.2, hq.1, hq.2, by linarith, side_of_sigma σ p q k₁ hσ (by linarith) h1,
      fun hop => side_of_sigma σ p q k₂ hσ (by linarith) (h2 hop)⟩
  intro F
  induction F with
  | nil =>
    intro p hs hb h1 h2
    simp only [List.nil_append, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, or_false] at hs h1 h2
    refine ⟨hpair p a₂ hs.1 (hb p List.mem_cons_self) (hb a₂ (by simp)) ?_ ?_, trivial⟩
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    · intro hop
      rcases h2 hop with h | h
      · exact Or.inl h
      · exact Or.inr h
  | cons f F ih =>
    intro p hs hb h1 h2
    have hs' := hs
    rw [List.cons_append, List.pairwise_cons] at hs'
    obtain ⟨hp, hs''⟩ := hs'
    have hpf := hp f List.mem_cons_self
    -- Every later breakpoint is beyond `f`.
    have hlater : ∀ y ∈ F ++ [a₂], σ * f + 1 / 2 ^ 31 ≤ σ * y := by
      rw [List.pairwise_cons] at hs''
      exact hs''.1
    have ha₂ := hlater a₂ (by simp)
    have hside : ∀ k, (σ * k ≤ σ * p ∨ σ * a₂ ≤ σ * k ∨ k ∈ f :: F) →
        (σ * k ≤ σ * p ∨ σ * f ≤ σ * k) ∧ (σ * k ≤ σ * f ∨ σ * a₂ ≤ σ * k ∨ k ∈ F) := by
      intro k hk
      rcases hk with h | h | h
      · exact ⟨Or.inl h, Or.inl (by linarith)⟩
      · exact ⟨Or.inr (by linarith), Or.inr (Or.inl h)⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
        · have := hlater k (List.mem_append_left _ h)
          exact ⟨Or.inr (by linarith), Or.inr (Or.inr h)⟩
    refine ⟨hpair p f hpf (hb p List.mem_cons_self) (hb f (by simp)) (hside k₁ h1).1
      (fun hop => (hside k₂ (h2 hop)).1), ?_⟩
    exact ih f hs'' (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (hside k₁ h1).2
      (fun hop => (hside k₂ (h2 hop)).2)

/-- A function that follows a line on `[a, b]` is affine there. -/
theorem affineOn_of_line (I : ℝ → ℝ) (a b α β : ℝ) (h : ∀ s ∈ Set.Icc a b, I s = α + β * s) :
    AffineOn I a b := by
  intro s hs
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with hab | hab
  · subst hab
    have : s = a := le_antisymm hs.2 hs.1
    subst this; ring
  · rw [h s hs, h a ⟨le_rfl, hab.le⟩, h b ⟨hab.le, le_rfl⟩]
    have : b - a ≠ 0 := by linarith
    field_simp; ring

theorem affineOn_point (I : ℝ → ℝ) (a : ℝ) : AffineOn I a a := by
  intro s hs
  have : s = a := le_antisymm hs.2 hs.1
  subst this; ring

/-- When a linear path from `A₁` to `A₂` over `[0, T]` reaches `c`, clamped to
the run. -/
noncomputable def crossTime (A₁ A₂ T c : ℝ) : ℝ := max 0 (min T (T * (c - A₁) / (A₂ - A₁)))

theorem crossTime_range (A₁ A₂ T c : ℝ) (hT : 0 ≤ T) : 0 ≤ crossTime A₁ A₂ T c ∧ crossTime A₁ A₂ T c ≤ T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

/-- Along the path, before the crossing time the path is on `c`'s near side, and
after it on the far side, in the direction `σ` of travel. -/
theorem crossTime_side (A₁ A₂ T c σ s : ℝ) (hT : 0 < T)
    (hdir : 0 < σ * (A₂ - A₁)) :
    (0 ≤ s → s ≤ crossTime A₁ A₂ T c → 0 < crossTime A₁ A₂ T c →
      σ * (A₁ + (A₂ - A₁) * s / T) ≤ σ * c) ∧
    (crossTime A₁ A₂ T c ≤ s → crossTime A₁ A₂ T c < T →
      σ * c ≤ σ * (A₁ + (A₂ - A₁) * s / T)) := by
  have hne : A₂ - A₁ ≠ 0 := by intro h; rw [h, mul_zero] at hdir; exact lt_irrefl _ hdir
  have hX : σ * (A₁ + (A₂ - A₁) * s / T) - σ * c = σ * (A₂ - A₁) / T * (s - T * (c - A₁) / (A₂ - A₁)) := by
    field_simp; ring
  have hk : 0 < σ * (A₂ - A₁) / T := div_pos hdir hT
  unfold crossTime
  constructor
  · intro _ hs hpos
    have : max 0 (min T (T * (c - A₁) / (A₂ - A₁))) = min T (T * (c - A₁) / (A₂ - A₁)) := by
      rcases le_total 0 (min T (T * (c - A₁) / (A₂ - A₁))) with h | h
      · exact max_eq_right h
      · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl _)
    rw [this] at hs
    have := hs.trans (min_le_right _ _)
    nlinarith
  · intro hs hlt
    have : min T (T * (c - A₁) / (A₂ - A₁)) = T * (c - A₁) / (A₂ - A₁) := by
      rcases le_total T (T * (c - A₁) / (A₂ - A₁)) with h | h
      · rw [min_eq_left h] at hlt
        exact absurd (lt_of_le_of_lt (le_max_right _ _) hlt) (lt_irrefl _)
      · exact min_eq_right h
    rw [this] at hs
    have := (le_max_right _ _).trans hs
    nlinarith

/-- The crossing time moves forward with `c` in the direction of travel. -/
theorem crossTime_mono (A₁ A₂ T c c' σ : ℝ) (hT : 0 < T) (hσ : σ = 1 ∨ σ = -1)
    (hdir : 0 < σ * (A₂ - A₁)) (hcc : σ * c ≤ σ * c') :
    crossTime A₁ A₂ T c ≤ crossTime A₁ A₂ T c' := by
  unfold crossTime
  apply max_le_max le_rfl (min_le_min le_rfl _)
  have hne : A₂ - A₁ ≠ 0 := by intro h; rw [h, mul_zero] at hdir; exact lt_irrefl _ hdir
  have hform : ∀ z, T * (z - A₁) / (A₂ - A₁) = T / (σ * (A₂ - A₁)) * (σ * z - σ * A₁) := by
    intro z
    rcases hσ with rfl | rfl
    · field_simp
    · field_simp; ring
  rw [hform c, hform c']
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hT.le hdir.le)

-- A case analysis over the direction and the diluent; it needs more than the default budget.
set_option maxHeartbeats 4000000 in
/-- The real leg played `c` times as slowly ends within `222 δ` of the real leg,
for `|c - 1| ≤ δ`: its inspired pressure is affine between the times the path
crosses the boundaries. -/
theorem realLeg_rescale (sp o2 he : ℝ) (helium : Bool) (A₁ A₂ T x c δ k : ℝ)
    (hsp0 : 1 / 10 ≤ sp) (hhe : 0 ≤ he) (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2)
    (hk : 0 < k) (hT : 0 < T) (hA₁ : 1 / 2 ≤ A₁) (hA₂ : 1 / 2 ≤ A₂) (hne : A₁ ≠ A₂)
    (hc : 0 < c) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hd : |c - 1| ≤ δ) (hx : |x| ≤ 37 / 5)
    (hI : ∀ s ∈ Set.Icc 0 T, |legInput sp o2 he helium A₁ A₂ T s| ≤ 37 / 5) :
    |tensionRun x (fun s => legInput sp o2 he helium A₁ A₂ T (s / c)) k (c * T) -
      tensionRun x (legInput sp o2 he helium A₁ A₂ T) k T| ≤ 30 * (37 / 5) * δ := by
  set I := legInput sp o2 he helium A₁ A₂ T
  set X := fun s => A₁ + (A₂ - A₁) * s / T
  have hIc : Continuous I := by
    have := realLoopAt_continuous sp o2 he helium (by linarith) hhe hsum ho0 ho1
    exact this.comp (by fun_prop)
  -- The direction of travel.
  set σ : ℝ := if A₁ < A₂ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    simp only [σ]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdir : 0 < σ * (A₂ - A₁) := by
    simp only [σ]; split_ifs with h
    · linarith
    · have : A₂ < A₁ := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      linarith
  have hXr : ∀ s ∈ Set.Icc 0 T, 1 / 2 ≤ X s := by
    intro s hs
    have : 0 ≤ s / T ∧ s / T ≤ 1 := ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
    simp only [X]
    rw [show A₁ + (A₂ - A₁) * s / T = A₁ * (1 - s / T) + A₂ * (s / T) by ring]
    nlinarith
  -- The regimes' lines, exact on their closed ranges.
  set c₁ := sp + 627 / 10000 with hc1d
  set c₂ := sp / o2 + 627 / 10000 with hc2d
  have hreg : ∀ y, 1 / 2 ≤ y →
      (y ≤ c₁ → realLoopAt sp o2 he helium y = 0) ∧
      (c₁ ≤ y → (0 < o2 → y ≤ c₂) → realLoopAt sp o2 he helium y =
        (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) * (y - sp - 627 / 10000)) ∧
      (0 < o2 → c₂ ≤ y → realLoopAt sp o2 he helium y =
        realFraction helium o2 he * (y - 627 / 10000)) := by
    intro y hy
    obtain ⟨-, h1, h2, h3⟩ := loop_regime_gap sp o2 he y 0 helium hsp0 hhe hsum ho0 ho1 le_rfl
      (by norm_num) hy
    refine ⟨fun h => ?_, fun h h' => ?_, fun hop h => ?_⟩
    · have := h1 (by linarith [hc1d]); rwa [abs_nonpos_iff] at this
    · have := h2 (by linarith [hc1d]) (fun hop => by have := h' hop; linarith [hc2d])
      rwa [abs_nonpos_iff, sub_eq_zero] at this
    · have := h3 hop (by linarith [hc2d]); rwa [abs_nonpos_iff, sub_eq_zero] at this
  -- A window on which the path stays in one regime is affine.
  have hlin : ∀ a b (α β : ℝ), (∀ y, (∃ s ∈ Set.Icc a b, y = X s) → realLoopAt sp o2 he helium y = α + β * y) →
      AffineOn I a b := by
    intro a b α β hy
    refine affineOn_of_line I a b (α + β * A₁) (β * (A₂ - A₁) / T) (fun s hs => ?_)
    rw [show I s = realLoopAt sp o2 he helium (X s) from rfl, hy (X s) ⟨s, hs, rfl⟩]
    simp only [X]; ring
  have hcr := fun c => crossTime_range A₁ A₂ T c hT.le
  have hside := fun c s => crossTime_side A₁ A₂ T c σ s hT hdir
  -- The windows: before the first boundary met, between, and after the last.
  have hc12 : 0 < o2 → σ * c₁ ≤ σ * c₂ ∨ σ * c₂ ≤ σ * c₁ := fun _ => le_total _ _
  have hc1c2 : 0 < o2 → c₁ + 1 / 10 ≤ c₂ := by
    intro hop
    have : 2 * sp ≤ sp / o2 := by rw [le_div_iff₀ hop]; nlinarith
    simp only [c₁, c₂]; linarith
  have hb : ∀ s ∈ Set.Icc 0 T, |I s| ≤ 37 / 5 := hI
  rcases hσ with hσ1 | hσ1
  · -- Rising: oxygen, then the equivalent gas, then (with oxygen in the diluent) the diluent.
    have hasc : A₁ < A₂ := by rw [hσ1, one_mul] at hdir; linarith
    set τ₁ := crossTime A₁ A₂ T c₁
    set τ₂ := if 0 < o2 then crossTime A₁ A₂ T c₂ else T
    have hτ₁ : 0 ≤ τ₁ ∧ τ₁ ≤ T := hcr c₁
    have h12 : τ₁ ≤ τ₂ := by
      simp only [τ₂]; split_ifs with hop
      · exact crossTime_mono A₁ A₂ T c₁ c₂ σ hT (Or.inl hσ1) hdir (by rw [hσ1]; linarith [hc1c2 hop])
      · exact (hcr c₁).2
    have h2T : τ₂ ≤ T := by simp only [τ₂]; split_ifs; exacts [(hcr c₂).2, le_rfl]
    have ha1 : AffineOn I 0 τ₁ := by
      rcases eq_or_lt_of_le hτ₁.1 with h0 | h0
      · rw [← h0]; exact affineOn_point I 0
      · refine hlin 0 τ₁ 0 0 (fun y ⟨s, hs, hys⟩ => ?_)
        have := (hside c₁ s).1 hs.1 hs.2 h0
        rw [hσ1] at this; simp only [one_mul] at this
        rw [hys, (hreg _ (hXr s ⟨hs.1, hs.2.trans (hcr c₁).2⟩)).1 this]; ring
    have ha2 : AffineOn I τ₁ τ₂ := by
      rcases eq_or_lt_of_le h12 with h0 | h0
      · rw [← h0]; exact affineOn_point I τ₁
      · refine hlin τ₁ τ₂ (-(if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) *
          (sp + 627 / 10000)) (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2))
          (fun y ⟨s, hs, hys⟩ => ?_)
        have hτ1 : τ₁ < T := lt_of_lt_of_le h0 h2T
        have hlo := (hside c₁ s).2 hs.1 hτ1
        rw [hσ1] at hlo; simp only [one_mul] at hlo
        rw [hys, (hreg _ (hXr s ⟨(hcr c₁).1.trans hs.1, hs.2.trans h2T⟩)).2.1 hlo (fun hop => ?_)]
        · ring
        · have hτ2 : 0 < crossTime A₁ A₂ T c₂ := by
            simp only [τ₂, hop, ↓reduceIte] at h0; exact lt_of_le_of_lt (hcr c₁).1 h0
          have := (hside c₂ s).1 ((hcr c₁).1.trans hs.1) (by simpa [τ₂, hop] using hs.2) hτ2
          rw [hσ1] at this; simpa using this
    have ha3 : AffineOn I τ₂ T := by
      rcases eq_or_lt_of_le h2T with h0 | h0
      · rw [h0]; exact affineOn_point I T
      · have hop : 0 < o2 := by
          by_contra hop; simp only [τ₂, hop, ↓reduceIte] at h0; exact lt_irrefl _ h0
        refine hlin τ₂ T (-(realFraction helium o2 he) * (627 / 10000)) (realFraction helium o2 he)
          (fun y ⟨s, hs, hys⟩ => ?_)
        have hlo := (hside c₂ s).2 (by simpa [τ₂, hop] using hs.1) (by simpa [τ₂, hop] using h0)
        rw [hσ1] at hlo; simp only [one_mul] at hlo
        rw [hys, (hreg _ (hXr s ⟨((hcr c₁).1.trans h12).trans hs.1, hs.2⟩)).2.2 hop hlo]; ring
    exact tensionRun_rescale x I k T c δ τ₁ τ₂ (37 / 5) hk hIc (hcr c₁).1 h12 h2T hc hδ0 hδ1 hd
      ha1 ha2 ha3 hx hb
  · -- Falling: (with oxygen in the diluent) the diluent, then the equivalent gas, then oxygen.
    have hdesc : A₂ < A₁ := by rw [hσ1] at hdir; linarith
    set τ₁ := if 0 < o2 then crossTime A₁ A₂ T c₂ else 0
    set τ₂ := crossTime A₁ A₂ T c₁
    have hτ₂ : 0 ≤ τ₂ ∧ τ₂ ≤ T := hcr c₁
    have h01 : 0 ≤ τ₁ := by simp only [τ₁]; split_ifs; exacts [(hcr c₂).1, le_rfl]
    have h12 : τ₁ ≤ τ₂ := by
      simp only [τ₁]; split_ifs with hop
      · exact crossTime_mono A₁ A₂ T c₂ c₁ σ hT (Or.inr hσ1) hdir (by rw [hσ1]; linarith [hc1c2 hop])
      · exact (hcr c₁).1
    have ha1 : AffineOn I 0 τ₁ := by
      rcases eq_or_lt_of_le h01 with h0 | h0
      · rw [← h0]; exact affineOn_point I 0
      · have hop : 0 < o2 := by
          by_contra hop; simp only [τ₁, hop, ↓reduceIte] at h0; exact lt_irrefl _ h0
        refine hlin 0 τ₁ (-(realFraction helium o2 he) * (627 / 10000)) (realFraction helium o2 he)
          (fun y ⟨s, hs, hys⟩ => ?_)
        have := (hside c₂ s).1 hs.1 (by simpa [τ₁, hop] using hs.2) (by simpa [τ₁, hop] using h0)
        rw [hσ1] at this; simp only [neg_one_mul, neg_le_neg_iff] at this
        rw [hys, (hreg _ (hXr s ⟨hs.1, hs.2.trans (h12.trans (hcr c₁).2)⟩)).2.2 hop this]; ring
    have ha2 : AffineOn I τ₁ τ₂ := by
      rcases eq_or_lt_of_le h12 with h0 | h0
      · rw [← h0]; exact affineOn_point I τ₁
      · refine hlin τ₁ τ₂ (-(if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) *
          (sp + 627 / 10000)) (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2))
          (fun y ⟨s, hs, hys⟩ => ?_)
        have hτ2 : 0 < τ₂ := lt_of_le_of_lt h01 h0
        have hlo := (hside c₁ s).1 (h01.trans hs.1) hs.2 hτ2
        rw [hσ1] at hlo; simp only [neg_one_mul, neg_le_neg_iff] at hlo
        rw [hys, (hreg _ (hXr s ⟨h01.trans hs.1, hs.2.trans (hcr c₁).2⟩)).2.1 hlo (fun hop => ?_)]
        · ring
        · have hτ1 : crossTime A₁ A₂ T c₂ < T := by
            simp only [τ₁, hop, ↓reduceIte] at h0; exact lt_of_lt_of_le h0 (hcr c₁).2
          have := (hside c₂ s).2 (by simpa [τ₁, hop] using hs.1) hτ1
          rw [hσ1] at this; simpa using this
    have ha3 : AffineOn I τ₂ T := by
      rcases eq_or_lt_of_le hτ₂.2 with h0 | h0
      · rw [h0]; exact affineOn_point I T
      · refine hlin τ₂ T 0 0 (fun y ⟨s, hs, hys⟩ => ?_)
        have := (hside c₁ s).2 hs.1 h0
        rw [hσ1] at this; simp only [neg_one_mul, neg_le_neg_iff] at this
        rw [hys, (hreg _ (hXr s ⟨((hcr c₁).1).trans hs.1, hs.2⟩)).1 this]; ring
    exact tensionRun_rescale x I k T c δ τ₁ τ₂ (37 / 5) hk hIc h01 h12 (hcr c₁).2 hc hδ0 hδ1 hd
      ha1 ha2 ha3 hx hb

/-- The total duration of a chain of pieces is the pace times the distance
covered, to within `2^-50`. -/
theorem chainDur_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (pace σ k₁ k₂ o2 a₂ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hpace : 1 / 2 ^ 8 ≤ pace) (hpace1 : pace ≤ 2 ^ 55) :
    ∀ (F : List ℝ) (p : ℝ), ChainOK (LegPair σ k₁ k₂ o2) p (F ++ [a₂]) →
      |chainDur rnd pace p (F ++ [a₂]) - pace * (σ * (a₂ - p))| ≤ pace * (σ * (a₂ - p)) / 2 ^ 50 := by
  have hpp : 0 < pace := lt_of_lt_of_le (by positivity) hpace
  have hpace40 : pace ≤ 2 ^ 55 := hpace1
  intro F
  induction F with
  | nil =>
    intro p hch
    obtain ⟨hpq, -⟩ := hch
    obtain ⟨hLeq, hL0, hL1⟩ := legPair_len σ k₁ k₂ o2 p a₂ hσ hpq
    have hd := pieceDur_close rnd hr pace p a₂ hpace hpace1 hL0 hL1
    simp only [List.nil_append, chainDur, add_zero]
    rw [hLeq, mul_comm pace]
    calc |pieceDur rnd pace p a₂ - |a₂ - p| * pace| ≤ |a₂ - p| * pace / 2 ^ 50 := hd
      _ = |a₂ - p| * pace / 2 ^ 50 := rfl
  | cons f F ih =>
    intro p hch
    obtain ⟨hpq, hch'⟩ := hch
    obtain ⟨hLeq, hL0, hL1⟩ := legPair_len σ k₁ k₂ o2 p f hσ hpq
    have hd := abs_le.mp (pieceDur_close rnd hr pace p f hpace hpace1 hL0 hL1)
    have hi := abs_le.mp (ih f hch')
    rw [List.cons_append, chainDur]
    have hsplit : pace * (σ * (a₂ - p)) = pace * (σ * (f - p)) + pace * (σ * (a₂ - f)) := by ring
    rw [abs_le, hsplit, hLeq]
    have : pace * |f - p| = |f - p| * pace := mul_comm _ _
    constructor <;> nlinarith

-- A long chain of rounding estimates; it needs more than the default elaboration budget.
set_option maxHeartbeats 2000000 in
/-- The pace in minutes per bar of a loop leg, from its computed span. -/
theorem loopPace_facts (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (t S L sc W0 : ℝ)
    (hsc : |sc - L| ≤ L / 2 ^ 52) (hLS : |L - S| ≤ 4 / 2 ^ 47) (hS0 : 1 / 2 ^ 16 ≤ S)
    (hS1 : S ≤ 16) (hfast : S ≤ 128 * t) (ht1 : t ≤ 2 ^ 38) (hsteep : S * 640 ≤ W0 * t)
    (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20) :
    1 / 2 ^ 8 ≤ rnd (t / sc) ∧ rnd (t / sc) ≤ 2 ^ 55 ∧ 640 ≤ (W0 + 1 / 2) * rnd (t / sc) ∧
      |rnd (t / sc) * L - t| ≤ t / 2 ^ 50 := by
  have hLS' := abs_le.mp hLS
  have hsc' := abs_le.mp hsc
  have htp : 0 < t := by
    have : (0 : ℝ) < 1 / 2 ^ 16 := by positivity
    linarith
  have hL0 : 1 / 2 ^ 17 ≤ L := by
    have : (1 : ℝ) / 2 ^ 17 + 4 / 2 ^ 47 ≤ 1 / 2 ^ 16 := by norm_num
    linarith
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hL0
  have hL52 : L / 2 ^ 52 ≤ L / 2 ^ 30 := div_le_div_of_nonneg_left hLp.le (by norm_num) (by norm_num)
  have hsc0 : L - L / 2 ^ 52 ≤ sc := by linarith
  have hscp : 0 < sc := by
    have : L / 2 ^ 52 < L := div_lt_self hLp (by norm_num)
    linarith
  -- The computed span is within `2^-28` of the real one, relatively.
  have hscS : sc ≤ S * (1 + 1 / 2 ^ 28) := by
    have h4 : (4 : ℝ) / 2 ^ 47 ≤ S / 2 ^ 29 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (4 : ℝ) / 2 ^ 47 * 2 ^ 29 = 1 / 2 ^ 16 := by norm_num
      linarith
    have hL2 : L ≤ 2 * S := by
      have : S / 2 ^ 29 ≤ S := div_le_self (by linarith) (by norm_num)
      linarith
    have h5 : L / 2 ^ 52 ≤ S / 2 ^ 29 := by
      calc L / 2 ^ 52 ≤ 2 * S / 2 ^ 52 := div_le_div_of_nonneg_right hL2 (by norm_num)
        _ ≤ S / 2 ^ 29 := by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    have : S / 2 ^ 29 + S / 2 ^ 29 = S * (1 / 2 ^ 28) := by ring
    nlinarith
  set x0 := t / sc
  have hx0p : 0 < x0 := div_pos htp hscp
  have hx0hi : x0 ≤ 2 ^ 55 := by
    rw [div_le_iff₀ hscp]
    have : (2 : ℝ) ^ 55 * (1 / 2 ^ 16 - 1 / 2 ^ 40) ≤ 2 ^ 55 * sc := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have : L / 2 ^ 52 ≤ 1 / 2 ^ 47 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      have : (1 : ℝ) / 2 ^ 16 - 1 / 2 ^ 40 ≤ 1 / 2 ^ 16 - 4 / 2 ^ 47 - 1 / 2 ^ 47 := by norm_num
      linarith
    have : (2 : ℝ) ^ 38 ≤ 2 ^ 55 * (1 / 2 ^ 16 - 1 / 2 ^ 40) := by norm_num
    linarith
  have hx0lo : (t / S) / (1 + 1 / 2 ^ 28) ≤ x0 := by
    rw [div_div, div_le_div_iff₀ (by positivity) hscp]
    exact mul_le_mul_of_nonneg_left hscS htp.le
  have hx0lo' : 1 / 2 ^ 7 / (1 + 1 / 2 ^ 28) ≤ x0 := by
    refine le_trans ?_ hx0lo
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ (by linarith)]; linarith
  have e := rnd_rel_error_normal rnd hr x0 (by rw [abs_of_pos hx0p]; linarith [show (2 : ℝ) ^ 55 ≤ 2 ^ 60 by norm_num])
    (by rw [abs_of_pos hx0p]
        have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 7 / (1 + 1 / 2 ^ 28) := by norm_num
        linarith)
  rw [abs_of_pos hx0p] at e
  have ea := abs_le.mp e
  set pace := rnd x0
  have h55 : Binary64Value ((2 : ℝ) ^ 55) := ⟨1, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp55 : pace ≤ 2 ^ 55 := nearest_le_of_representable _ _ _ h55 hx0hi
    (hr _ (by rw [abs_of_pos hx0p]; linarith [show (2 : ℝ) ^ 55 ≤ 2 ^ 60 by norm_num]))
  have hplo : x0 - x0 / 2 ^ 52 ≤ pace := by linarith
  have hpace0 : 1 / 2 ^ 8 ≤ pace := by
    have : x0 - x0 / 2 ^ 52 = x0 * (1 - 1 / 2 ^ 52) := by ring
    have : 1 / 2 ^ 7 / (1 + 1 / 2 ^ 28) * (1 - 1 / 2 ^ 52) ≤ x0 * (1 - 1 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_right hx0lo' (by norm_num)
    have : (1 : ℝ) / 2 ^ 8 ≤ 1 / 2 ^ 7 / (1 + 1 / 2 ^ 28) * (1 - 1 / 2 ^ 52) := by norm_num
    linarith
  refine ⟨hpace0, hp55, ?_, ?_⟩
  · -- Steepness: `W0 · pace` is at least `640` less a sliver, which half a pace covers.
    have hts : 640 ≤ W0 * (t / S) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]; linarith
    have hpS : (t / S) * (1 - 1 / 2 ^ 27) ≤ pace := by
      have : (t / S) / (1 + 1 / 2 ^ 28) * (1 - 1 / 2 ^ 52) ≤ x0 * (1 - 1 / 2 ^ 52) :=
        mul_le_mul_of_nonneg_right hx0lo (by norm_num)
      have : (t / S) * (1 - 1 / 2 ^ 27) ≤ (t / S) / (1 + 1 / 2 ^ 28) * (1 - 1 / 2 ^ 52) := by
        have hu : 0 ≤ t / S := div_nonneg htp.le (by linarith)
        have hnum : (1 : ℝ) - 1 / 2 ^ 27 ≤ (1 - 1 / 2 ^ 52) / (1 + 1 / 2 ^ 28) := by norm_num
        calc (t / S) * (1 - 1 / 2 ^ 27) ≤ (t / S) * ((1 - 1 / 2 ^ 52) / (1 + 1 / 2 ^ 28)) :=
              mul_le_mul_of_nonneg_left hnum hu
          _ = (t / S) / (1 + 1 / 2 ^ 28) * (1 - 1 / 2 ^ 52) := by ring
      linarith
    have : W0 * ((t / S) * (1 - 1 / 2 ^ 27)) ≤ W0 * pace := mul_le_mul_of_nonneg_left hpS hW0
    have htS : 0 ≤ t / S := div_nonneg htp.le (by linarith)
    have hhalf : (t / S) / 2 ≤ pace := by
      have : (t / S) / 2 ≤ (t / S) * (1 - 1 / 2 ^ 27) := by nlinarith
      linarith
    have hsliver : W0 * (t / S) * (1 / 2 ^ 27) ≤ (t / S) / 4 := by
      have : W0 * (1 / 2 ^ 27) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by norm_num)]; linarith
      nlinarith
    nlinarith
  · -- `pace · L` against `t`.
    have hxL : |x0 * L - t| ≤ t / 2 ^ 51 := by
      simp only [x0]
      rw [show t / sc * L - t = t / sc * (L - sc) by field_simp, abs_mul,
        abs_of_pos (div_pos htp hscp), abs_sub_comm]
      calc t / sc * |sc - L| ≤ t / sc * (L / 2 ^ 52) := mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = t * (L / sc) / 2 ^ 52 := by ring
        _ ≤ t * 2 / 2 ^ 52 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ htp.le
          rw [div_le_iff₀ hscp]
          have : L / 2 ^ 52 ≤ L / 2 := div_le_div_of_nonneg_left hLp.le (by norm_num) (by norm_num)
          linarith
        _ = t / 2 ^ 51 := by ring
    have hxL2 : x0 * L ≤ 2 * t := by
      have := (abs_le.mp hxL).2
      have : t / 2 ^ 51 ≤ t := div_le_self htp.le (by norm_num)
      linarith
    have : |pace * L - x0 * L| ≤ x0 * L / 2 ^ 52 := by
      rw [← sub_mul, abs_mul, abs_of_pos hLp]
      calc |pace - x0| * L ≤ x0 / 2 ^ 52 * L := mul_le_mul_of_nonneg_right e hLp.le
        _ = x0 * L / 2 ^ 52 := by ring
    have := abs_sub_le (pace * L) (x0 * L) t
    have : x0 * L / 2 ^ 52 ≤ 2 * t / 2 ^ 52 := div_le_div_of_nonneg_right hxL2 (by norm_num)
    have : 2 * t / 2 ^ 52 + t / 2 ^ 51 ≤ t / 2 ^ 50 := by
      have : 2 * t / 2 ^ 52 + t / 2 ^ 51 = t / 2 ^ 50 := by ring
      rw [this]
    linarith

/-- Along a leg the real inspired pressure stays between zero and the larger of
its values at the ends. -/
theorem legInput_bounds (sp o2 he : ℝ) (helium : Bool) (A₁ A₂ T : ℝ) (hsp0 : 1 / 10 ≤ sp)
    (hhe : 0 ≤ he) (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) (hT : 0 < T)
    (hA₁ : 1 / 2 ≤ A₁) (hA₂ : 1 / 2 ≤ A₂) (hin₁ : realLoopAt sp o2 he helium A₁ ≤ 37 / 5)
    (hin₂ : realLoopAt sp o2 he helium A₂ ≤ 37 / 5) :
    ∀ s ∈ Set.Icc 0 T, 0 ≤ legInput sp o2 he helium A₁ A₂ T s ∧
      legInput sp o2 he helium A₁ A₂ T s ≤ 37 / 5 := by
  intro s hs
  have hu : 0 ≤ s / T ∧ s / T ≤ 1 := ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
  have hX : A₁ + (A₂ - A₁) * s / T = A₁ * (1 - s / T) + A₂ * (s / T) := by ring
  have hXlo : min A₁ A₂ ≤ A₁ + (A₂ - A₁) * s / T := by
    rw [hX]; have := min_le_left A₁ A₂; have := min_le_right A₁ A₂; nlinarith
  have hXhi : A₁ + (A₂ - A₁) * s / T ≤ max A₁ A₂ := by
    rw [hX]; have := le_max_left A₁ A₂; have := le_max_right A₁ A₂; nlinarith
  have h05 : 1 / 2 ≤ A₁ + (A₂ - A₁) * s / T := le_trans (le_min hA₁ hA₂) hXlo
  refine ⟨(loop_regime_gap sp o2 he _ 0 helium hsp0 hhe hsum ho0 ho1 le_rfl (by norm_num) h05).1, ?_⟩
  have hm := (realLoopAt_mono_lip sp o2 he helium (by linarith) hhe hsum ho0 ho1 _ _ hXhi).1
  refine hm.trans ?_
  rcases le_total A₁ A₂ with h | h
  · rw [max_eq_right h]; exact hin₂
  · rw [max_eq_left h]; exact hin₁

-- 2^-1074 and binary64Max are past Lean's default limits on literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- A depth change on the loop, crossing boundaries where the loop changes
character or not, against the real leg: the inspired pressure of the loop along
the linear depth change, which is continuous across the boundaries. The ends are
each at least `2^-30` bar from both boundaries, the leg spans at least `2^-16`
bar at no more than 128 bar a minute, and it takes at most `2^38` minutes. The
computed result is a binary64 value within the larger of the incoming difference
and `2^-37`, plus `3 β + 2^-40` for `β = (W0 + 5137)/2^44 + 2^-37 + 25·2^-47`;
the real tension stays in range. -/
theorem loopLeg_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour h W0 : ℝ) (helium : Bool)
    (sp o2 he a₁ a₂ A₁ A₂ t C R : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192)
    (hsp0 : 1 / 10 ≤ sp) (hsp1 : sp ≤ 3) (hhe : 0 ≤ he) (hhev : Binary64Value he)
    (hsum : o2 + he ≤ 1) (ho : o2 = 0 ∨ (1 / 20 ≤ o2 ∧ o2 ≤ 1 / 2))
    (ha₁ : |a₁ - A₁| ≤ 2 / 2 ^ 47) (ha₂ : |a₂ - A₂| ≤ 2 / 2 ^ 47)
    (ha₁r : 1 / 2 ≤ a₁ ∧ a₁ ≤ 16) (ha₂r : 1 / 2 ≤ a₂ ∧ a₂ ≤ 16)
    (hA₁ : 1 / 2 ≤ A₁ ∧ A₁ ≤ 16) (hA₂ : 1 / 2 ≤ A₂ ∧ A₂ ≤ 16)
    (hsep₁ : 1 / 2 ^ 30 ≤ |A₁ - (sp + 627 / 10000)|)
    (hsep₂ : 1 / 2 ^ 30 ≤ |A₂ - (sp + 627 / 10000)|)
    (hsep₁' : 0 < o2 → 1 / 2 ^ 30 ≤ |A₁ - (sp / o2 + 627 / 10000)|)
    (hsep₂' : 0 < o2 → 1 / 2 ^ 30 ≤ |A₂ - (sp / o2 + 627 / 10000)|)
    (hspan : 1 / 2 ^ 16 ≤ |A₂ - A₁|) (ht1 : t ≤ 2 ^ 38) (hfast : |A₂ - A₁| ≤ 128 * t)
    (hsteep : |A₂ - A₁| * 640 ≤ W0 * t)
    (hin₁ : realLoopAt sp o2 he helium A₁ ≤ 37 / 5) (hin₂ : realLoopAt sp o2 he helium A₂ ≤ 37 / 5)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 37 / 5) (hCR : |C - R| ≤ 1 / 40) :
    Binary64Value (fpLoopRamp rnd exp2c vapour h helium sp o2 he a₁ a₂ t C) ∧
      |fpLoopRamp rnd exp2c vapour h helium sp o2 he a₁ a₂ t C -
        tensionRun R (legInput sp o2 he helium A₁ A₂ t) (decayRate h) t| ≤
        max |C - R| (1 / 2 ^ 37) + (3 * ((W0 + 5137) / 2 ^ 44 + 1 / 2 ^ 37 + 25 / 2 ^ 47) + 1 / 2 ^ 40) ∧
      0 ≤ tensionRun R (legInput sp o2 he helium A₁ A₂ t) (decayRate h) t ∧
      tensionRun R (legInput sp o2 he helium A₁ A₂ t) (decayRate h) t ≤ 37 / 5 := by
  set k := decayRate h
  have hk : 0 < k := decayRate_positive h (by linarith)
  set β := (W0 + 5137) / 2 ^ 44 + 1 / 2 ^ 37 + 25 / 2 ^ 47 with hβdef
  have hβ : 0 ≤ β := by positivity
  have e := fun y hy => rnd_error_64 rnd (2 ^ 60) y hr (by norm_num) hy
  have hva := abs_le.mp hvap
  have h1a := abs_le.mp ha₁
  have h2a := abs_le.mp ha₂
  have ho0 : 0 ≤ o2 := by
    rcases ho with h | h
    · rw [h]
    · linarith [h.1]
  have ho1 : o2 ≤ 1 / 2 := by
    rcases ho with h | h
    · rw [h]; norm_num
    · linarith [h.2]
  set S := |A₂ - A₁|
  set L := |a₂ - a₁|
  have hLS : |L - S| ≤ 4 / 2 ^ 47 := by
    have := abs_abs_sub_abs_le_abs_sub (a₂ - a₁) (A₂ - A₁)
    have : |a₂ - a₁ - (A₂ - A₁)| ≤ 4 / 2 ^ 47 := by rw [abs_le]; constructor <;> linarith
    simp only [L, S]; linarith
  have hS1 : S ≤ 16 := by simp only [S]; rw [abs_le]; constructor <;> linarith
  have htp : 0 < t := by
    have : (0 : ℝ) < 1 / 2 ^ 16 := by positivity
    linarith
  -- The computed span and the pace.
  have hL0 : 1 / 2 ^ 17 ≤ L := by
    have := (abs_le.mp hLS).1
    have : (1 : ℝ) / 2 ^ 17 + 4 / 2 ^ 47 ≤ 1 / 2 ^ 16 := by norm_num
    linarith
  have hspan_c := rnd_rel_error_normal rnd hr (a₂ - a₁) (by rw [abs_le]; constructor <;> linarith)
    (by linarith [show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 17 by norm_num])
  have hsc : |(|rnd (a₂ - a₁)|) - L| ≤ L / 2 ^ 52 :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans hspan_c
  obtain ⟨hpace, hpace1, hsteepP, hpL⟩ := loopPace_facts rnd hr t S L |rnd (a₂ - a₁)| W0 hsc hLS
    hspan hS1 hfast ht1 hsteep hW0 (by linarith)
  have hpos : 0 < |rnd (a₂ - a₁)| := by
    have := (abs_le.mp hsc).1
    have : L / 2 ^ 52 < L := div_lt_self (lt_of_lt_of_le (by positivity) hL0) (by norm_num)
    linarith
  set pace := rnd (t / |rnd (a₂ - a₁)|)
  have hpp : 0 < pace := lt_of_lt_of_le (by positivity) hpace
  -- The direction of travel, the same for the computed and the real ends.
  set σ : ℝ := if a₁ < a₂ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    simp only [σ]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL0
  have hσc : σ * (a₂ - a₁) = L := by
    simp only [σ, L]; split_ifs with hlt
    · rw [one_mul, abs_of_pos (by linarith)]
    · have : a₂ ≠ a₁ := by intro h; simp [L, h] at hLpos
      rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hlt) this |> fun h => by linarith)]; ring
  have hσr : σ * (A₂ - A₁) = S := by
    have hSL : S ≥ L - 4 / 2 ^ 47 := by linarith [(abs_le.mp hLS).2]
    simp only [σ, S]; split_ifs with hlt
    · have : 0 < A₂ - A₁ := by
        have : (2 : ℝ) / 2 ^ 47 + 2 / 2 ^ 47 < 1 / 2 ^ 17 := by norm_num
        have : L = a₂ - a₁ := by simp only [L]; exact abs_of_pos (by linarith)
        linarith
      rw [one_mul, abs_of_pos this]
    · have : A₂ - A₁ < 0 := by
        have : a₂ ≤ a₁ := not_lt.mp hlt
        have : L = a₁ - a₂ := by simp only [L]; rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
        have : (4 : ℝ) / 2 ^ 47 < 1 / 2 ^ 17 := by norm_num
        linarith
      rw [abs_of_neg this]; ring
  have hdirc : σ * a₁ < σ * a₂ := by nlinarith
  -- The computed boundaries.
  set k₁ := rnd (sp + vapour) with hk₁def
  set k₂ := rnd (rnd (sp / o2) + vapour) with hk₂def
  have hk1 : |k₁ - (sp + 627 / 10000)| ≤ 3 / 2 ^ 47 := by
    have := abs_le.mp (e (sp + vapour) (by rw [abs_le]; constructor <;> linarith))
    rw [abs_le]; constructor <;> linarith [show (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 by norm_num]
  have hk2 : 0 < o2 → |k₂ - (sp / o2 + 627 / 10000)| ≤ 3 / 2 ^ 47 := by
    intro hop
    have ho' : 1 / 20 ≤ o2 := by
      rcases ho with h | h
      · linarith
      · exact h.1
    have hq : sp / o2 ≤ 60 := by rw [div_le_iff₀ hop]; linarith
    have hq0 : 0 ≤ sp / o2 := div_nonneg (by linarith) hop.le
    have rqa := abs_le.mp (e (sp / o2) (by rw [abs_of_nonneg hq0]; linarith))
    have rca := abs_le.mp (e (rnd (sp / o2) + vapour) (by rw [abs_le]; constructor <;> linarith))
    rw [abs_le]; constructor <;> linarith [show (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 by norm_num]
  have hc1c2 : 0 < o2 → sp + 627 / 10000 + 1 / 10 ≤ sp / o2 + 627 / 10000 := by
    intro hop
    have : 2 * sp ≤ sp / o2 := by rw [le_div_iff₀ hop]; nlinarith
    linarith
  -- Each boundary is at least `2^-31` from each computed end.
  have hgap : ∀ kk c, |kk - c| ≤ 3 / 2 ^ 47 → 1 / 2 ^ 30 ≤ |A₁ - c| → 1 / 2 ^ 30 ≤ |A₂ - c| →
      1 / 2 ^ 31 ≤ |kk - a₁| ∧ 1 / 2 ^ 31 ≤ |kk - a₂| := by
    intro kk c hkc h1 h2
    have g : (3 : ℝ) / 2 ^ 47 + 2 / 2 ^ 47 + 1 / 2 ^ 31 ≤ 1 / 2 ^ 30 := by norm_num
    constructor
    · have := abs_sub_abs_le_abs_sub (A₁ - c) (a₁ - kk)
      have : |A₁ - c - (a₁ - kk)| ≤ 5 / 2 ^ 47 := by
        have := abs_le.mp hkc; rw [abs_le]; constructor <;> linarith
      rw [abs_sub_comm kk a₁]
      linarith
    · have := abs_sub_abs_le_abs_sub (A₂ - c) (a₂ - kk)
      have : |A₂ - c - (a₂ - kk)| ≤ 5 / 2 ^ 47 := by
        have := abs_le.mp hkc; rw [abs_le]; constructor <;> linarith
      rw [abs_sub_comm kk a₂]
      linarith
  have hg1 := hgap k₁ _ hk1 hsep₁ hsep₂
  have hg2 : 0 < o2 → 1 / 2 ^ 31 ≤ |k₂ - a₁| ∧ 1 / 2 ^ 31 ≤ |k₂ - a₂| :=
    fun hop => hgap k₂ _ (hk2 hop) (hsep₁' hop) (hsep₂' hop)
  -- The boundaries' list, sorted along the way with room between.
  set cs := fpLoopCuts rnd vapour sp o2 a₁ a₂
  have hcs : cs.Pairwise (fun c c' => σ * c + 1 / 2 ^ 31 ≤ σ * c') := by
    simp only [cs, fpLoopCuts, σ]
    by_cases hlt : a₁ < a₂ <;> by_cases hop : 0 < o2 <;> simp only [hlt, hop, ↓reduceIte] <;>
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq,
        List.cons_append, List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        List.Pairwise.nil, and_true, one_mul, neg_one_mul]
    · have := abs_le.mp (hk2 hop); have := abs_le.mp hk1; have := hc1c2 hop; linarith
    · have := abs_le.mp (hk2 hop); have := abs_le.mp hk1; have := hc1c2 hop; linarith
  have hcs' : cs.Pairwise (fun c c' => σ * c < σ * c') :=
    hcs.imp (fun h => by linarith [show (0 : ℝ) < 1 / 2 ^ 31 by positivity])
  have hmem1 : k₁ ∈ cs := by
    simp only [cs, fpLoopCuts]; split_ifs <;> simp [hk₁def]
  have hmem2 : 0 < o2 → k₂ ∈ cs := by
    intro hop; simp only [cs, fpLoopCuts]; split_ifs <;> simp [hk₂def]
  -- Rust's walk is the chain through the boundaries ahead.
  set F := cs.filter (fun c => decide (CutAhead c a₁ a₂))
  have hfold : fpLoopRamp rnd exp2c vapour h helium sp o2 he a₁ a₂ t C =
      fpLoopChain rnd exp2c vapour h helium sp o2 he pace a₁ (F ++ [a₂]) C := by
    unfold fpLoopRamp
    rw [ite_eq_left hpos]
    exact loopRamp_fold rnd exp2c vapour h helium sp o2 he pace a₂ σ hσ cs a₁ C hcs' hdirc
  have hF : ∀ y ∈ F, σ * a₁ < σ * y ∧ σ * y < σ * a₂ ∧ y ∈ cs := by
    intro y hy
    rw [List.mem_filter, decide_eq_true_eq] at hy
    exact ⟨((cutAhead_iff σ y a₁ a₂ hσ hdirc).mp hy.2).1,
      ((cutAhead_iff σ y a₁ a₂ hσ hdirc).mp hy.2).2, hy.1⟩
  have hσabs : ∀ z : ℝ, |σ * z| = |z| := by
    intro z; rcases hσ with h | h <;> rw [h] <;> simp
  have hgapF : ∀ y ∈ F, σ * a₁ + 1 / 2 ^ 31 ≤ σ * y ∧ σ * y + 1 / 2 ^ 31 ≤ σ * a₂ := by
    intro y hy
    obtain ⟨h1, h2, hyc⟩ := hF y hy
    have hyk : y = k₁ ∨ (0 < o2 ∧ y = k₂) := by
      simp only [cs, fpLoopCuts] at hyc
      by_cases hop : 0 < o2 <;> by_cases hlt : a₁ < a₂ <;>
        simp only [hop, hlt, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false, List.nil_append] at hyc <;> tauto
    have hgy : 1 / 2 ^ 31 ≤ |y - a₁| ∧ 1 / 2 ^ 31 ≤ |y - a₂| := by
      rcases hyk with rfl | ⟨hop, rfl⟩
      · exact hg1
      · exact hg2 hop
    have e1 : |y - a₁| = σ * y - σ * a₁ := by
      rw [← hσabs, mul_sub, abs_of_pos (by linarith)]
    have e2 : |y - a₂| = σ * a₂ - σ * y := by
      rw [abs_sub_comm, ← hσabs, mul_sub, abs_of_pos (by linarith)]
    constructor <;> linarith [hgy.1, hgy.2]
  have hFrange : ∀ y ∈ F, 1 / 2 ≤ y ∧ y ≤ 16 := by
    intro y hy
    obtain ⟨h1, h2, -⟩ := hF y hy
    rcases hσ with hs | hs <;> rw [hs] at h1 h2 <;> simp only [one_mul, neg_one_mul,
      neg_lt_neg_iff] at h1 h2 <;> constructor <;> linarith
  have hpw : (a₁ :: (F ++ [a₂])).Pairwise (fun c c' => σ * c + 1 / 2 ^ 31 ≤ σ * c') := by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun y hy => ?_, ⟨(hcs.sublist List.filter_sublist), List.pairwise_singleton _ _,
      fun y hy z hz => ?_⟩⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact (hgapF y hy).1
      · rw [List.mem_singleton] at hy; rw [hy]
        have : (1 : ℝ) / 2 ^ 31 ≤ L := le_trans (by norm_num) hL0
        linarith
    · rw [List.mem_singleton] at hz; rw [hz]; exact (hgapF y hy).2
  have hrange : ∀ y ∈ a₁ :: (F ++ [a₂]), 1 / 2 ≤ y ∧ y ≤ 16 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ha₁r
    rcases List.mem_append.mp hy with hy | hy
    · exact hFrange y hy
    · rw [List.mem_singleton] at hy; rw [hy]; exact ha₂r
  have hcut : ∀ kk ∈ cs, σ * kk ≤ σ * a₁ ∨ σ * a₂ ≤ σ * kk ∨ kk ∈ F := by
    intro kk hkk
    by_cases hA : CutAhead kk a₁ a₂
    · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hkk, by simpa using hA⟩))
    · rw [cutAhead_iff σ kk a₁ a₂ hσ hdirc] at hA
      push Not at hA
      by_cases h' : σ * a₁ < σ * kk
      · exact Or.inr (Or.inl (hA h'))
      · exact Or.inl (not_lt.mp h')
  have hchain := chain_legPair σ k₁ k₂ o2 a₂ hσ F a₁ hpw hrange (hcut k₁ hmem1)
    (fun hop => hcut k₂ (hmem2 hop))
  -- The total computed duration.
  set tt := chainDur rnd pace a₁ (F ++ [a₂])
  have htt := abs_le.mp (chainDur_close rnd hr pace σ k₁ k₂ o2 a₂ hσ hpace hpace1 F a₁ hchain)
  rw [hσc] at htt
  have hpL' := abs_le.mp hpL
  have hpL50 : pace * L / 2 ^ 50 ≤ pace * L := div_le_self (by positivity) (by norm_num)
  have htt0 : 0 < tt := by
    have : pace * L / 2 ^ 50 ≤ pace * L / 2 := div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by norm_num)
    have : 0 < pace * L := mul_pos hpp hLpos
    linarith
  have hpLt : pace * L ≤ 2 * t := by
    have : t / 2 ^ 50 ≤ t := div_le_self htp.le (by norm_num)
    linarith
  have htt1 : tt ≤ 2 ^ 40 := by
    have : pace * L / 2 ^ 50 ≤ pace * L := hpL50
    have : (2 : ℝ) * 2 * 2 ^ 38 ≤ 2 ^ 40 := by norm_num
    nlinarith
  have hS : abs (tt / pace - |A₂ - A₁|) ≤ 8 / 2 ^ 47 := by
    have h1 : |tt / pace - L| ≤ L / 2 ^ 50 := by
      rw [show tt / pace - L = (tt - pace * L) / pace by field_simp, abs_div, abs_of_pos hpp,
        div_le_iff₀ hpp]
      have : |tt - pace * L| ≤ pace * L / 2 ^ 50 := by rw [abs_le]; constructor <;> linarith
      calc |tt - pace * L| ≤ pace * L / 2 ^ 50 := this
        _ = L / 2 ^ 50 * pace := by ring
    have hL17 : L ≤ 17 := by have := (abs_le.mp hLS).2; linarith
    have : L / 2 ^ 50 ≤ 17 / 2 ^ 50 := div_le_div_of_nonneg_right hL17 (by norm_num)
    have := abs_sub_le (tt / pace) L |A₂ - A₁|
    have : (17 : ℝ) / 2 ^ 50 + 4 / 2 ^ 47 ≤ 8 / 2 ^ 47 := by norm_num
    linarith
  have hS17 : tt / pace ≤ 17 := by
    rw [div_le_iff₀ hpp]
    have hL : L ≤ 16 + 4 / 2 ^ 47 := by have := (abs_le.mp hLS).2; linarith
    have : pace * L / 2 ^ 50 ≤ pace * L := hpL50
    nlinarith
  have hJ := legInput_bounds sp o2 he helium A₁ A₂ tt hsp0 hhe hsum ho0 ho1 htt0 hA₁.1 hA₂.1 hin₁ hin₂
  have hlen : ((F ++ [a₂]).length : ℝ) ≤ 3 := by
    have : F.length ≤ cs.length := List.length_filter_le _ _
    have : cs.length ≤ 2 := by
      simp only [cs, fpLoopCuts]; split_ifs <;> simp
    simp only [List.length_append, List.length_singleton]
    have : (F.length : ℝ) ≤ 2 := by exact_mod_cast (le_trans ‹F.length ≤ cs.length› this)
    push_cast; linarith
  have hβ3 : ((F ++ [a₂]).length : ℝ) * β ≤ 3 * β := mul_le_mul_of_nonneg_right hlen hβ
  have hβsmall : 3 * β ≤ 1 / 40 := by
    simp only [β]
    have : (W0 + 5137) / 2 ^ 44 ≤ 2 ^ 20 / 2 ^ 44 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have : (3 : ℝ) * (2 ^ 20 / 2 ^ 44 + 1 / 2 ^ 37 + 25 / 2 ^ 47) ≤ 1 / 40 := by norm_num
    nlinarith
  obtain ⟨hv, hb⟩ := loopChain_close rnd exp2c hr hexp2 vapour h W0 helium sp o2 he pace a₁ A₁ A₂ tt R σ
    hvap hvap' hh0 hh1 hW0 hW1 hsp0 hsp1 hhe hhev hsum ho0 ho1 hk1 hk2 hpace hpace1 hsteepP
    htt0 htt1 hS hS17 (abs_sub_comm a₁ A₁ ▸ ha₁) hσ hσr ⟨hR0, hR1⟩ hJ (F ++ [a₂]) a₁ C 0 hchain
    le_rfl (by rw [zero_add]) (by simp)
    (by
      rw [tensionRun_zero, ← hβdef]
      have := max_le hCR (show (1 : ℝ) / 2 ^ 37 ≤ 1 / 40 by norm_num)
      linarith)
  rw [tensionRun_zero, ← hβdef] at hb
  -- The real leg on the computed time, against the real leg.
  set c := tt / t
  have hc : 0 < c := div_pos htt0 htp
  have hcd : |c - 1| ≤ 1 / 2 ^ 48 := by
    rw [show c - 1 = (tt - t) / t by simp only [c]; field_simp, abs_div, abs_of_pos htp,
      div_le_iff₀ htp]
    have : |tt - t| ≤ pace * L / 2 ^ 50 + t / 2 ^ 50 := by
      rw [abs_le]; constructor <;> linarith
    have : pace * L / 2 ^ 50 ≤ 2 * t / 2 ^ 50 := div_le_div_of_nonneg_right hpLt (by norm_num)
    have : 2 * t / 2 ^ 50 + t / 2 ^ 50 ≤ 1 / 2 ^ 48 * t := by
      have : 2 * t / 2 ^ 50 + t / 2 ^ 50 = (3 / 4) * (1 / 2 ^ 48 * t) := by ring
      rw [this]; have : 0 ≤ 1 / 2 ^ 48 * t := by positivity
      linarith
    linarith
  have hIt := legInput_bounds sp o2 he helium A₁ A₂ t hsp0 hhe hsum ho0 ho1 htp hA₁.1 hA₂.1 hin₁ hin₂
  have hne : A₁ ≠ A₂ := by
    intro h
    have : S = 0 := by simp only [S]; rw [h, sub_self, abs_zero]
    have : (0 : ℝ) < 1 / 2 ^ 16 := by positivity
    linarith
  have hres := realLeg_rescale sp o2 he helium A₁ A₂ t R c (1 / 2 ^ 48) k hsp0 hhe hsum ho0 ho1 hk
    htp hA₁.1 hA₂.1 hne hc (by positivity) (by norm_num) hcd
    (by rw [abs_of_nonneg hR0]; exact hR1)
    (fun s hs => by have := hIt s hs; rw [abs_of_nonneg this.1]; exact this.2)
  have hJeq : (fun s => legInput sp o2 he helium A₁ A₂ t (s / c)) = legInput sp o2 he helium A₁ A₂ tt := by
    funext s; simp only [legInput, c]; congr 1; field_simp
  have hct : c * t = tt := by simp only [c]; field_simp
  rw [hJeq, hct] at hres
  have hrange' := tensionRun_bounds R (legInput sp o2 he helium A₁ A₂ t) k t 0 (37 / 5) hk htp.le
    (by
      have := realLoopAt_continuous sp o2 he helium (by linarith) hhe hsum ho0 ho1
      exact this.comp (by fun_prop)) ⟨hR0, hR1⟩ hIt
  rw [hfold]
  refine ⟨hv (by simp), ?_, hrange'.1, hrange'.2⟩
  have := abs_sub_le (fpLoopChain rnd exp2c vapour h helium sp o2 he pace a₁ (F ++ [a₂]) C)
    (tensionRun R (legInput sp o2 he helium A₁ A₂ tt) k tt)
    (tensionRun R (legInput sp o2 he helium A₁ A₂ t) k t)
  have : 30 * (37 / 5) * (1 / 2 ^ 48 : ℝ) ≤ 1 / 2 ^ 40 := by norm_num
  linarith

end DecoSpec
