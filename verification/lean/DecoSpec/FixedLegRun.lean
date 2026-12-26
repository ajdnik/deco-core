import DecoSpec.FixedLeg

/-! A whole hold or depth change on a rebreather loop, in fixed point:
`hold_loop_unchecked` and `ramp_loop_unchecked` in `src/model.rs`, each against
the real loop over the same time. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- `hold_loop_unchecked` for one gas. -/
def loopHold (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (P ambient : ℤ) (t : ℕ) : ℤ :=
  let drive := loopDrive sp o2 he helium ambient
  fxStep P (inspiredFx (ambient - drive.1) drive.2) (inspiredFx (ambient - drive.1) drive.2) t h

/-- One turn of the loop over the cuts: the tension, the pressure reached and the
milliseconds gone by. -/
def loopCut (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (a₁ a₂ : ℤ) (t : ℕ) (state : ℤ × ℤ × ℕ)
    (cut : ℤ) : ℤ × ℤ × ℕ :=
  if (state.2.1 < cut ∧ cut < a₂) ∨ (cut < state.2.1 ∧ a₂ < cut) then
    let when_ := cutTime a₁ a₂ cut t state.2.2
    let reached := legPressure a₁ a₂ t when_
    (loopPiece sp o2 he helium h state.1 state.2.1 reached (when_ - state.2.2), reached, when_)
  else state

/-- `ramp_loop_unchecked` for one gas. -/
def loopRamp (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (P a₁ a₂ : ℤ) (t : ℕ) : ℤ :=
  if a₁ = a₂ then loopHold sp o2 he helium h P a₁ t
  else
    let cuts := if a₁ < a₂ then [shallowCutFx sp, deepCutFx sp o2]
      else [deepCutFx sp o2, shallowCutFx sp]
    let state := cuts.foldl (loopCut sp o2 he helium h a₁ a₂ t) (P, a₁, 0)
    loopPiece sp o2 he helium h state.1 state.2.1 a₂ (t - state.2.2)

/-- A hold on the loop, against any real inspired pressure within two steps of the
loop's at the computed ambient pressure. -/
theorem loopHold_close (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (a : ℤ) (t : ℕ) (P : ℤ) (y : ℝ)
    (J : ℝ → ℝ)
    (hsp : 0 ≤ sp) (hsp1 : sp ≤ 2 ^ 43) (ho : o2 ≤ 2 ^ 30) (hsum : o2 + he ≤ 2 ^ 31)
    (hh : 0 < h) (hh1 : h ≤ 2 ^ 26) (ht1 : t ≤ 2 ^ 50)
    (ha : 0 ≤ a ∧ a ≤ 17 * 2 ^ 40) (hJc : Continuous J)
    (hJ : ∀ τ ∈ Set.Icc 0 (minutes t), |J τ - realLoopAt ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31)
      ((he : ℝ) / 2 ^ 31) helium ((a : ℝ) / 2 ^ 40)| ≤ 2 / 2 ^ 40)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 16) (hP : |(P : ℝ) / 2 ^ 40 - y| ≤ 1 / 2) :
    |(loopHold sp o2 he helium h P a t : ℝ) / 2 ^ 40 - tensionRun y J (msRate h) (minutes t)| ≤
      max |(P : ℝ) / 2 ^ 40 - y| (1 / 2 ^ 26) + holdBudget t := by
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  obtain ⟨w, σ, hline, hgap⟩ := loopDrive_spec sp o2 he helium a hsp hsp1 ho hsum (by omega)
  obtain ⟨hd0, hd1, hd2⟩ := loopDrive_range sp o2 he helium a hsp hsum
  unfold loopHold
  set drive := loopDrive sp o2 he helium a
  simp only []
  set A := inspiredFx (a - drive.1) drive.2
  have hAr : -(9 * 2 ^ 40) ≤ (A : ℝ) ∧ (A : ℝ) ≤ 17 * 2 ^ 40 + 1 := by
    have hvv : vapourFx = 68939379062 := rfl
    have l1 : (-(9 * 2 ^ 40) + 1 : ℤ) ≤ a - drive.1 - vapourFx := by omega
    have l2 : a - drive.1 - vapourFx ≤ (17 * 2 ^ 40 : ℤ) := by omega
    have l1' : -(9 * 2 ^ 40) + 1 ≤ ((a - drive.1 : ℤ) : ℝ) - vapourFx := by exact_mod_cast l1
    have l2' : ((a - drive.1 : ℤ) : ℝ) - vapourFx ≤ 17 * 2 ^ 40 := by exact_mod_cast l2
    have := inspiredFx_range (a - drive.1) drive.2 hd2 _ _ (by norm_num) (by positivity) l1' l2'
    constructor <;> linarith [this.1, this.2]
  have hAP : |((A - P : ℤ) : ℝ)| ≤ 32 * 2 ^ 40 := by
    have := abs_le.mp hP
    have h1 : -(1 / 2 * 2 ^ 40) ≤ (P : ℝ) := by
      have h := (le_div_iff₀ hu).mp (by linarith [this.1] : -(1 / 2) ≤ (P : ℝ) / 2 ^ 40); linarith
    have h2 : (P : ℝ) ≤ 33 / 2 * 2 ^ 40 := (div_le_iff₀ hu).mp (by linarith [this.2])
    rw [Int.cast_sub, abs_le]; constructor <;> linarith [hAr.1, hAr.2]
  have hover : overrun (shallowCutFx sp) (deepCutFx sp o2) a a = 0 := by
    unfold overrun
    split_ifs with h1 h2
    · exact max_eq_left (by have : (a : ℝ) ≤ shallowCutFx sp := by exact_mod_cast h1
                            linarith)
    · exact max_eq_left (by have : (deepCutFx sp o2 : ℝ) ≤ a := by exact_mod_cast h2
                            linarith)
    · push Not at h1 h2
      have h1' : (shallowCutFx sp : ℝ) < a := by exact_mod_cast h1
      have h2' : (a : ℝ) < deepCutFx sp o2 := by exact_mod_cast h2
      rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
  have haR : (a : ℝ) ≤ 17 * 2 ^ 40 := by exact_mod_cast ha.2
  have e1 := hline a ha.1 ha.2
  have e2 := hgap a haR
  rw [hover, zero_add] at e2
  have hall : ∀ τ ∈ Set.Icc 0 (minutes t), |fxLine A A (minutes t) τ - J τ| ≤ 1 / 2 ^ 26 := by
    intro τ hτ
    have e3 := hJ τ hτ
    rw [abs_sub_comm] at e3
    have : fxLine A A (minutes t) τ = (A : ℝ) / 2 ^ 40 := by simp [fxLine]
    rw [this]
    have t1 := abs_sub_le ((A : ℝ) / 2 ^ 40) (loopLine w σ (a / 2 ^ 40)) (J τ)
    have t2 := abs_sub_le (loopLine w σ (a / 2 ^ 40)) (realLoopAt ((sp : ℝ) / 2 ^ 40)
      ((o2 : ℝ) / 2 ^ 31) ((he : ℝ) / 2 ^ 31) helium ((a : ℝ) / 2 ^ 40)) (J τ)
    have : (1 : ℝ) / 2 ^ 27 + (4 / 2 ^ 40 + 2 / 2 ^ 40) ≤ 1 / 2 ^ 26 := by norm_num
    linarith
  have := fxStep_close_steady P A A t h y _ J ht1 hh hh1 hAP (by simp) hJc hall
  simpa using this

/-- What the walk over the cuts keeps: it stands on the leg's computed line, close
to the real tension, with `passed` cuts behind it or next to it. -/
private structure Walk (sp : ℤ) (o2 : ℕ) (h : ℕ) (a₁ a₂ : ℤ) (t : ℕ) (J : ℝ → ℝ) (y e : ℝ)
    (state : ℤ × ℤ × ℕ) (passed : ℤ → Prop) : Prop where
  time : state.2.2 ≤ t
  place : state.2.1 = legPressure a₁ a₂ t state.2.2
  close : |(state.1 : ℝ) / 2 ^ 40 - tensionRun y J (msRate h) (minutes state.2.2)| ≤ e
  behind : ∀ c, passed c → Between (legPressure a₁ a₂ t state.2.2) c a₂ →
    |c - legPressure a₁ a₂ t state.2.2| ≤ cutSlack a₁ a₂ t

/-- A depth change on the loop against the real one. -/
theorem loopRamp_close (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (a₁ a₂ : ℤ) (t : ℕ) (P : ℤ)
    (y W : ℝ) (J : ℝ → ℝ)
    (hsp : 0 ≤ sp) (hsp1 : sp ≤ 2 ^ 43) (ho : o2 ≤ 2 ^ 30) (hsum : o2 + he ≤ 2 ^ 31)
    (hh : 60000 ≤ h) (hh1 : h ≤ 2 ^ 26) (ht : 0 < t) (ht1 : t ≤ 2 ^ 26)
    (ha₁ : 0 ≤ a₁ ∧ a₁ ≤ 17 * 2 ^ 40) (ha₂ : 0 ≤ a₂ ∧ a₂ ≤ 17 * 2 ^ 40) (hW0 : 0 ≤ W)
    (hW : |((a₂ - a₁ : ℤ) : ℝ)| / 2 ^ 40 ≤ (W + 1) * minutes t) (hJc : Continuous J)
    (hJ : ∀ τ ∈ Set.Icc 0 (minutes t), |J τ - realLoopAt ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31)
      ((he : ℝ) / 2 ^ 31) helium ((a₁ + ((a₂ - a₁ : ℤ) : ℝ) * (τ / minutes t)) / 2 ^ 40)| ≤
        2 / 2 ^ 40)
    (hJr : ∀ τ ∈ Set.Icc 0 (minutes t), 0 ≤ J τ ∧ J τ ≤ 16)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 16)
    (hP : max |(P : ℝ) / 2 ^ 40 - y| (1 / 2 ^ 26) + 3 * pieceBudget W t ≤ 1 / 2) :
    |(loopRamp sp o2 he helium h P a₁ a₂ t : ℝ) / 2 ^ 40 - tensionRun y J (msRate h) (minutes t)| ≤
      max |(P : ℝ) / 2 ^ 40 - y| (1 / 2 ^ 26) + 3 * pieceBudget W t := by
  have hB0 : 0 ≤ pieceBudget W t := by
    have := rampBudget_nonneg t
    unfold pieceBudget; positivity
  have hm1 := le_max_left |(P : ℝ) / 2 ^ 40 - y| (1 / 2 ^ 26)
  have hm2 := le_max_right |(P : ℝ) / 2 ^ 40 - y| (1 / 2 ^ 26)
  set e₀ := max |(P : ℝ) / 2 ^ 40 - y| (1 / 2 ^ 26)
  by_cases heq : a₁ = a₂
  · subst heq
    unfold loopRamp
    rw [ite_eq_left rfl]
    have hh := loopHold_close sp o2 he helium h a₁ t P y J hsp hsp1 ho hsum (by omega) hh1
      (by omega) ha₁ hJc (by simpa using hJ) hy0 hy1 (by linarith)
    have : holdBudget t ≤ pieceBudget W t := by
      have h1 := holdBudget_le_ramp t
      have h2 : 0 ≤ (W + 1) / 2 ^ 28 := by positivity
      unfold pieceBudget; linarith
    exact hh.trans (add_le_add le_rfl (by linarith))
  have hk := msRate_pos h (by omega)
  have hTt : ∀ s ≤ t, minutes s ≤ minutes t := by
    intro s hs; unfold minutes
    have : (s : ℝ) ≤ t := by exact_mod_cast hs
    gcongr
  have hYr : ∀ s ≤ t, 0 ≤ tensionRun y J (msRate h) (minutes s) ∧
      tensionRun y J (msRate h) (minutes s) ≤ 16 := fun s hs =>
    tensionRun_bounds y J (msRate h) (minutes s) 0 16 hk (minutes_nonneg s) hJc ⟨hy0, hy1⟩
      (fun τ hτ => hJr τ ⟨hτ.1, hτ.2.trans (hTt s hs)⟩)
  have hend := legPressure_end a₁ a₂ t (by omega)
  have hd : |((a₂ - a₁ : ℤ) : ℝ)| ≤ 2 ^ 45 := by
    have : |a₂ - a₁| ≤ 2 ^ 45 := by rw [abs_le]; omega
    exact_mod_cast this
  -- One piece from where the walk stands.
  have piece : ∀ (st : ℤ × ℤ × ℕ) (e : ℝ) (passed : ℤ → Prop) (s' : ℕ),
      Walk sp o2 h a₁ a₂ t J y e st passed → e₀ ≤ e → e ≤ 1 / 2 → st.2.2 ≤ s' → s' ≤ t →
      (∀ c, c = shallowCutFx sp ∨ c = deepCutFx sp o2 →
        Between (legPressure a₁ a₂ t st.2.2) c (legPressure a₁ a₂ t s') →
        |c - legPressure a₁ a₂ t st.2.2| ≤ cutSlack a₁ a₂ t ∨
          |c - legPressure a₁ a₂ t s'| ≤ cutSlack a₁ a₂ t) →
      |(loopPiece sp o2 he helium h st.1 st.2.1 (legPressure a₁ a₂ t s') (s' - st.2.2) : ℝ) /
        2 ^ 40 - tensionRun y J (msRate h) (minutes s')| ≤ e + pieceBudget W t := by
    intro st e passed s' hw he0 he1 hs hs' hcuts
    rw [hw.place]
    obtain ⟨r0, r1⟩ := hYr _ hw.time
    have := loopPiece_close sp o2 he helium h a₁ a₂ t st.2.2 s' st.1 y W J hsp hsp1 ho hsum hh hh1 ht
      ht1 hs hs' ha₁ ha₂ hW0 hW hJc hJ (hcuts _ (Or.inl rfl)) (hcuts _ (Or.inr rfl)) r0 r1
      (hw.close.trans he1)
    refine this.trans (add_le_add (max_le hw.close (by linarith)) le_rfl)
  -- One turn, over `c`; the other cut is `c'`, already passed or met later.
  have turn : ∀ (st : ℤ × ℤ × ℕ) (e : ℝ) (passed : ℤ → Prop) (c c' : ℤ),
      Walk sp o2 h a₁ a₂ t J y e st passed → e₀ ≤ e → e ≤ 1 / 2 →
      (c = shallowCutFx sp ∧ c' = deepCutFx sp o2 ∨ c = deepCutFx sp o2 ∧ c' = shallowCutFx sp) →
      (passed c' ∨ (a₁ < a₂ ∧ c ≤ c') ∨ (a₂ < a₁ ∧ c' ≤ c)) →
      Walk sp o2 h a₁ a₂ t J y (e + pieceBudget W t)
        (loopCut sp o2 he helium h a₁ a₂ t st c) (fun x => passed x ∨ x = c) := by
    intro st e passed c c' hw he0 he1 hcc hother
    unfold loopCut
    split_ifs with hahead
    · have hb : Between (legPressure a₁ a₂ t st.2.2) c a₂ := by
        rw [← hw.place]; unfold Between; omega
      obtain ⟨n1, n2, n3⟩ := cutTime_near a₁ a₂ c t st.2.2 ht ht1 hw.time hd hb
      set s' := cutTime a₁ a₂ c t st.2.2
      have mono := legPressure_mono a₁ a₂ t st.2.2 s' n1
      have mono' := legPressure_mono a₁ a₂ t s' t n2
      rw [hend] at mono'
      have n3' := abs_le.mp n3
      refine ⟨n2, rfl, ?_, ?_⟩
      · refine piece st e passed s' hw he0 he1 n1 n2 (fun x hx hbx => ?_)
        have hxc : x = c ∨ x = c' := by rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> tauto
        rcases hxc with rfl | rfl
        · exact Or.inr n3
        · rcases hother with hp | ho' | ho'
          · refine Or.inl (hw.behind x hp ?_)
            unfold Between at hbx ⊢; omega
          · right; rw [abs_le]; unfold Between at hbx; omega
          · right; rw [abs_le]; unfold Between at hbx; omega
      · rintro x (hp | rfl) hbx
        · have := fun hb => abs_le.mp (hw.behind x hp hb)
          simp only [] at hbx ⊢
          have hb' : Between (legPressure a₁ a₂ t st.2.2) x a₂ := by unfold Between at hbx ⊢; omega
          have := this hb'
          rw [abs_le]; unfold Between at hbx; omega
        · exact n3
    · refine ⟨hw.time, hw.place, hw.close.trans (by linarith), ?_⟩
      rintro x (hp | rfl) hbx
      · exact hw.behind x hp hbx
      · exfalso; apply hahead; rw [hw.place]; unfold Between at hbx; omega
  have start : Walk sp o2 h a₁ a₂ t J y e₀ (P, a₁, 0) (fun _ => False) := by
    refine ⟨Nat.zero_le _, (legPressure_start a₁ a₂ t ht (by omega)).symm, ?_, fun _ hf => hf.elim⟩
    have : minutes 0 = 0 := by simp [minutes]
    simp only [this, tensionRun_zero]; exact hm1
  have hord := cuts_ordered sp o2 hsp (by omega) (by omega)
  have finish : ∀ c c' : ℤ,
      (c = shallowCutFx sp ∧ c' = deepCutFx sp o2 ∨ c = deepCutFx sp o2 ∧ c' = shallowCutFx sp) →
      ((a₁ < a₂ ∧ c ≤ c') ∨ (a₂ < a₁ ∧ c' ≤ c)) →
      let st := [c, c'].foldl (loopCut sp o2 he helium h a₁ a₂ t) (P, a₁, 0)
      |(loopPiece sp o2 he helium h st.1 st.2.1 a₂ (t - st.2.2) : ℝ) / 2 ^ 40 -
        tensionRun y J (msRate h) (minutes t)| ≤ e₀ + 3 * pieceBudget W t := by
    intro c c' hcc hord'
    have w1 := turn _ e₀ _ c c' start le_rfl (by linarith) hcc (Or.inr hord')
    have w2 := turn _ _ _ c' c w1 (by linarith) (by linarith) (by tauto) (Or.inl (Or.inr rfl))
    simp only [List.foldl_cons, List.foldl_nil]
    set st := loopCut sp o2 he helium h a₁ a₂ t (loopCut sp o2 he helium h a₁ a₂ t (P, a₁, 0) c) c'
    have w3 := piece st _ _ t w2 (by linarith) (by linarith) w2.time le_rfl (fun x hx hbx => by
      rw [hend] at hbx
      refine Or.inl (w2.behind x ?_ hbx)
      rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> tauto)
    rw [hend] at w3
    linarith
  unfold loopRamp
  rw [ite_eq_right heq]
  by_cases hlt : a₁ < a₂
  · simp only [hlt, ite_true]
    exact finish _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨hlt, hord⟩)
  · simp only [hlt, ite_false]
    exact finish _ _ (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨by omega, hord⟩)

end DecoSpec
