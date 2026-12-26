import DecoSpec.FixedCeiling
import DecoSpec.FixedDive

/-! From a dive to the reported ceiling, all in fixed point.

`ceiling_safe_of_close` starts from computed tensions within `δ` of the real
ones. At the pressure the model reports, and at every deeper one up to 16 bar,
the real allowance for the real tensions falls short of them by at most
`2^-23 + 140 δ` bar. `dive_ceiling` supplies `δ` from a list of segments. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- One gas's coefficients in one compartment as the code stores them, against
the published figures: `a` in steps of `2^-40` bar, `b` in steps of `2^-31`. -/
structure Coefficients (A : ℤ) (B : ℕ) (a b : ℝ) : Prop where
  a_close : |(A : ℝ) / 2 ^ 40 - a| ≤ 1 / 2 ^ 40
  b_close : |(B : ℝ) / 2 ^ 31 - b| ≤ 1 / 2 ^ 31
  a_low : 1 / 5 ≤ a
  a_high : a ≤ 9 / 5
  b_low : 21 / 50 ≤ b
  b_high : b ≤ 49 / 50

/-- The computed blend of stored coefficients against the real blend of the
published ones, for any number of steps `c` to the unit. -/
private theorem blend_close (n he xN xHe : ℤ) (c yN yHe D : ℝ) (hc : 0 < c) (hn : 0 ≤ n)
    (hh : 0 ≤ he) (h1 : |(xN : ℝ) / c - yN| ≤ 1 / c) (h2 : |(xHe : ℝ) / c - yHe| ≤ 1 / c)
    (hD : |yHe - yN| + 2 / c ≤ D) :
    |(blendFx n he xN xHe : ℝ) / c - blendedCoefficient (n / 2 ^ 40) (he / 2 ^ 40) yN yHe| ≤
      D / 2 ^ 30 + 3 / 2 / c := by
  have hnR : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hhR : (0 : ℝ) ≤ he := by exact_mod_cast hh
  have e1 := blendFx_error n he xN xHe hn hh
  have e2 := blendedCoefficient_coeff_close ((n : ℝ) / 2 ^ 40) ((he : ℝ) / 2 ^ 40) _ _ _ _ _
    (by positivity) (by positivity) h1 h2
  rw [blendedCoefficient_scale _ _ _ _ _ _ (by positivity)] at e2
  have e3 : |(blendFx n he xN xHe : ℝ) / c - blendedCoefficient n he xN xHe / c| ≤
      D / 2 ^ 30 + 1 / 2 / c := by
    rw [← sub_div, abs_div, abs_of_pos hc]
    have hd : |((xHe - xN : ℤ) : ℝ)| / c ≤ D := by
      rw [show |((xHe - xN : ℤ) : ℝ)| / c = |((xHe - xN : ℤ) : ℝ) / c| by
        rw [abs_div, abs_of_pos hc], Int.cast_sub, sub_div]
      refine le_trans ?_ hD
      rw [abs_le] at h1 h2 ⊢
      have := neg_abs_le (yHe - yN)
      have := le_abs_self (yHe - yN)
      have e : 2 / c = 1 / c + 1 / c := by ring
      rw [e]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ (|((xHe - xN : ℤ) : ℝ)| / 2 ^ 30 + 1 / 2) / c := div_le_div_of_nonneg_right e1 hc.le
      _ = |((xHe - xN : ℤ) : ℝ)| / c / 2 ^ 30 + 1 / 2 / c := by ring
      _ ≤ _ := by gcongr
  have := abs_sub_le ((blendFx n he xN xHe : ℝ) / c) (blendedCoefficient n he xN xHe / c)
    (blendedCoefficient ((n : ℝ) / 2 ^ 40) ((he : ℝ) / 2 ^ 40) yN yHe)
  have e : 3 / 2 / c = 1 / 2 / c + 1 / c := by ring
  rw [e]; linarith

/-- The ceiling reported from computed tensions is safe for the real ones. -/
theorem ceiling_safe_of_close (low high : ℕ) (reference surface AN AHe nC hC : ℤ) (BN BHe : ℕ)
    (aN aHe bN bHe nR hR δ : ℝ) (hlh : low ≤ high) (hh1 : high ≤ 2 ^ 31)
    (hN : Coefficients AN BN aN bN) (hHe : Coefficients AHe BHe aHe bHe)
    (hda : |aHe - aN| ≤ 1 / 2) (hdb : |bHe - bN| ≤ 1 / 10)
    (hs0 : 0 ≤ surface) (hr0 : 0 ≤ reference)
    -- The stored tensions, as the model validates them.
    (hnC : 0 ≤ nC) (hhC : 0 ≤ hC) (hT1 : nC + hC ≤ 16 * 2 ^ 40)
    -- The real tensions, of a compartment that has breathed air.
    (hnR : 0 ≤ nR) (hhR : 0 ≤ hR) (hτ : 1 / 4 ≤ nR + hR)
    (hδ : δ ≤ 1 / 2 ^ 8) (hn : |(nC : ℝ) / 2 ^ 40 - nR| ≤ δ) (hh : |(hC : ℝ) / 2 ^ 40 - hR| ≤ δ)
    (href : surface < reference → ((nC + hC : ℤ) : ℝ) / 2 ^ 40 - 1 / 2 ^ 26 ≤
      allowedTension ((blendFx nC hC AN AHe : ℝ) / 2 ^ 40)
        (((blendFx nC hC BN BHe).toNat : ℝ) / 2 ^ 31) ((low : ℝ) / 2 ^ 31)
        ((reference : ℝ) / 2 ^ 40)) (p : ℝ)
    (hp : (ceilingFx low high reference surface (nC + hC) (blendFx nC hC AN AHe)
      (blendFx nC hC BN BHe).toNat : ℝ) / 2 ^ 40 ≤ p) (hp16 : p ≤ 16) :
    nR + hR - (1 / 2 ^ 23 + 140 * δ) ≤
      slidingAllowed ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40)
        ((surface : ℝ) / 2 ^ 40) (blendedCoefficient nR hR aN aHe)
        (blendedCoefficient nR hR bN bHe) p := by
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  have h31 : (0 : ℝ) < 2 ^ 31 := by positivity
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hn
  have hnC' : (0 : ℝ) ≤ (nC : ℝ) / 2 ^ 40 := by
    have : (0 : ℝ) ≤ nC := by exact_mod_cast hnC
    positivity
  have hhC' : (0 : ℝ) ≤ (hC : ℝ) / 2 ^ 40 := by
    have : (0 : ℝ) ≤ hC := by exact_mod_cast hhC
    positivity
  have hl0 : (0 : ℝ) ≤ (low : ℝ) / 2 ^ 31 := by positivity
  have hlhR : (low : ℝ) / 2 ^ 31 ≤ (high : ℝ) / 2 ^ 31 := by
    have : (low : ℝ) ≤ high := by exact_mod_cast hlh
    gcongr
  have hh1R : (high : ℝ) / 2 ^ 31 ≤ 1 := by
    rw [div_le_one h31]
    have h := (Nat.cast_le (α := ℝ)).mpr hh1; cast_powers at h; exact h
  -- The computed coefficients.
  have ea := blend_close nC hC AN AHe (2 ^ 40) aN aHe 1 hu hnC hhC hN.a_close hHe.a_close
    (by have : (2 : ℝ) / 2 ^ 40 ≤ 1 / 2 := by norm_num
        linarith)
  have eb := blend_close nC hC BN BHe (2 ^ 31) bN bHe (11 / 100) h31 hnC hhC
    (by simpa using hN.b_close) (by simpa using hHe.b_close)
    (by have : (2 : ℝ) / 2 ^ 31 ≤ 1 / 100 := by norm_num
        linarith)
  have ra := blend_in_range _ _ aN aHe (1 / 5) (9 / 5) hnC' hhC' hN.a_low hN.a_high hHe.a_low
    hHe.a_high
  have rb := blend_in_range _ _ bN bHe (21 / 50) (49 / 50) hnC' hhC' hN.b_low hN.b_high hHe.b_low
    hHe.b_high
  have rbR := blend_in_range nR hR bN bHe (21 / 50) (49 / 50) hnR hhR hN.b_low hN.b_high hHe.b_low
    hHe.b_high
  set aC := blendFx nC hC AN AHe
  set bI := blendFx nC hC BN BHe
  have ta : (1 : ℝ) / 2 ^ 30 + 3 / 2 / 2 ^ 40 ≤ 1 / 100 := by norm_num
  have tb : (11 : ℝ) / 100 / 2 ^ 30 + 3 / 2 / 2 ^ 31 ≤ 1 / 100 := by norm_num
  have hbI0 : (2 : ℝ) / 5 ≤ (bI : ℝ) / 2 ^ 31 := by linarith [(abs_le.mp eb).1, rb.1]
  have hbI1 : (bI : ℝ) / 2 ^ 31 ≤ 1 := by linarith [(abs_le.mp eb).2, rb.2]
  have hbI : 0 ≤ bI := by
    have h1 : (0 : ℝ) < bI := by
      have := (le_div_iff₀ h31).mp hbI0
      have : (0 : ℝ) < 2 / 5 * 2 ^ 31 := by positivity
      linarith
    have : 0 < bI := by exact_mod_cast h1
    exact this.le
  have hbc : (bI.toNat : ℝ) = (bI : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hbI]
  have hbn : bI.toNat ≤ 2 ^ 31 := by
    have h1 := (div_le_iff₀ h31).mp hbI1
    have h2 : bI ≤ 2 ^ 31 := by
      have : (bI : ℝ) ≤ ((2 ^ 31 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have haC : 0 ≤ aC := by
    have h1 : (0 : ℝ) < (aC : ℝ) / 2 ^ 40 := by linarith [(abs_le.mp ea).1, ra.1]
    have h2 : (0 : ℝ) < aC := by
      have := (lt_div_iff₀ hu).mp h1; linarith
    have : 0 < aC := by exact_mod_cast h2
    exact this.le
  have hT0 : 0 ≤ nC + hC := by omega
  -- The search, then every deeper pressure.
  obtain ⟨hc0, hsafe⟩ := ceilingFx_safe low high reference surface (nC + hC) aC bI.toNat hlh hh1 hs0
    hr0 haC (by rw [hbc]; exact hbI0) hbn hT0 hT1
  have hp0 : 0 ≤ p := by
    refine le_trans (div_nonneg ?_ hu.le) hp
    exact_mod_cast hc0
  have hstep : (0 : ℝ) < 1 / 2 ^ 27 := by positivity
  have hdeep := slidingAllowed_upward_closed _ _ _ _ _ _ _ _ p hl0 hlhR hh1R
    (by rw [hbc]; linarith : (0 : ℝ) < (bI.toNat : ℝ) / 2 ^ 31) (by rw [hbc]; exact hbI1)
    (fun hs => by
      have hsi : surface < reference := by
        have := (div_lt_div_iff_of_pos_right hu).mp hs
        exact_mod_cast this
      have := href hsi
      have e : (5 : ℝ) / 2 / 2 ^ 27 = 1 / 2 ^ 26 + 1 / 2 ^ 28 := by norm_num
      have : (0 : ℝ) < 1 / 2 ^ 28 := by positivity
      linarith) (by linarith) hsafe
  rw [hbc] at hdeep
  -- The real blends of the computed and the real tensions are close.
  have hτC : 6 / 25 ≤ (nC : ℝ) / 2 ^ 40 + hC / 2 ^ 40 := by
    have := (abs_le.mp hn).1
    have := (abs_le.mp hh).1
    have : δ ≤ 1 / 200 := hδ.trans (by norm_num)
    linarith
  have ca := blendedCoefficient_close _ _ nR hR aN aHe δ (6 / 25) hnR hhR (by norm_num) hτC
    (by linarith) hn hh
  have cb := blendedCoefficient_close _ _ nR hR bN bHe δ (6 / 25) hnR hhR (by norm_num) hτC
    (by linarith) hn hh
  have ca' : |aHe - aN| * (3 * δ / (6 / 25)) ≤ 1 / 2 * (25 / 2 * δ) := by
    rw [show 3 * δ / (6 / 25) = 25 / 2 * δ by ring]
    exact mul_le_mul hda le_rfl (by positivity) (by norm_num)
  have cb' : |bHe - bN| * (3 * δ / (6 / 25)) ≤ 1 / 10 * (25 / 2 * δ) := by
    rw [show 3 * δ / (6 / 25) = 25 / 2 * δ by ring]
    exact mul_le_mul hdb le_rfl (by positivity) (by norm_num)
  have da := (abs_sub_le _ _ _).trans (add_le_add ea ca)
  have db := (abs_sub_le _ _ _).trans (add_le_add eb cb)
  have hmove := (abs_le.mp (slidingAllowed_coeff_close ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31)
    ((reference : ℝ) / 2 ^ 40) ((surface : ℝ) / 2 ^ 40) ((aC : ℝ) / 2 ^ 40) ((bI : ℝ) / 2 ^ 31)
    (blendedCoefficient nR hR aN aHe) (blendedCoefficient nR hR bN bHe) p hl0 (hlhR.trans hh1R)
    (hl0.trans hlhR) hh1R hp0 hp16 hbI0 (by linarith [rbR.1]))).2
  have hT : nR + hR ≤ ((nC + hC : ℤ) : ℝ) / 2 ^ 40 + 2 * δ := by
    rw [Int.cast_add, add_div]
    linarith [(abs_le.mp hn).1, (abs_le.mp hh).1]
  have hc : (5 : ℝ) / 2 / 2 ^ 27 + (1 / 2 ^ 30 + 3 / 2 / 2 ^ 40) +
    100 * (11 / 100 / 2 ^ 30 + 3 / 2 / 2 ^ 31) ≤ 1 / 2 ^ 23 := by norm_num
  linarith

/-- A refresh leaves a reference that is not negative. -/
theorem refreshFx_nonneg {m : ℕ} (low : ℕ) (surface : ℤ) (tension a : Fin m → ℤ) (b : Fin m → ℕ)
    (owes : Bool) (previous : Option ℤ) (hs : 0 ≤ surface) (hp : ∀ e ∈ previous, 0 ≤ e) :
    0 ≤ (refreshFx low surface tension a b owes previous).getD surface := by
  have hd : surface ≤ deepestFx low surface tension a b :=
    (Finset.le_fold_max _).mpr (Or.inl le_rfl)
  unfold refreshFx
  cases owes with
  | false => simpa using hs
  | true =>
    simp only [ite_true]
    split_ifs with h1
    · cases previous with
      | none => simpa using hs.trans hd
      | some e =>
        simp only
        split_ifs
        · simpa using hs.trans hd
        · simpa using hp e rfl
    · cases previous with
      | none => simpa using hs
      | some e => simpa using hp e rfl

/-- A whole dive, given as a list of segments and run on both inert gases of one
compartment from its stored tensions, then a refresh of the reference over all
compartments, then the ceiling: at the ceiling the model reports, and at every
deeper pressure up to 16 bar, the real model's allowance for the real tensions
falls short of them by at most `2^-23 + 140 δ` bar, for
`δ = e + Σ segmentBudget`. `e` is `2^-39` for an open-circuit dive and `2^-26`
for one with a rebreather loop. -/
theorem dive_ceiling (surface : ℤ) (mpb hN hHe low high : ℕ) (AN AHe : ℤ) (BN BHe : ℕ)
    (aN aHe bN bHe W e : ℝ) (segs : List Segment) (n₀ he₀ : ℤ)
    (hsN : SiteOK surface mpb hN W) (hsHe : SiteOK surface mpb hHe W)
    (hlh : low ≤ high) (hh1 : high ≤ 2 ^ 31)
    (hcN : Coefficients AN BN aN bN) (hcHe : Coefficients AHe BHe aHe bHe)
    (hda : |aHe - aN| ≤ 1 / 2) (hdb : |bHe - bN| ≤ 1 / 10)
    -- The dive.
    (hok : ∀ s ∈ segs, SegmentOK surface mpb W s) (hfloor : ∀ s ∈ segs, segmentFloor s ≤ e)
    (he0 : 0 ≤ e) (hbudget : e + (segs.map (segmentBudget W)).sum ≤ 1 / 2 ^ 8)
    -- The stored tensions at the start and the end, as the model validates them.
    (hn₀ : 0 ≤ n₀) (hh₀ : 0 ≤ he₀) (hT₀ : n₀ + he₀ ≤ 16 * 2 ^ 40)
    (hn₁ : 0 ≤ runDive (segmentFx surface mpb hN false) segs n₀)
    (hh₁ : 0 ≤ runDive (segmentFx surface mpb hHe true) segs he₀)
    (hT₁ : runDive (segmentFx surface mpb hN false) segs n₀ +
      runDive (segmentFx surface mpb hHe true) segs he₀ ≤ 16 * 2 ^ 40)
    -- The compartment has breathed air: its real total is at least a quarter bar.
    (hτ : 1 / 4 ≤ runDive (realStep surface mpb hN false) segs ((n₀ : ℝ) / 2 ^ 40) +
      runDive (realStep surface mpb hHe true) segs ((he₀ : ℝ) / 2 ^ 40))
    -- The reference, refreshed from the state of all compartments, of which this is number `i`.
    {m : ℕ} (i : Fin m) (Tm am : Fin m → ℤ) (bm : Fin m → ℕ) (owes : Bool) (previous : Option ℤ)
    (hprev : ∀ r ∈ previous, 0 ≤ r)
    (hTi : Tm i = runDive (segmentFx surface mpb hN false) segs n₀ +
      runDive (segmentFx surface mpb hHe true) segs he₀)
    (hai : am i = blendFx (runDive (segmentFx surface mpb hN false) segs n₀)
      (runDive (segmentFx surface mpb hHe true) segs he₀) AN AHe)
    (hbi : bm i = (blendFx (runDive (segmentFx surface mpb hN false) segs n₀)
      (runDive (segmentFx surface mpb hHe true) segs he₀) BN BHe).toNat)
    (hai0 : 0 ≤ am i) (hbi0 : (2 : ℝ) / 5 ≤ (bm i : ℝ) / 2 ^ 31) (hbi1 : bm i ≤ 2 ^ 31) :
    let nR := runDive (realStep surface mpb hN false) segs ((n₀ : ℝ) / 2 ^ 40)
    let hR := runDive (realStep surface mpb hHe true) segs ((he₀ : ℝ) / 2 ^ 40)
    let reference := (refreshFx low surface Tm am bm owes previous).getD surface
    ∀ p : ℝ, (ceilingFx low high reference surface (Tm i) (am i) (bm i) : ℝ) / 2 ^ 40 ≤ p →
      p ≤ 16 →
      nR + hR - (1 / 2 ^ 23 + 140 * (e + (segs.map (segmentBudget W)).sum)) ≤
        slidingAllowed ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40)
          ((surface : ℝ) / 2 ^ 40) (blendedCoefficient nR hR aN aHe)
          (blendedCoefficient nR hR bN bHe) p := by
  intro nR hR reference p hp hp16
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  have start : ∀ x : ℤ, 0 ≤ x → x ≤ 16 * 2 ^ 40 →
      (0 : ℝ) ≤ (x : ℝ) / 2 ^ 40 ∧ (x : ℝ) / 2 ^ 40 ≤ 16 := by
    intro x h0 h1
    constructor
    · have : (0 : ℝ) ≤ x := by exact_mod_cast h0
      positivity
    · rw [div_le_iff₀ hu]; exact_mod_cast h1
  have hs0 : 0 ≤ surface := by
    have h1 : (0 : ℝ) < (surface : ℝ) / 2 ^ 40 := by linarith [hsN.surface]
    have h2 := (lt_div_iff₀ hu).mp h1
    rw [zero_mul] at h2
    have : 0 < surface := by exact_mod_cast h2
    exact this.le
  have hhalf : (1 : ℝ) / 2 ^ 8 ≤ 1 / 2 := by norm_num
  obtain ⟨n1, n2⟩ := start n₀ hn₀ (by omega)
  obtain ⟨h1, h2⟩ := start he₀ hh₀ (by omega)
  obtain ⟨rn, rn0, -⟩ := run_close surface mpb hN W false hsN segs n₀ _ e hok hfloor n1 n2
    (by simpa using he0) (hbudget.trans hhalf)
  obtain ⟨rh, rh0, -⟩ := run_close surface mpb hHe W true hsHe segs he₀ _ e hok hfloor h1 h2
    (by simpa using he0) (hbudget.trans hhalf)
  have hr0 := refreshFx_nonneg low surface Tm am bm owes previous hs0 hprev
  have href := refreshFx_covers low surface Tm am bm owes previous i (hlh.trans hh1)
    (by rw [hTi]; omega) (by rw [hTi]; exact hT₁) hai0 hbi0 hbi1
  rw [hTi, hai, hbi] at hp href
  exact ceiling_safe_of_close low high _ surface AN AHe _ _ BN BHe aN aHe bN bHe nR hR _ hlh hh1
    hcN hcHe hda hdb hs0 hr0 hn₁ hh₁ hT₁ rn0 rh0 hτ hbudget rn rh href p hp hp16

end DecoSpec
