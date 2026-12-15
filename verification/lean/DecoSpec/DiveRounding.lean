import DecoSpec.ReferenceRounding

/-! A whole dive of constant-depth segments under binary64 rounding.

The model is updated segment by segment: each segment computes ambient
pressure from depth, the inspired inert pressures from the gas, and runs the
rounded Haldane kernel on every compartment. After the last segment the GF
reference is refreshed and the ceiling is computed, all in f64.

* `fpInspired_error`: the rounded inspired pressure is within `2^-41` bar of
  `fraction · (surface + depth/mpb - 0.0627)`, including the error in the
  binary64 value of 0.0627.
* `haldane_close`: a Haldane update never amplifies a difference. Its result is
  a weighted average of the starting tension and the inspired pressure, so it
  moves by at most the larger of how far they moved.
* `tension_error_accumulates`: so after `N` segments the computed tension is
  within `εA + N εl` of the real one, where `εA` bounds the inspired-pressure
  error and `εl` the rounding added by one update.
* `fpDive_ceiling`: with `εA = 2^-41` and `εl = 1/(4·10^12)`, at the ceiling
  the model reports after `N ≤ 3·10^6` segments of any length, and at every
  deeper pressure up to 16 bar, the real model on the real tensions is short of
  its allowance by at most `2^-30 + 140 (2^-41 + N/(4·10^12))` bar: under
  `4·10^-8` bar after a thousand segments, two microbar after ten hours
  sampled every second. The GF reference is the one the model refreshes in f64.

The error grows with the number of segments, not their length, because each
rounded update adds its own small error. Taken from Kani, as elsewhere: the
computed tensions stay in `[0, 7.5]` (the `containment_*` harnesses, as each
update lies between its starting tension and inspired pressure) and each
computed decay is at most one. -/
namespace DecoSpec

/-! ### Inspired pressure -/

/-- `Environment::ambient_at` in binary64. -/
noncomputable def fpAmbient (rnd : ℝ → ℝ) (surface depth mpb : ℝ) : ℝ :=
  rnd (surface + rnd (depth / mpb))

/-- `Gas::n2` in binary64. -/
noncomputable def fpNitrogenFraction (rnd : ℝ → ℝ) (o2 he : ℝ) : ℝ := rnd (1 - rnd (o2 + he))

/-- The inspired pressure of one gas, `fraction · (ambient - water vapour)`, in
binary64, with `vapour` the binary64 value of 0.0627. -/
noncomputable def fpInspired (rnd : ℝ → ℝ) (vapour fraction ambient : ℝ) : ℝ :=
  rnd (fraction * rnd (ambient - vapour))

theorem fpAmbient_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (surface depth mpb : ℝ)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2)
    (hd0 : 0 ≤ depth / mpb) (hd1 : depth / mpb ≤ 14) :
    |fpAmbient rnd surface depth mpb - (surface + depth / mpb)| ≤ 2 / 2 ^ 47 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have r1 := e (depth / mpb) (by rw [abs_le]; constructor <;> linarith)
  have r2 := e (surface + rnd (depth / mpb)) (by
    have := abs_le.mp r1; rw [abs_le]; constructor <;> linarith)
  unfold fpAmbient
  have hid : rnd (surface + rnd (depth / mpb)) - (surface + depth / mpb) =
      (rnd (surface + rnd (depth / mpb)) - (surface + rnd (depth / mpb))) +
        (rnd (depth / mpb) - depth / mpb) := by ring
  rw [hid]
  have := abs_add_le (rnd (surface + rnd (depth / mpb)) - (surface + rnd (depth / mpb)))
    (rnd (depth / mpb) - depth / mpb)
  linarith

theorem fpNitrogenFraction_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (o2 he : ℝ)
    (ho : 0 ≤ o2) (hh : 0 ≤ he) (hsum : o2 + he ≤ 1) :
    0 ≤ fpNitrogenFraction rnd o2 he ∧
      |fpNitrogenFraction rnd o2 he - (1 - o2 - he)| ≤ 2 / 2 ^ 47 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have hs : |o2 + he| ≤ 64 := by rw [abs_le]; constructor <;> linarith
  have r1 := e (o2 + he) hs
  have hle1 : rnd (o2 + he) ≤ 1 :=
    nearest_le_of_representable _ _ _ binary64Value_one hsum (hr _ (hdom _ hs))
  have hd : |1 - rnd (o2 + he)| ≤ 64 := by
    have := abs_le.mp r1; rw [abs_le]; constructor <;> linarith
  have r2 := e (1 - rnd (o2 + he)) hd
  refine ⟨nearest_ge_of_representable _ _ _ binary64Value_zero (by linarith) (hr _ (hdom _ hd)), ?_⟩
  unfold fpNitrogenFraction
  have hid : rnd (1 - rnd (o2 + he)) - (1 - o2 - he) =
      (rnd (1 - rnd (o2 + he)) - (1 - rnd (o2 + he))) - (rnd (o2 + he) - (o2 + he)) := by ring
  rw [hid]
  have := abs_sub (rnd (1 - rnd (o2 + he)) - (1 - rnd (o2 + he))) (rnd (o2 + he) - (o2 + he))
  linarith

/-- The rounded inspired pressure is within `2^-41` bar of the real one, and
never negative. -/
theorem fpInspired_error (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour fc fr ac ar : ℝ) (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56)
    (hfc0 : 0 ≤ fc) (hf : |fc - fr| ≤ 2 / 2 ^ 47) (hfr1 : fr ≤ 1)
    (ha : |ac - ar| ≤ 2 / 2 ^ 47) (har0 : 1 / 2 ≤ ar) (har1 : ar ≤ 16) :
    0 ≤ fpInspired rnd vapour fc ac ∧
      |fpInspired rnd vapour fc ac - fr * (ar - 627 / 10000)| ≤ 1 / 2 ^ 41 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have hva := abs_le.mp hvap
  have haa := abs_le.mp ha
  have hbd : |ac - vapour| ≤ 64 := by rw [abs_le]; constructor <;> linarith
  have r1 := e (ac - vapour) hbd
  set B := rnd (ac - vapour)
  have hB0 : 0 ≤ B := nearest_ge_of_representable _ _ _ binary64Value_zero (by linarith)
    (hr _ (hdom _ hbd))
  set Br := ar - 627 / 10000
  have hBr0 : 0 ≤ Br := by simp only [Br]; linarith
  have hBr1 : Br ≤ 16 := by simp only [Br]; linarith
  have hB : |B - Br| ≤ 4 / 2 ^ 47 := by
    have hid : B - Br = (B - (ac - vapour)) + (ac - ar) - (vapour - 627 / 10000) := by
      simp only [Br]; ring
    rw [hid]
    have := abs_sub ((B - (ac - vapour)) + (ac - ar)) (vapour - 627 / 10000)
    have := abs_add_le (B - (ac - vapour)) (ac - ar)
    have : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 := by norm_num
    linarith
  have hfc1 : fc ≤ 2 := by linarith [(abs_le.mp hf).2, show (2 : ℝ) / 2 ^ 47 ≤ 1 by norm_num]
  have hBb : B ≤ 17 := by linarith [(abs_le.mp hB).2, show (4 : ℝ) / 2 ^ 47 ≤ 1 by norm_num]
  have hprod : |fc * B| ≤ 64 := by
    rw [abs_of_nonneg (mul_nonneg hfc0 hB0)]; nlinarith
  have r2 := e (fc * B) hprod
  refine ⟨nearest_ge_of_representable _ _ _ binary64Value_zero (mul_nonneg hfc0 hB0)
    (hr _ (hdom _ hprod)), ?_⟩
  unfold fpInspired
  have hid : rnd (fc * B) - fr * Br = (rnd (fc * B) - fc * B) + fc * (B - Br) + (fc - fr) * Br := by
    ring
  rw [hid]
  have h1 : |fc * (B - Br)| ≤ 2 * (4 / 2 ^ 47) := by
    rw [abs_mul, abs_of_nonneg hfc0]; exact mul_le_mul hfc1 hB (abs_nonneg _) (by norm_num)
  have h2 : |(fc - fr) * Br| ≤ 2 / 2 ^ 47 * 16 := by
    rw [abs_mul, abs_of_nonneg hBr0]; exact mul_le_mul hf hBr1 hBr0 (by positivity)
  have := abs_add_le ((rnd (fc * B) - fc * B) + fc * (B - Br)) ((fc - fr) * Br)
  have := abs_add_le (rnd (fc * B) - fc * B) (fc * (B - Br))
  have : (1 : ℝ) / 2 ^ 47 + 2 * (4 / 2 ^ 47) + 2 / 2 ^ 47 * 16 ≤ 1 / 2 ^ 41 := by norm_num
  linarith

/-! ### Errors over many segments -/

/-- A Haldane update moves by at most the larger of how far its starting
tension and its inspired pressure moved. -/
theorem haldane_close (x y A B k t : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    |haldane x A k t - haldane y B k t| ≤ max |x - y| |A - B| := by
  obtain ⟨hD0, hD1⟩ := decay_range k t hk ht
  set D := Real.exp (-k * t)
  unfold haldane
  rw [show A + (x - A) * D - (B + (y - B) * D) = D * (x - y) + (1 - D) * (A - B) by ring]
  have h1 : |D * (x - y)| ≤ D * max |x - y| |A - B| := by
    rw [abs_mul, abs_of_pos hD0]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hD0.le
  have h2 : |(1 - D) * (A - B)| ≤ (1 - D) * max |x - y| |A - B| := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have := abs_add_le (D * (x - y)) ((1 - D) * (A - B))
  nlinarith

/-- After `n` segments the computed tension is within `εA + n εl` of the real
one, when each update adds at most `εl` of rounding and each inspired pressure
is off by at most `εA`. -/
theorem tension_error_accumulates (C R Ac Ar t : ℕ → ℝ) (k εA εl : ℝ) (N : ℕ)
    (hk : 0 ≤ k) (ht : ∀ j < N, 0 ≤ t j) (hεA : 0 ≤ εA) (hεl : 0 ≤ εl) (h0 : C 0 = R 0)
    (hR : ∀ j < N, R (j + 1) = haldane (R j) (Ar j) k (t j))
    (hC : ∀ j < N, |C (j + 1) - haldane (C j) (Ac j) k (t j)| ≤ εl)
    (hA : ∀ j < N, |Ac j - Ar j| ≤ εA) :
    ∀ n ≤ N, |C n - R n| ≤ εA + n * εl := by
  intro n hn
  induction n with
  | zero => simp [h0, hεA]
  | succ n ih =>
    have hlt : n < N := by omega
    have he := ih (by omega)
    have hclose := haldane_close (C n) (R n) (Ac n) (Ar n) k (t n) hk (ht n hlt)
    have hmax : max |C n - R n| |Ac n - Ar n| ≤ εA + n * εl :=
      max_le he ((hA n hlt).trans (by
        have : (0 : ℝ) ≤ n * εl := by positivity
        linarith))
    rw [hR n hlt]
    have := abs_sub_le (C (n + 1)) (haldane (C n) (Ac n) k (t n)) (haldane (R n) (Ar n) k (t n))
    have := hC n hlt
    push_cast
    linarith

/-- Real tensions stay between the starting tension and the inspired pressures. -/
theorem haldane_steps_bounded (R Ar t : ℕ → ℝ) (k lo hi : ℝ) (N : ℕ) (hk : 0 ≤ k)
    (ht : ∀ j < N, 0 ≤ t j) (h0 : lo ≤ R 0 ∧ R 0 ≤ hi)
    (hA : ∀ j < N, lo ≤ Ar j ∧ Ar j ≤ hi)
    (hR : ∀ j < N, R (j + 1) = haldane (R j) (Ar j) k (t j)) :
    ∀ n ≤ N, lo ≤ R n ∧ R n ≤ hi := by
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hlt : n < N := by omega
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := hA n hlt
    have hc := haldane_containment (R n) (Ar n) k (t n) hk (ht n hlt)
    rw [hR n hlt]
    exact ⟨le_trans (le_min h1 h3) hc.1, le_trans hc.2 (max_le h2 h4)⟩

/-! ### The whole dive -/

-- 2^-1074 is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- A computed decay is within `2^-47 + 2^-1074` of a real one in `(0, 1]`. -/
theorem exp2Output_decay_bounds (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (t h arg d : ℝ) (ht0 : 0 ≤ t) (hh : 1 ≤ h)
    (hdv : Binary64Nearest (-t / h) arg) (hex : Exp2Output rnd arg d) :
    |d| ≤ 101 / 100 ∧ |1 - d| ≤ 101 / 100 := by
  have hr31 : RoundsNearestOn rnd 31 := fun x hx => hr x (hx.trans (by norm_num))
  have hx := binary64_nearest_nonpositive _ _ (haldane_argument_nonpos t h ht0 (by linarith)) hdv
  have hacc := abs_le.mp (exp2Output_accuracy rnd hr31 arg d hdv.1 hx hex)
  have hE0 := Real.exp_pos (arg * Real.log 2)
  have hE1 : Real.exp (arg * Real.log 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx (Real.log_nonneg (by norm_num)))
  have hq : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 200 := by
    calc (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-8 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 1 / 200 := by norm_num
  have : (1 : ℝ) / 2 ^ 47 ≤ 1 / 200 := by norm_num
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- A dive of `N ≤ 3·10^6` constant-depth segments, then a ceiling, all in
binary64. At the ceiling the model reports for compartment `i`, and at every
deeper pressure up to 16 bar, the real model on the real tensions falls short
of its allowance by at most `2^-30 + 140 (2^-41 + N/(4·10^12))` bar. The GF
reference is the one the model refreshes in f64 from its computed state. -/
theorem fpDive_ceiling (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (low high surface mpb vapour aN aHe bN bHe hN hHe : ℝ) (N : ℕ)
    (t depth o2 he argN dN argHe dHe : ℕ → ℝ) (AcN AcH ArN ArH nC hC nR hR : ℕ → ℝ)
    -- Model settings and coefficients.
    (hl0 : 0 ≤ low) (hlh : low ≤ high) (hh1 : high ≤ 1)
    (haN : 1 / 5 ≤ aN ∧ aN ≤ 9 / 5) (haHe : 1 / 5 ≤ aHe ∧ aHe ≤ 9 / 5)
    (hbN : 21 / 50 ≤ bN ∧ bN ≤ 49 / 50) (hbHe : 21 / 50 ≤ bHe ∧ bHe ≤ 49 / 50)
    (hda : |aHe - aN| ≤ 1 / 2) (hdb : |bHe - bN| ≤ 1 / 10)
    (hhN : 1 ≤ hN) (hhHe : 1 ≤ hHe)
    (hs : Binary64Value surface) (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56)
    -- The segments: depth, gas and duration, with real inspired pressures of
    -- at most 7.4 bar per gas.
    (hN9 : N ≤ 3 * 10 ^ 6)
    (ht : ∀ j < N, 0 ≤ t j ∧ t j ≤ binary64Max)
    (hdepth : ∀ j < N, 0 ≤ depth j / mpb ∧ depth j / mpb ≤ 14)
    (hgas : ∀ j < N, 0 ≤ o2 j ∧ 0 ≤ he j ∧ o2 j + he j ≤ 1)
    (hArN : ∀ j < N, ArN j = (1 - o2 j - he j) * (surface + depth j / mpb - 627 / 10000))
    (hArH : ∀ j < N, ArH j = he j * (surface + depth j / mpb - 627 / 10000))
    (hArb : ∀ j < N, ArN j ≤ 37 / 5 ∧ ArH j ≤ 37 / 5)
    (hAcN : ∀ j < N, AcN j = fpInspired rnd vapour (fpNitrogenFraction rnd (o2 j) (he j))
      (fpAmbient rnd surface (depth j) mpb))
    (hAcH : ∀ j < N, AcH j = fpInspired rnd vapour (he j) (fpAmbient rnd surface (depth j) mpb))
    -- The updates: computed and real, from the same stored state.
    (h0N : nC 0 = nR 0) (h0H : hC 0 = hR 0)
    (hv0N : Binary64Value (nC 0)) (hv0H : Binary64Value (hC 0))
    (hstepN : ∀ j < N, nC (j + 1) = binary64Interpolation rnd (nC j) (AcN j) (dN j))
    (hstepH : ∀ j < N, hC (j + 1) = binary64Interpolation rnd (hC j) (AcH j) (dHe j))
    (hrealN : ∀ j < N, nR (j + 1) = haldane (nR j) (ArN j) (decayRate hN) (t j))
    (hrealH : ∀ j < N, hR (j + 1) = haldane (hR j) (ArH j) (decayRate hHe) (t j))
    (hdivN : ∀ j < N, Binary64Nearest (-t j / hN) (argN j))
    (hexpN : ∀ j < N, Exp2Output rnd (argN j) (dN j))
    (hdivH : ∀ j < N, Binary64Nearest (-t j / hHe) (argHe j))
    (hexpH : ∀ j < N, Exp2Output rnd (argHe j) (dHe j))
    -- From Kani: decays at most one, computed tensions in range.
    (hdN : ∀ j < N, dN j ≤ 1) (hdH : ∀ j < N, dHe j ≤ 1)
    (hCN : ∀ j ≤ N, 0 ≤ nC j ∧ nC j ≤ 15 / 2) (hCH : ∀ j ≤ N, 0 ≤ hC j ∧ hC j ≤ 15 / 2)
    -- The compartment has breathed air: its real total is at least a quarter bar.
    (hτ : 1 / 4 ≤ nR N + hR N)
    -- The reference, refreshed in f64 from the computed state of all compartments.
    {m : ℕ} (i : Fin m) (Tm am bm : Fin m → ℝ) (owes : Bool) (previous : Option ℝ)
    (hTi : Tm i = rnd (nC N + hC N)) (hai : am i = fpBlend rnd (nC N) (hC N) aN aHe)
    (hbi : bm i = fpBlend rnd (nC N) (hC N) bN bHe)
    (hTm : ∀ j, 0 ≤ Tm j ∧ Tm j ≤ 16) (ham : ∀ j, 0 ≤ am j ∧ am j ≤ 2)
    (hbm : ∀ j, 2 / 5 ≤ bm j ∧ bm j ≤ 1)
    (hfirst : Binary64Value (effectiveReference surface
        (fpRefreshReference rnd low surface Tm am bm owes previous)) ∧
      0 ≤ effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous) ∧
      effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous) ≤ 16) :
    let first := effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous)
    let c := fpCompartmentCeiling rnd low high first surface (fpBlend rnd (nC N) (hC N) aN aHe)
      (fpBlend rnd (nC N) (hC N) bN bHe) (rnd (nC N + hC N))
    ∀ p, c ≤ p → p ≤ 16 →
      nR N + hR N - (1 / 2 ^ 30 + 140 * (1 / 2 ^ 41 + N / (4 * 10 ^ 12))) ≤
        slidingAllowed low high first surface (blendedCoefficient (nR N) (hR N) aN aHe)
          (blendedCoefficient (nR N) (hR N) bN bHe) p := by
  intro first c p hcp hp16
  obtain ⟨hfv, hf0, hf1⟩ := hfirst
  -- Inspired pressures: computed within `2^-41` of real, in `[0, 7.5]`.
  have hamb : ∀ j < N, |fpAmbient rnd surface (depth j) mpb - (surface + depth j / mpb)| ≤
      2 / 2 ^ 47 := fun j hj =>
    fpAmbient_error rnd hr surface (depth j) mpb hs0 hs1 (hdepth j hj).1 (hdepth j hj).2
  have hinN : ∀ j < N, 0 ≤ AcN j ∧ |AcN j - ArN j| ≤ 1 / 2 ^ 41 := by
    intro j hj
    obtain ⟨hf0', hferr⟩ := fpNitrogenFraction_error rnd hr (o2 j) (he j) (hgas j hj).1
      (hgas j hj).2.1 (hgas j hj).2.2
    rw [hAcN j hj, hArN j hj]
    have := fpInspired_error rnd hr vapour _ (1 - o2 j - he j) _ (surface + depth j / mpb)
      hvap hf0' hferr (by linarith [(hgas j hj).1, (hgas j hj).2.1]) (hamb j hj)
      (by linarith [(hdepth j hj).1]) (by linarith [(hdepth j hj).2])
    rw [show (1 - o2 j - he j) * (surface + depth j / mpb - 627 / 10000) =
      (1 - o2 j - he j) * ((surface + depth j / mpb) - 627 / 10000) by ring]
    exact this
  have hinH : ∀ j < N, 0 ≤ AcH j ∧ |AcH j - ArH j| ≤ 1 / 2 ^ 41 := by
    intro j hj
    rw [hAcH j hj, hArH j hj]
    exact fpInspired_error rnd hr vapour (he j) (he j) _ (surface + depth j / mpb) hvap
      (hgas j hj).2.1 (by rw [sub_self, abs_zero]; positivity)
      (by linarith [(hgas j hj).1, (hgas j hj).2.2]) (hamb j hj)
      (by linarith [(hdepth j hj).1]) (by linarith [(hdepth j hj).2])
  have hsmall : (1 : ℝ) / 2 ^ 41 ≤ 1 / 10 := by norm_num
  -- Real inspired pressures are nonnegative.
  have hArN0 : ∀ j < N, 0 ≤ ArN j := fun j hj => by
    rw [hArN j hj]
    exact mul_nonneg (by linarith [(hgas j hj).2.2]) (by linarith [(hdepth j hj).1])
  have hArH0 : ∀ j < N, 0 ≤ ArH j := fun j hj => by
    rw [hArH j hj]; exact mul_nonneg (hgas j hj).2.1 (by linarith [(hdepth j hj).1])
  -- One update adds at most `1/(4·10^12)` of rounding.
  have hlocN : ∀ j < N, |nC (j + 1) - haldane (nC j) (AcN j) (decayRate hN) (t j)| ≤
      1 / (4 * 10 ^ 12) := by
    intro j hj
    rw [hstepN j hj]
    exact binary64_haldane_update_close rnd hr (nC j) (AcN j) (t j) hN (argN j) (dN j)
      (hCN j hj.le).1 (hCN j hj.le).2 (hinN j hj).1
      (by linarith [(abs_le.mp (hinN j hj).2).2, (hArb j hj).1])
      (ht j hj).1 (ht j hj).2 hhN (hdivN j hj) (hexpN j hj) (hdN j hj)
  have hlocH : ∀ j < N, |hC (j + 1) - haldane (hC j) (AcH j) (decayRate hHe) (t j)| ≤
      1 / (4 * 10 ^ 12) := by
    intro j hj
    rw [hstepH j hj]
    exact binary64_haldane_update_close rnd hr (hC j) (AcH j) (t j) hHe (argHe j) (dHe j)
      (hCH j hj.le).1 (hCH j hj.le).2 (hinH j hj).1
      (by linarith [(abs_le.mp (hinH j hj).2).2, (hArb j hj).2])
      (ht j hj).1 (ht j hj).2 hhHe (hdivH j hj) (hexpH j hj) (hdH j hj)
  -- So the errors accumulate at most linearly.
  have hkN : 0 ≤ decayRate hN := (decayRate_positive hN (by linarith)).le
  have hkH : 0 ≤ decayRate hHe := (decayRate_positive hHe (by linarith)).le
  have heN := tension_error_accumulates nC nR AcN ArN t (decayRate hN) (1 / 2 ^ 41)
    (1 / (4 * 10 ^ 12)) N
    hkN (fun j hj => (ht j hj).1) (by positivity) (by positivity) h0N hrealN hlocN
    (fun j hj => (hinN j hj).2) N le_rfl
  have heH := tension_error_accumulates hC hR AcH ArH t (decayRate hHe) (1 / 2 ^ 41)
    (1 / (4 * 10 ^ 12)) N
    hkH (fun j hj => (ht j hj).1) (by positivity) (by positivity) h0H hrealH hlocH
    (fun j hj => (hinH j hj).2) N le_rfl
  -- Real tensions stay in `[0, 7.5]`.
  have hbN' := haldane_steps_bounded nR ArN t (decayRate hN) 0 (15 / 2) N hkN
    (fun j hj => (ht j hj).1) (by rw [← h0N]; exact hCN 0 (Nat.zero_le _))
    (fun j hj => ⟨hArN0 j hj, by linarith [(hArb j hj).1]⟩) hrealN N le_rfl
  have hbH' := haldane_steps_bounded hR ArH t (decayRate hHe) 0 (15 / 2) N hkH
    (fun j hj => (ht j hj).1) (by rw [← h0H]; exact hCH 0 (Nat.zero_le _))
    (fun j hj => ⟨hArH0 j hj, by linarith [(hArb j hj).2]⟩) hrealH N le_rfl
  -- The final computed tensions are binary64 values.
  have habs : ∀ x : ℝ, 0 ≤ x → x ≤ 15 / 2 → |x| ≤ 8 := fun x h0 h1 => by
    rw [abs_of_nonneg h0]; linarith
  have hvN : Binary64Value (nC N) := by
    cases N with
    | zero => exact hv0N
    | succ n =>
      have hj : n < n + 1 := Nat.lt_succ_self n
      obtain ⟨hd1, hd2⟩ := exp2Output_decay_bounds rnd hr (t n) hN (argN n) (dN n) (ht n hj).1 hhN
        (hdivN n hj) (hexpN n hj)
      rw [hstepN n hj]
      exact binary64Interpolation_value rnd hr _ _ _ (habs _ (hCN n hj.le).1 (hCN n hj.le).2)
        (habs _ (hinN n hj).1 (by linarith [(abs_le.mp (hinN n hj).2).2, (hArb n hj).1])) hd1 hd2
  have hvH : Binary64Value (hC N) := by
    cases N with
    | zero => exact hv0H
    | succ n =>
      have hj : n < n + 1 := Nat.lt_succ_self n
      obtain ⟨hd1, hd2⟩ := exp2Output_decay_bounds rnd hr (t n) hHe (argHe n) (dHe n) (ht n hj).1
        hhHe (hdivH n hj) (hexpH n hj)
      rw [hstepH n hj]
      exact binary64Interpolation_value rnd hr _ _ _ (habs _ (hCH n hj.le).1 (hCH n hj.le).2)
        (habs _ (hinH n hj).1 (by linarith [(abs_le.mp (hinH n hj).2).2, (hArb n hj).2])) hd1 hd2
  -- The refreshed reference covers this compartment up to the slack.
  have href : surface < first → rnd (nC N + hC N) - 1 / 2 ^ 31 ≤
      allowedTension (fpBlend rnd (nC N) (hC N) aN aHe) (fpBlend rnd (nC N) (hC N) bN bHe) low first := by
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
  have hδ : (1 : ℝ) / 2 ^ 41 + N / (4 * 10 ^ 12) ≤ 1 / 2 ^ 20 := by
    have : (N : ℝ) ≤ 3 * 10 ^ 6 := by exact_mod_cast hN9
    have : (N : ℝ) / (4 * 10 ^ 12) ≤ 3 * 10 ^ 6 / (4 * 10 ^ 12) :=
      div_le_div_of_nonneg_right this (by norm_num)
    have : (1 : ℝ) / 2 ^ 41 + 3 * 10 ^ 6 / (4 * 10 ^ 12) ≤ 1 / 2 ^ 20 := by norm_num
    linarith
  have hgen := fpCeiling_safe_of_close rnd hr low high first surface aN aHe bN bHe (nR N) (hR N)
    (nC N) (hC N) (1 / 2 ^ 41 + N / (4 * 10 ^ 12)) hl0 hlh hh1 haN haHe hbN hbHe hda hdb hfv hs hs0
    (by linarith) hf0 hf1 hbN'.1 hbH'.1 hτ hvN hvH (hCN N le_rfl).1 (by linarith [(hCN N le_rfl).2])
    (hCH N le_rfl).1 (by linarith [(hCH N le_rfl).2]) (by positivity) hδ
    (heN.trans (le_of_eq (by ring))) (heH.trans (le_of_eq (by ring))) href p hcp hp16
  exact hgen

/-- The bound of `fpDive_ceiling` for a planned dive of at most a thousand
segments: under `4·10^-8` bar. -/
theorem dive_error_budget (N : ℕ) (hN : N ≤ 1000) :
    1 / 2 ^ 30 + 140 * (1 / 2 ^ 41 + (N : ℝ) / (4 * 10 ^ 12)) ≤ 4 / 10 ^ 8 := by
  have : (N : ℝ) ≤ 1000 := by exact_mod_cast hN
  have : (N : ℝ) / (4 * 10 ^ 12) ≤ 1000 / (4 * 10 ^ 12) :=
    div_le_div_of_nonneg_right this (by norm_num)
  have : (1 : ℝ) / 2 ^ 30 + 140 * (1 / 2 ^ 41 + 1000 / (4 * 10 ^ 12)) ≤ 4 / 10 ^ 8 := by norm_num
  linarith

/-- The bound of `fpDive_ceiling` for ten hours sampled every second (36,000
updates): two microbar. -/
theorem dive_error_budget_per_second (N : ℕ) (hN : N ≤ 36000) :
    1 / 2 ^ 30 + 140 * (1 / 2 ^ 41 + (N : ℝ) / (4 * 10 ^ 12)) ≤ 2 / 10 ^ 6 := by
  have : (N : ℝ) ≤ 36000 := by exact_mod_cast hN
  have : (N : ℝ) / (4 * 10 ^ 12) ≤ 36000 / (4 * 10 ^ 12) :=
    div_le_div_of_nonneg_right this (by norm_num)
  have : (1 : ℝ) / 2 ^ 30 + 140 * (1 / 2 ^ 41 + 36000 / (4 * 10 ^ 12)) ≤ 2 / 10 ^ 6 := by
    norm_num
  linarith

end DecoSpec
