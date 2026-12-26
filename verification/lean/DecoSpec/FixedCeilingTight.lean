import DecoSpec.FixedCeiling

/-! The other side of the fixed-point ceiling: it is not needlessly deep.

`ceilingFx_safe` says the reported pressure is safe. `ceilingFx_tight` says that
any pressure the real model allows with `17 / 2^27` bar to spare is at most one
search step shallower than the one reported. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- The share of the span still to rise loses at most three parts in `2^32`. -/
private theorem along_ge (r s p : ℕ) (hr : r < 2 ^ 32) (hp : s < p) (hpr : p < r) :
    ((r - p : ℕ) : ℝ) / (r - s : ℕ) - 3 / 2 ^ 32 ≤
      (timesFx ((r - p) * 2 ^ (32 - Nat.size (max (r - s) 1)))
        (min (2 ^ 63 / (max (r - s) 1 * 2 ^ (32 - Nat.size (max (r - s) 1)))) (2 ^ 32 - 1)) : ℝ) /
          2 ^ 32 := by
  have hmax : max (r - s) 1 = r - s := max_eq_left (by omega)
  rw [hmax]
  set span := r - s
  have hspan : 0 < span := by omega
  have hsize : Nat.size span ≤ 32 := Nat.size_le.mpr (by omega)
  have hsize0 : 0 < Nat.size span := Nat.size_pos.mpr hspan
  set shift := 32 - Nat.size span
  have hup : span * 2 ^ shift < 2 ^ 32 := by
    calc span * 2 ^ shift < 2 ^ Nat.size span * 2 ^ shift :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self span) (Nat.two_pow_pos _)
      _ = 2 ^ 32 := by rw [← pow_add]; congr 1; omega
  have hlo : 2 ^ 31 ≤ span * 2 ^ shift := by
    have h1 : 2 ^ (Nat.size span - 1) ≤ span := Nat.lt_size.mp (by omega)
    calc 2 ^ 31 = 2 ^ (Nat.size span - 1) * 2 ^ shift := by rw [← pow_add]; congr 1; omega
      _ ≤ span * 2 ^ shift := Nat.mul_le_mul_right _ h1
  have hX : 0 < span * 2 ^ shift := by omega
  have hnX : (r - p) * 2 ^ shift ≤ span * 2 ^ shift := Nat.mul_le_mul_right _ (by omega)
  -- The reciprocal is low by at most one step.
  have hrec : (2 : ℝ) ^ 63 / ((span * 2 ^ shift : ℕ) : ℝ) - 1 ≤
      ((min (2 ^ 63 / (span * 2 ^ shift)) (2 ^ 32 - 1) : ℕ) : ℝ) := by
    have h1 := (natDiv_real (2 ^ 63) (span * 2 ^ shift) hX).1
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    rcases min_cases (2 ^ 63 / (span * 2 ^ shift)) (2 ^ 32 - 1) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact h1.le
    · rw [h, Nat.cast_sub (by norm_num)]
      cast_powers
      have hloR : (2 : ℝ) ^ 31 ≤ ((span * 2 ^ shift : ℕ) : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hlo
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h
      have : (2 : ℝ) ^ 63 / ((span * 2 ^ shift : ℕ) : ℝ) ≤ 2 ^ 32 := by
        rw [div_le_iff₀ (by positivity)]
        calc (2 : ℝ) ^ 63 = 2 ^ 32 * 2 ^ 31 := by norm_num
          _ ≤ _ := by gcongr
      push_cast at this ⊢
      linarith
  set rc := min (2 ^ 63 / (span * 2 ^ shift)) (2 ^ 32 - 1)
  have hal := (natDiv_real ((r - p) * 2 ^ shift * rc) (2 ^ 31) (Nat.two_pow_pos _)).1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hal
  have hnXR : (((r - p) * 2 ^ shift : ℕ) : ℝ) ≤ ((span * 2 ^ shift : ℕ) : ℝ) := Nat.cast_le.mpr hnX
  have hupR : ((span * 2 ^ shift : ℕ) : ℝ) ≤ 2 ^ 32 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hup.le
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hXR : (0 : ℝ) < ((span * 2 ^ shift : ℕ) : ℝ) := by exact_mod_cast hX
  have hratio : (((r - p) * 2 ^ shift : ℕ) : ℝ) / ((span * 2 ^ shift : ℕ) : ℝ) =
      ((r - p : ℕ) : ℝ) / span := by
    rw [Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_right _ _ (ne_of_gt (by positivity))
  rw [← hratio]
  set N := (((r - p) * 2 ^ shift : ℕ) : ℝ)
  set D := ((span * 2 ^ shift : ℕ) : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have h2 : N * (2 ^ 63 / D - 1) / 2 ^ 31 ≤ N * rc / 2 ^ 31 := by gcongr
  have h3 : N * (2 ^ 63 / D - 1) / 2 ^ 31 = N / D * 2 ^ 32 - N / 2 ^ 31 := by
    rw [show (2 : ℝ) ^ 63 = 2 ^ 32 * 2 ^ 31 by norm_num]; field_simp
  have h4 : N / 2 ^ 31 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact (hnXR.trans hupR).trans (by norm_num)
  rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  unfold timesFx
  linarith

/-- The computed gradient factor is at most three steps below the real one two
search steps deeper. -/
theorem factorFx_ge (low high : ℕ) (reference surface : ℤ) (p : ℕ) (hlh : low ≤ high)
    (hh1 : high ≤ 2 ^ 31) (hs0 : 0 ≤ surface) (hr0 : 0 ≤ reference)
    (hr1 : reference ≤ 17 * 2 ^ 40) :
    gradientFactor ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((p : ℝ) / 2 ^ 27 + 2 / 2 ^ 27)
        ((reference : ℝ) / 2 ^ 40) ((surface : ℝ) / 2 ^ 40) - 3 / 2 ^ 31 ≤
      (factorFx low high reference surface p : ℝ) / 2 ^ 31 := by
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  have h31 : (0 : ℝ) < 2 ^ 31 := by positivity
  have heps : (0 : ℝ) ≤ 3 / 2 ^ 31 := by positivity
  have hdR : (low : ℝ) ≤ high := by exact_mod_cast hlh
  have hhR : (high : ℝ) ≤ 2 ^ 31 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hh1; cast_powers at h; exact h
  have hgb := gradientFactor_bounds ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31)
    ((p : ℝ) / 2 ^ 27 + 2 / 2 ^ 27) ((reference : ℝ) / 2 ^ 40) ((surface : ℝ) / 2 ^ 40)
  rw [max_eq_right (div_le_div_of_nonneg_right hdR h31.le)] at hgb
  by_cases hsr : surface < reference
  · have hsrR : (surface : ℝ) / 2 ^ 40 < (reference : ℝ) / 2 ^ 40 :=
      div_lt_div_of_pos_right (by exact_mod_cast hsr) hu
    obtain ⟨s1, s2⟩ := fineDown_real surface hs0
    obtain ⟨r1, r2⟩ := fineUp_real reference hr0
    have hr32 : fineUp reference < 2 ^ 32 := by unfold fineUp fineDown; omega
    by_cases hp : p ≤ fineDown surface
    · have : factorFx low high reference surface p = high := by unfold factorFx; simp [hp]
      rw [this]; linarith [hgb.2]
    · push Not at hp
      by_cases hpr : p < fineUp reference
      · have hal := along_ge (fineUp reference) (fineDown surface) p hr32 hp hpr
        unfold factorFx gradientFactor
        simp only [hsr, hsrR, hlh, not_le.mpr hp, ite_true, ite_false]
        set s := fineDown surface
        set r := fineUp reference
        set S := (surface : ℝ) / 2 ^ 40
        set F := (reference : ℝ) / 2 ^ 40
        set along := timesFx ((r - p) * 2 ^ (32 - Nat.size (max (r - s) 1)))
          (min (2 ^ 63 / (max (r - s) 1 * 2 ^ (32 - Nat.size (max (r - s) 1)))) (2 ^ 32 - 1))
        have hrs : s < r := hp.trans hpr
        have hclamp : unitClamp ((F - ((p : ℝ) / 2 ^ 27 + 2 / 2 ^ 27)) / (F - S)) ≤
            ((r - p : ℕ) : ℝ) / (r - s : ℕ) := by
          rw [Nat.cast_sub hpr.le, Nat.cast_sub hrs.le]
          have hrsR : (s : ℝ) < r := by exact_mod_cast hrs
          have hprR : (p : ℝ) < r := by exact_mod_cast hpr
          have e : ((r : ℝ) - p) / (r - s) =
              (r / 2 ^ 27 - p / 2 ^ 27) / (r / 2 ^ 27 - s / 2 ^ 27) := by
            rw [← sub_div, ← sub_div, div_div_div_cancel_right₀ (by positivity)]
          have hspR : (s : ℝ) < p := by exact_mod_cast hp
          refine max_le (div_nonneg (by linarith) (by linarith)) (le_trans (min_le_right _ _) ?_)
          rw [e]
          have a1 : (p : ℝ) / 2 ^ 27 < r / 2 ^ 27 := by gcongr
          have a2 : (s : ℝ) / 2 ^ 27 < p / 2 ^ 27 := by gcongr
          set P := (p : ℝ) / 2 ^ 27
          set Rr := (r : ℝ) / 2 ^ 27
          set Ss := (s : ℝ) / 2 ^ 27
          have h27 : (2 : ℝ) / 2 ^ 27 = 1 / 2 ^ 27 + 1 / 2 ^ 27 := by ring
          rw [h27]
          set u := (1 : ℝ) / 2 ^ 27
          have hu0 : 0 < u := by positivity
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_nonneg (by linarith : 0 ≤ Rr - F) (by linarith : 0 ≤ P - Ss),
            mul_nonneg (by linarith : 0 ≤ S - Ss) (by linarith : 0 ≤ Rr - P),
            mul_nonneg hu0.le (by linarith : 0 ≤ P - Ss),
            mul_nonneg hu0.le (by linarith : 0 ≤ Rr - P)]
        have hpart := (natDiv_real ((high - low) * along) (2 ^ 32) (Nat.two_pow_pos _)).1
        rw [Nat.cast_mul, Nat.cast_sub hlh, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc] at hpart
        have hlow : (0 : ℝ) ≤ low := Nat.cast_nonneg _
        have h1 : ((high : ℝ) - low) *
            (unitClamp ((F - ((p : ℝ) / 2 ^ 27 + 2 / 2 ^ 27)) / (F - S)) - 3 / 2 ^ 32) ≤
              ((high : ℝ) - low) * (along / 2 ^ 32) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h2 : ((high : ℝ) - low) * (3 / 2 ^ 32) ≤ 2 := by
          calc _ ≤ (2 : ℝ) ^ 31 * (3 / 2 ^ 32) := by gcongr; linarith
            _ ≤ 2 := by norm_num
        rw [Nat.cast_add, le_div_iff₀ h31, sub_mul, div_mul_cancel₀ _ (ne_of_gt h31)]
        have e2 : ((low : ℝ) / 2 ^ 31 + ((high : ℝ) / 2 ^ 31 - low / 2 ^ 31) *
            unitClamp ((F - ((p : ℝ) / 2 ^ 27 + 2 / 2 ^ 27)) / (F - S))) * 2 ^ 31 =
              low + ((high : ℝ) - low) *
                unitClamp ((F - ((p : ℝ) / 2 ^ 27 + 2 / 2 ^ 27)) / (F - S)) := by field_simp
        rw [e2]
        linarith
      · -- At or past the reference both are GF Low.
        push Not at hpr
        have hprR : (fineUp reference : ℝ) / 2 ^ 27 ≤ (p : ℝ) / 2 ^ 27 := by
          have : (fineUp reference : ℝ) ≤ p := by exact_mod_cast hpr
          gcongr
        have h2u : (0 : ℝ) < 2 / 2 ^ 27 := by positivity
        rw [gradientFactor_deep _ _ _ _ _ hsrR (by linarith)]
        have : low ≤ factorFx low high reference surface p := by
          unfold factorFx
          simp only [hsr, hlh, not_le.mpr hp, ite_true, ite_false]
          exact Nat.le_add_right _ _
        have hR : (low : ℝ) ≤ factorFx low high reference surface p := by exact_mod_cast this
        have := div_le_div_of_nonneg_right hR h31.le
        linarith
  · have : factorFx low high reference surface p = high := by unfold factorFx; simp [hsr]
    rw [this]; linarith [hgb.2]

/-- The allowance, counted in search steps. -/
private theorem search_steps (m A B G : ℝ) :
    m / 2 ^ 27 + 2 / 2 ^ 27 +
        G * (A + (m / 2 ^ 27 + 2 / 2 ^ 27) / B - (m / 2 ^ 27 + 2 / 2 ^ 27)) =
      (m + 2 + (A * 2 ^ 27 + (m + 2) * (1 / B - 1)) * G) / 2 ^ 27 := by
  ring

/-- A tension the real allowance covers with sixteen steps to spare, two steps
deeper, is allowed by the search. -/
theorem allowedFx_ge (low high : ℕ) (reference surface a : ℤ) (b mid t : ℕ) (hlh : low ≤ high)
    (hh1 : high ≤ 2 ^ 31) (hs0 : 0 ≤ surface) (hr0 : 0 ≤ reference) (hr1 : reference ≤ 17 * 2 ^ 40)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 2 * 2 ^ 40)
    (hb0 : (2 : ℝ) / 5 ≤ (b : ℝ) / 2 ^ 31) (hb1 : b ≤ 2 ^ 31) (hm : mid ≤ 2 ^ 31) (ht : t ≤ 2 ^ 31)
    (h : (t : ℝ) / 2 ^ 27 + 16 / 2 ^ 27 ≤
      slidingAllowed ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40)
        ((surface : ℝ) / 2 ^ 40) ((a : ℝ) / 2 ^ 40) ((b : ℝ) / 2 ^ 31)
        ((mid : ℝ) / 2 ^ 27 + 2 / 2 ^ 27)) :
    t ≤ allowedFx low high reference surface a b mid := by
  have hG := factorFx_ge low high reference surface mid hlh hh1 hs0 hr0 hr1
  obtain ⟨hf1, -⟩ := factorFx_le low high reference surface mid hlh hs0 hr0
  have h31 : (0 : ℝ) < 2 ^ 31 := by positivity
  have h27 : (0 : ℝ) < 2 ^ 27 := by positivity
  set B := (b : ℝ) / 2 ^ 31
  have hB1 : B ≤ 1 := by
    rw [div_le_one h31]
    have h := (Nat.cast_le (α := ℝ)).mpr hb1; cast_powers at h; exact h
  have hBp : 0 < B := by linarith
  have hbR : (2 : ℝ) / 5 * 2 ^ 31 ≤ b := (le_div_iff₀ h31).mp hb0
  have hbpos : 0 < b := by
    have : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hbR
    exact_mod_cast this
  have hinv0 : 0 ≤ 1 / B - 1 := by rw [sub_nonneg, le_div_iff₀ hBp]; linarith
  have hinv1 : 1 / B ≤ 5 / 2 := by rw [div_le_iff₀ hBp]; linarith
  -- The slope, from below and above.
  have hq := divideByShare_error (2 ^ 31) b hbpos (by
    calc 2 ^ 31 * 2 ^ 31 < 1 * 2 ^ 64 := by norm_num
      _ ≤ b * 2 ^ 64 := Nat.mul_le_mul_right _ hbpos)
  have hcast : divideByShare ((2 ^ 31 : ℕ) : ℤ) b = divideByShare (2 ^ 31) b := by norm_num
  rw [hcast, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 31 / B = 1 / B * 2 ^ 31 by ring] at hq
  set q := divideByShare (2 ^ 31) b
  have hslope0 : (1 / B - 1) * 2 ^ 31 - 1 ≤ ((q - 2 ^ 31 : ℕ) : ℝ) := by
    rcases Nat.le_total (2 ^ 31) q with h' | h'
    · rw [Nat.cast_sub h', Nat.cast_pow, Nat.cast_ofNat]; linarith [hq.1]
    · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
      have : (q : ℝ) ≤ 2 ^ 31 := by
        have h := (Nat.cast_le (α := ℝ)).mpr h'; cast_powers at h; exact h
      linarith [hq.1]
  have hslope1 : q - 2 ^ 31 ≤ 3 * 2 ^ 30 := by
    have : (q : ℝ) ≤ ((5 * 2 ^ 30 : ℕ) : ℝ) := by
      cast_powers
      calc (q : ℝ) ≤ 1 / B * 2 ^ 31 := hq.2
        _ ≤ 5 / 2 * 2 ^ 31 := by gcongr
        _ = 5 * 2 ^ 30 := by norm_num
    have : q ≤ 5 * 2 ^ 30 := Nat.cast_le.mp this
    omega
  set slope := q - 2 ^ 31
  set f := factorFx low high reference surface mid
  set G := gradientFactor ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31)
    ((mid : ℝ) / 2 ^ 27 + 2 / 2 ^ 27) ((reference : ℝ) / 2 ^ 40) ((surface : ℝ) / 2 ^ 40)
  -- Neither the slope's product nor the room fills 32 bits.
  have hprod : timesFx mid slope ≤ 3 * 2 ^ 30 := by
    unfold timesFx
    calc mid * slope / 2 ^ 31 ≤ 2 ^ 31 * (3 * 2 ^ 30) / 2 ^ 31 :=
          Nat.div_le_div_right (Nat.mul_le_mul hm hslope1)
      _ = 3 * 2 ^ 30 := by norm_num
  have hfa : fineDown a ≤ 2 ^ 28 := by unfold fineDown; omega
  have hroom : min (fineDown a + timesFx mid slope) (2 ^ 32 - 1) = fineDown a + timesFx mid slope :=
    min_eq_left (by omega)
  unfold allowedFx
  simp only []
  rw [hroom]
  refine le_min ?_ (ht.trans (by norm_num))
  have p1 := (natDiv_real (mid * slope) (2 ^ 31) (Nat.two_pow_pos _)).1
  have p2 := (natDiv_real ((fineDown a + timesFx mid slope) * f) (2 ^ 31) (Nat.two_pow_pos _)).1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at p1 p2
  have p1' : (mid : ℝ) * slope / 2 ^ 31 - 1 < timesFx mid slope := p1
  have p2' : ((fineDown a + timesFx mid slope : ℕ) : ℝ) * f / 2 ^ 31 - 1 <
    timesFx (fineDown a + timesFx mid slope) f := p2
  have hmR : (mid : ℝ) ≤ 2 ^ 31 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hm; cast_powers at h; exact h
  have hm0 : (0 : ℝ) ≤ mid := Nat.cast_nonneg _
  have p3 : (mid : ℝ) * (1 / B - 1) - 1 ≤ mid * slope / 2 ^ 31 := by
    rw [le_div_iff₀ h31]
    have := mul_le_mul_of_nonneg_left hslope0 hm0
    linarith
  -- Everything in search steps.
  set α := (a : ℝ) / 2 ^ 40 * 2 ^ 27
  have hα : α - 1 < fineDown a := by
    have h1 := (fineDown_real a ha0).1
    rw [lt_div_iff₀ h27, sub_mul] at h1
    have : (1 : ℝ) / 2 ^ 27 * 2 ^ 27 = 1 := by norm_num
    rw [this] at h1
    exact h1
  have hα1 : α ≤ 2 ^ 28 := by
    have : (a : ℝ) / 2 ^ 40 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast ha1
    calc α ≤ 2 * 2 ^ 27 := by simp only [α]; gcongr
      _ = 2 ^ 28 := by norm_num
  set R := α + (mid + 2) * (1 / B - 1)
  have hsl : slidingAllowed ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40)
      ((surface : ℝ) / 2 ^ 40) ((a : ℝ) / 2 ^ 40) B ((mid : ℝ) / 2 ^ 27 + 2 / 2 ^ 27) =
      (mid + 2 + R * G) / 2 ^ 27 := by
    change allowedTension _ _ G _ = _
    unfold allowedTension
    simp only [R, α]
    exact search_steps _ _ _ _
  rw [hsl, ← add_div, div_le_div_iff_of_pos_right h27] at h
  have hα0 : 0 ≤ α := by
    have : (0 : ℝ) ≤ a := by exact_mod_cast ha0
    positivity
  have hR0 : 0 ≤ R := add_nonneg hα0 (mul_nonneg (by linarith) hinv0)
  have hR1 : R ≤ 2 ^ 32 := by
    have : (mid + 2 : ℝ) * (1 / B - 1) ≤ (2 ^ 31 + 2) * (3 / 2) :=
      mul_le_mul (by linarith) (by linarith) hinv0 (by positivity)
    calc R ≤ 2 ^ 28 + (2 ^ 31 + 2) * (3 / 2) := add_le_add hα1 this
      _ ≤ 2 ^ 32 := by norm_num
  have hroomR : R - 6 ≤ ((fineDown a + timesFx mid slope : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    have : (mid + 2 : ℝ) * (1 / B - 1) ≤ mid * (1 / B - 1) + 3 := by linarith
    simp only [R]; linarith
  set room := ((fineDown a + timesFx mid slope : ℕ) : ℝ)
  set g := (f : ℝ) / 2 ^ 31
  have hg0 : 0 ≤ g := by positivity
  have hg1 : g ≤ 1 := by
    rw [div_le_one h31]
    have h := (Nat.cast_le (α := ℝ)).mpr (hf1.trans hh1); cast_powers at h; exact h
  have e1 : R * G ≤ R * g + 6 := by
    have h1 : R * (G - 3 / 2 ^ 31) ≤ R * g := mul_le_mul_of_nonneg_left hG hR0
    have h2 : R * (3 / 2 ^ 31) ≤ 2 ^ 32 * (3 / 2 ^ 31) := by gcongr
    have h3 : (2 : ℝ) ^ 32 * (3 / 2 ^ 31) = 6 := by norm_num
    linarith
  have e2 : (R - 6) * g ≤ room * g := mul_le_mul_of_nonneg_right hroomR hg0
  have e3 : room * f / 2 ^ 31 = room * g := by simp only [g]; ring
  rw [e3] at p2'
  have hfin : (t : ℝ) ≤ ((mid + timesFx (fineDown a + timesFx mid slope) f : ℕ) : ℝ) := by
    rw [Nat.cast_add]; linarith
  exact Nat.cast_le.mp hfin

/-- The bracket's lower end is zero or too shallow, and the bracket halves. -/
theorem halveFx_bracket (tension : ℕ) (allowed : ℕ → ℕ) (k : ℕ) (hk : tension ≤ 2 ^ k) (n : ℕ)
    (hn : n ≤ k) :
    let st := (halveFx tension allowed)^[n] (0, tension)
    (st.1 = 0 ∨ allowed st.1 < tension) ∧ st.1 ≤ st.2 ∧ st.2 ≤ tension ∧
      st.2 - st.1 ≤ 2 ^ (k - n) := by
  induction n with
  | zero => simpa using hk
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set st := (halveFx tension allowed)^[n] (0, tension)
    have hpow : 2 ^ (k - n) = 2 * 2 ^ (k - (n + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow] at h4
    unfold halveFx
    simp only []
    split_ifs with hc
    · exact ⟨Or.inr hc, by simp only []; omega, h3, by simp only []; omega⟩
    · exact ⟨h1, by simp only []; omega, by simp only []; omega, by simp only []; omega⟩

/-- After as many halvings as the bracket has bits, its ends are one step apart. -/
theorem halveFx_ends (tension : ℕ) (allowed : ℕ → ℕ) (k : ℕ) (hk : tension ≤ 2 ^ k) (st : ℕ × ℕ)
    (hst : (halveFx tension allowed)^[k] (0, tension) = st) :
    (st.1 = 0 ∨ allowed st.1 < tension) ∧ st.1 ≤ st.2 ∧ st.2 ≤ tension ∧ st.2 ≤ st.1 + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := halveFx_bracket tension allowed k hk k le_rfl
  rw [hst] at h1 h2 h3 h4
  rw [Nat.sub_self, pow_zero] at h4
  exact ⟨h1, h2, h3, by omega⟩

/-- Any pressure the real model allows with `17 / 2^27` bar to spare is at most one
search step shallower than the reported ceiling, when the reference covers the
compartment with as much to spare. -/
theorem ceilingFx_tight (low high : ℕ) (reference surface tension a : ℤ) (b : ℕ) (hlh : low ≤ high)
    (hh1 : high ≤ 2 ^ 31) (hs0 : 0 ≤ surface) (hr0 : 0 ≤ reference) (hr1 : reference ≤ 17 * 2 ^ 40)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 2 * 2 ^ 40) (hb0 : (2 : ℝ) / 5 ≤ (b : ℝ) / 2 ^ 31) (hb1 : b ≤ 2 ^ 31)
    (ht0 : 0 ≤ tension) (ht1 : tension ≤ 16 * 2 ^ 40)
    (href : (surface : ℝ) / 2 ^ 40 < (reference : ℝ) / 2 ^ 40 →
      (tension : ℝ) / 2 ^ 40 + 17 / 2 ^ 27 ≤ allowedTension ((a : ℝ) / 2 ^ 40) ((b : ℝ) / 2 ^ 31)
        ((low : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40))
    (p : ℝ) (hp0 : 0 ≤ p)
    (hp : (tension : ℝ) / 2 ^ 40 + 17 / 2 ^ 27 ≤
      slidingAllowed ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40)
        ((surface : ℝ) / 2 ^ 40) ((a : ℝ) / 2 ^ 40) ((b : ℝ) / 2 ^ 31) p) :
    (ceilingFx low high reference surface tension a b : ℝ) / 2 ^ 40 - 1 / 2 ^ 27 ≤ p := by
  have hT : fineUp tension ≤ 2 ^ 31 := by unfold fineUp fineDown; omega
  have h31 : (0 : ℝ) < 2 ^ 31 := by positivity
  unfold ceilingFx
  generalize hst : (halveFx (fineUp tension) (allowedFx low high reference surface a b))^[31]
    (0, fineUp tension) = st
  obtain ⟨h1, h2, h3, h4'⟩ := halveFx_ends _ _ 31 hT st hst
  have h4R : (st.2 : ℝ) ≤ st.1 + 1 := by exact_mod_cast h4'
  have e : (((st.2 : ℤ) * 2 ^ 13 : ℤ) : ℝ) / 2 ^ 40 - 1 / 2 ^ 27 = ((st.2 : ℝ) - 1) / 2 ^ 27 := by
    push_cast; ring
  rw [e]
  have hle : ((st.2 : ℝ) - 1) / 2 ^ 27 ≤ (st.1 : ℝ) / 2 ^ 27 := by gcongr; linarith
  refine hle.trans ?_
  rcases h1 with h1 | h1
  · rw [h1]; simpa using hp0
  · by_contra hlt
    push Not at hlt
    have hhigh1 : (high : ℝ) / 2 ^ 31 ≤ 1 := by
      rw [div_le_one h31]
      have h := (Nat.cast_le (α := ℝ)).mpr hh1; cast_powers at h; exact h
    have hlhR : (low : ℝ) / 2 ^ 31 ≤ (high : ℝ) / 2 ^ 31 := by
      have : (low : ℝ) ≤ high := by exact_mod_cast hlh
      gcongr
    have hB1 : (b : ℝ) / 2 ^ 31 ≤ 1 := by
      rw [div_le_one h31]
      have h := (Nat.cast_le (α := ℝ)).mpr hb1; cast_powers at h; exact h
    have hstep : (0 : ℝ) < 2 / 2 ^ 27 := by positivity
    have hdeep := slidingAllowed_upward_closed _ _ _ _ _ _ _ p ((st.1 : ℝ) / 2 ^ 27 + 2 / 2 ^ 27)
      (by positivity) hlhR hhigh1 (by linarith) hB1 href (by linarith) hp
    have hup := (fineUp_real tension ht0).2
    have := allowedFx_ge low high reference surface a b st.1 (fineUp tension) hlh hh1 hs0 hr0 hr1
      ha0 ha1 hb0 hb1 (by omega) hT (by
        refine le_trans ?_ hdeep
        have : (17 : ℝ) / 2 ^ 27 = 1 / 2 ^ 27 + 16 / 2 ^ 27 := by ring
        linarith)
    omega

end DecoSpec
