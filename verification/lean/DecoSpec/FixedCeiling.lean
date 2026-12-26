import DecoSpec.CeilingBounds
import DecoSpec.FixedPressure
import DecoSpec.Reference

/-! The ceiling in fixed point: the coefficient blend in `src/tissue.rs`, the
search in `src/ceiling.rs`, and the gradient-factor reference that
`refresh_gradient_reference` in `src/model.rs` keeps.

The search counts pressure in steps of `2^-27` bar and rounds towards the deeper
side: the tension up, the allowance down, the reference deeper and the surface
shallower. `ceilingFx_safe` says what is left: a step of pressure and two and a
half steps of tension. The reference is kept at or below every compartment's GF
Low ceiling to within `2^-26` bar (`refreshFx_covers`), which is what makes every
deeper pressure safe too. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-! ### The blend -/

/-- `blend`, for either coefficient. -/
def blendFx (n he xN xHe : ℤ) : ℤ :=
  if he ≤ 0 then xN
  else if n ≤ 0 then xHe
  else xN + scaleFx (xHe - xN) (shareFx he.natAbs (n + he).natAbs)

/-- The computed blend, in the coefficients' own steps, against the real blend of
the same tensions and coefficients. -/
theorem blendFx_error (n he xN xHe : ℤ) (hn : 0 ≤ n) (hh : 0 ≤ he) :
    |(blendFx n he xN xHe : ℝ) - blendedCoefficient n he xN xHe| ≤
      |((xHe - xN : ℤ) : ℝ)| / 2 ^ 30 + 1 / 2 := by
  have hpos : (0 : ℝ) ≤ |((xHe - xN : ℤ) : ℝ)| / 2 ^ 30 + 1 / 2 := by positivity
  unfold blendFx
  split_ifs with h1 h2
  · have : he = 0 := le_antisymm h1 hh
    subst this
    rcases eq_or_lt_of_le hn with h | h
    · subst h; simpa [blendedCoefficient_zero] using hpos
    · rw [Int.cast_zero, blendedCoefficient_nitrogen_only _ _ _ (by exact_mod_cast h)]
      simpa using hpos
  · have : n = 0 := le_antisymm h2 hn
    subst this
    rw [Int.cast_zero, blendedCoefficient_helium_only _ _ _ (by exact_mod_cast not_le.mp h1)]
    simpa using hpos
  · push Not at h1 h2
    have hT : (0 : ℝ) < (n : ℝ) + he := by exact_mod_cast (by omega : 0 < n + he)
    rw [blendedCoefficient_normalized _ _ _ _ hT, Int.cast_add]
    have e1 := scaleFx_error (xHe - xN) (shareFx he.natAbs (n + he).natAbs)
    have e2 := shareFx_error he.natAbs (n + he).natAbs (by omega) (by omega)
    have c1 : (he.natAbs : ℝ) = he := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast h1)]
    have c2 : ((n + he).natAbs : ℝ) = n + he := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast (by omega : 0 < n + he))]
      push_cast; ring
    rw [c1, c2] at e2
    set d := ((xHe - xN : ℤ) : ℝ)
    have hd : (xHe : ℝ) - xN = d := by simp only [d]; push_cast; ring
    have e3 : |d * ((shareFx he.natAbs (n + he).natAbs : ℝ) / 2 ^ 64 - he / (n + he))| ≤
        |d| * (1 / 2 ^ 30) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _)
    have := (abs_add_le _ _).trans (add_le_add e1 e3)
    rw [hd]
    rw [show ∀ S w g : ℝ, (xN : ℝ) + S - (xN + d * w) = S - d * g + d * (g - w) from
      fun S w g => by ring]
    exact this.trans (by linarith [show |d| * (1 / 2 ^ 30) = |d| / 2 ^ 30 by ring])

/-! ### The gradient factor in the search -/

/-- `steps_down` and `steps_up`: a pressure in search steps. -/
def fineDown (x : ℤ) : ℕ := x.toNat / 2 ^ 13
def fineUp (x : ℤ) : ℕ := fineDown (x + (2 ^ 13 - 1))

/-- `times`: a product with a number of 31 fractional bits, rounded down. -/
def timesFx (a b : ℕ) : ℕ := a * b / 2 ^ 31

theorem fineDown_real (x : ℤ) (hx : 0 ≤ x) :
    (x : ℝ) / 2 ^ 40 - 1 / 2 ^ 27 < (fineDown x : ℝ) / 2 ^ 27 ∧
      (fineDown x : ℝ) / 2 ^ 27 ≤ (x : ℝ) / 2 ^ 40 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  have h := natDiv_real n (2 ^ 13) (by norm_num)
  unfold fineDown
  rw [Int.toNat_natCast, Int.cast_natCast]
  generalize n / 2 ^ 13 = q at h ⊢
  cast_powers at h
  have e : (n : ℝ) / 2 ^ 40 = n / 2 ^ 13 / 2 ^ 27 := by rw [div_div]; norm_num
  rw [e, ← sub_div]
  exact ⟨div_lt_div_of_pos_right h.1 (by positivity), div_le_div_of_nonneg_right h.2 (by positivity)⟩

theorem fineUp_real (x : ℤ) (hx : 0 ≤ x) :
    (x : ℝ) / 2 ^ 40 ≤ (fineUp x : ℝ) / 2 ^ 27 ∧
      (fineUp x : ℝ) / 2 ^ 27 < (x : ℝ) / 2 ^ 40 + 1 / 2 ^ 27 := by
  have h1 : x ≤ 2 ^ 13 * (fineUp x : ℤ) := by unfold fineUp fineDown; omega
  have h2 : 2 ^ 13 * (fineUp x : ℤ) < x + 2 ^ 13 := by unfold fineUp fineDown; omega
  have h1' : (x : ℝ) ≤ 2 ^ 13 * (fineUp x : ℝ) := by exact_mod_cast h1
  have h2' : 2 ^ 13 * (fineUp x : ℝ) < x + 2 ^ 13 := by exact_mod_cast h2
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (fineUp x : ℝ) * 2 ^ 40 = 2 ^ 13 * fineUp x * 2 ^ 27 by ring]
  · rw [show (x : ℝ) / 2 ^ 40 + 1 / 2 ^ 27 = (x + 2 ^ 13) / 2 ^ 40 by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [show (fineUp x : ℝ) * 2 ^ 40 = 2 ^ 13 * fineUp x * 2 ^ 27 by ring]

/-- `FactorLine::new` and `FactorLine::at`: the gradient factor at `p` search
steps, with 31 fractional bits. -/
def factorFx (low high : ℕ) (reference surface : ℤ) (p : ℕ) : ℕ :=
  let low := if surface < reference then low else high
  let s := fineDown surface
  let r := fineUp reference
  let span := max (r - s) 1
  let shift := 32 - Nat.size span
  let reciprocal := min (2 ^ 63 / (span * 2 ^ shift)) (2 ^ 32 - 1)
  if p ≤ s then high
  else
    let along := timesFx ((r - p) * 2 ^ shift) reciprocal
    if low ≤ high then low + (high - low) * along / 2 ^ 32
    else low - (low - high) * along / 2 ^ 32

/-- The share of the span still to rise, with 32 fractional bits, is rounded down. -/
private theorem along_le (r s p shift : ℕ) :
    (timesFx ((r - p) * 2 ^ shift)
      (min (2 ^ 63 / (max (r - s) 1 * 2 ^ shift)) (2 ^ 32 - 1)) : ℝ) / 2 ^ 32 ≤
        ((r - p : ℕ) : ℝ) / (max (r - s) 1 : ℕ) := by
  set span := max (r - s) 1
  have hspan : 0 < span := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have h2s : 0 < 2 ^ shift := Nat.two_pow_pos _
  have h1 : timesFx ((r - p) * 2 ^ shift) (min (2 ^ 63 / (span * 2 ^ shift)) (2 ^ 32 - 1)) ≤
      (r - p) * 2 ^ shift * (2 ^ 63 / (span * 2 ^ shift)) / 2 ^ 31 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_left _ _))
  have h2 := (natDiv_real ((r - p) * 2 ^ shift * (2 ^ 63 / (span * 2 ^ shift))) (2 ^ 31)
    (Nat.two_pow_pos _)).2
  have h3 := (natDiv_real (2 ^ 63) (span * 2 ^ shift) (by positivity)).2
  have h1' : (timesFx ((r - p) * 2 ^ shift) (min (2 ^ 63 / (span * 2 ^ shift)) (2 ^ 32 - 1)) : ℝ) ≤
      (((r - p) * 2 ^ shift * (2 ^ 63 / (span * 2 ^ shift)) / 2 ^ 31 : ℕ) : ℝ) := Nat.cast_le.mpr h1
  generalize 2 ^ 63 / (span * 2 ^ shift) = q at h1' h2 h3
  cast_powers at h2 h3
  have hsR : (0 : ℝ) < span := by exact_mod_cast hspan
  have h2sR : (0 : ℝ) < (2 : ℝ) ^ shift := by positivity
  have h4 : (((r - p : ℕ) : ℝ) * 2 ^ shift * q) / 2 ^ 31 ≤
      ((r - p : ℕ) : ℝ) * 2 ^ shift * (2 ^ 63 / (span * 2 ^ shift)) / 2 ^ 31 := by gcongr
  rw [div_le_iff₀ (by positivity)]
  refine (h1'.trans (h2.trans h4)).trans (le_of_eq ?_)
  rw [show (2 : ℝ) ^ 63 = 2 ^ 32 * 2 ^ 31 by norm_num]
  field_simp

/-- The computed gradient factor is no larger than the real one a search step
shallower, for GF Low at most GF High. -/
theorem factorFx_le (low high : ℕ) (reference surface : ℤ) (p : ℕ) (hlh : low ≤ high)
    (hs0 : 0 ≤ surface) (hr0 : 0 ≤ reference) :
    factorFx low high reference surface p ≤ high ∧
    (factorFx low high reference surface p : ℝ) / 2 ^ 31 ≤
      gradientFactor ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((p : ℝ) / 2 ^ 27 - 1 / 2 ^ 27)
        ((reference : ℝ) / 2 ^ 40) ((surface : ℝ) / 2 ^ 40) := by
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  by_cases hsr : surface < reference
  · have hsrR : (surface : ℝ) / 2 ^ 40 < (reference : ℝ) / 2 ^ 40 :=
      div_lt_div_of_pos_right (by exact_mod_cast hsr) hu
    have hdR : ((low : ℝ) ≤ high) := by exact_mod_cast hlh
    obtain ⟨s1, s2⟩ := fineDown_real surface hs0
    obtain ⟨r1, r2⟩ := fineUp_real reference hr0
    unfold factorFx gradientFactor
    simp only [hsr, hsrR, hlh, ite_true]
    set s := fineDown surface
    set r := fineUp reference
    set S := (surface : ℝ) / 2 ^ 40
    set F := (reference : ℝ) / 2 ^ 40
    split_ifs with hp
    · -- At or above the surface.
      refine ⟨le_rfl, ?_⟩
      have hpR : (p : ℝ) ≤ s := by exact_mod_cast hp
      have : (p : ℝ) / 2 ^ 27 ≤ s / 2 ^ 27 := by gcongr
      have hq : 1 ≤ (F - ((p : ℝ) / 2 ^ 27 - 1 / 2 ^ 27)) / (F - S) := by
        rw [le_div_iff₀ (by linarith)]
        have : (0 : ℝ) < 1 / 2 ^ 27 := by positivity
        linarith
      unfold unitClamp
      rw [min_eq_left hq]; norm_num
    · push Not at hp
      have hal := along_le r s p (32 - Nat.size (max (r - s) 1))
      set along := timesFx ((r - p) * 2 ^ (32 - Nat.size (max (r - s) 1)))
        (min (2 ^ 63 / (max (r - s) 1 * 2 ^ (32 - Nat.size (max (r - s) 1)))) (2 ^ 32 - 1))
      set ρ := ((r - p : ℕ) : ℝ) / (max (r - s) 1 : ℕ)
      have hρ1 : ρ ≤ 1 := div_le_one_of_le₀
        (Nat.cast_le.mpr ((Nat.sub_le_sub_left hp.le r).trans (le_max_left _ _))) (Nat.cast_nonneg _)
      have hpart := (natDiv_real ((high - low) * along) (2 ^ 32) (Nat.two_pow_pos _)).2
      rw [Nat.cast_mul, Nat.cast_sub hlh] at hpart
      cast_powers at hpart
      have hpart' : (((high - low) * along / 2 ^ 32 : ℕ) : ℝ) ≤ ((high : ℝ) - low) * ρ := by
        refine hpart.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hal (by linarith)
      have hpart1 : (high - low) * along / 2 ^ 32 ≤ high - low := by
        have h : (((high - low) * along / 2 ^ 32 : ℕ) : ℝ) ≤ ((high - low : ℕ) : ℝ) := by
          rw [Nat.cast_sub hlh]
          exact hpart'.trans (mul_le_of_le_one_right (by linarith) hρ1)
        exact Nat.cast_le.mp h
      refine ⟨by omega, ?_⟩
      have hclamp : ρ ≤ unitClamp ((F - ((p : ℝ) / 2 ^ 27 - 1 / 2 ^ 27)) / (F - S)) := by
        unfold unitClamp
        rcases Nat.lt_or_ge p r with hpr | hpr
        · refine le_max_of_le_right (le_min hρ1 ?_)
          have hrs : s < r := hp.trans hpr
          have hmax : max (r - s) 1 = r - s := max_eq_left (by omega)
          simp only [ρ]
          rw [hmax, Nat.cast_sub hpr.le, Nat.cast_sub hrs.le]
          have hrsR : (s : ℝ) < r := by exact_mod_cast hrs
          have hprR : (p : ℝ) < r := by exact_mod_cast hpr
          have e : ((r : ℝ) - p) / (r - s) = (r / 2 ^ 27 - p / 2 ^ 27) / (r / 2 ^ 27 - s / 2 ^ 27) := by
            rw [← sub_div, ← sub_div, div_div_div_cancel_right₀ (by positivity)]
          rw [e]
          have : (p : ℝ) / 2 ^ 27 < r / 2 ^ 27 := by gcongr
          exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
        · have : ρ = 0 := by simp only [ρ]; rw [Nat.sub_eq_zero_of_le hpr]; simp
          rw [this]; exact le_max_left _ _
      rw [Nat.cast_add, add_div]
      have h31 : (0 : ℝ) < 2 ^ 31 := by positivity
      have hstep : (((high - low) * along / 2 ^ 32 : ℕ) : ℝ) / 2 ^ 31 ≤
          ((high : ℝ) / 2 ^ 31 - low / 2 ^ 31) *
            unitClamp ((F - ((p : ℝ) / 2 ^ 27 - 1 / 2 ^ 27)) / (F - S)) := by
        rw [← sub_div, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right (hpart'.trans ?_) h31.le
        exact mul_le_mul_of_nonneg_left hclamp (by linarith)
      linarith
  · have hle : (reference : ℝ) / 2 ^ 40 ≤ (surface : ℝ) / 2 ^ 40 :=
      div_le_div_of_nonneg_right (by exact_mod_cast not_lt.mp hsr) hu.le
    rw [gradientFactor_no_span _ _ _ _ _ hle]
    have : factorFx low high reference surface p = high := by
      unfold factorFx; simp [hsr]
    rw [this]; exact ⟨le_rfl, le_rfl⟩

/-! ### The search -/

/-- The allowance as the search computes it, in search steps. The code's `slope`
fits 32 bits for `b` of at least two fifths. -/
def allowedFx (low high : ℕ) (reference surface a : ℤ) (b mid : ℕ) : ℕ :=
  let slope := divideByShare (2 ^ 31) b - 2 ^ 31
  let room := min (fineDown a + timesFx mid slope) (2 ^ 32 - 1)
  min (mid + timesFx room (factorFx low high reference surface mid)) (2 ^ 32 - 1)

/-- `halve`: the half of a bracket the answer is in. -/
def halveFx (tension : ℕ) (allowed : ℕ → ℕ) (bracket : ℕ × ℕ) : ℕ × ℕ :=
  let mid := bracket.1 + (bracket.2 - bracket.1) / 2
  if allowed mid < tension then (mid, bracket.2) else (bracket.1, mid)

/-- `compartment_ceiling`. -/
def ceilingFx (low high : ℕ) (reference surface tension a : ℤ) (b : ℕ) : ℤ :=
  ((halveFx (fineUp tension) (allowedFx low high reference surface a b))^[31]
    (0, fineUp tension)).2 * 2 ^ 13

/-- The upper end of the bracket always allows the tension. -/
theorem halveFx_safe (tension : ℕ) (allowed : ℕ → ℕ) (h : tension ≤ allowed tension) (n : ℕ) :
    tension ≤ allowed ((halveFx tension allowed)^[n] (0, tension)).2 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set st := (halveFx tension allowed)^[n] (0, tension)
    unfold halveFx
    simp only []
    split_ifs with hc
    · exact ih
    · exact not_lt.mp hc

/-- The computed allowance at a pressure is at most the real one a step shallower,
plus two and a half steps. -/
theorem allowedFx_le (low high : ℕ) (reference surface a : ℤ) (b mid : ℕ) (hlh : low ≤ high)
    (hh1 : high ≤ 2 ^ 31) (hs0 : 0 ≤ surface) (hr0 : 0 ≤ reference) (ha0 : 0 ≤ a)
    (hb0 : (2 : ℝ) / 5 ≤ (b : ℝ) / 2 ^ 31) (hb1 : b ≤ 2 ^ 31) :
    (allowedFx low high reference surface a b mid : ℝ) / 2 ^ 27 ≤
      slidingAllowed ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40)
        ((surface : ℝ) / 2 ^ 40) ((a : ℝ) / 2 ^ 40) ((b : ℝ) / 2 ^ 31)
        ((mid : ℝ) / 2 ^ 27 - 1 / 2 ^ 27) + 5 / 2 / 2 ^ 27 := by
  obtain ⟨-, hG⟩ := factorFx_le low high reference surface mid hlh hs0 hr0
  have hgb := gradientFactor_bounds ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31)
    ((mid : ℝ) / 2 ^ 27 - 1 / 2 ^ 27) ((reference : ℝ) / 2 ^ 40) ((surface : ℝ) / 2 ^ 40)
  have h31 : (0 : ℝ) < 2 ^ 31 := by positivity
  have hlow0 : (0 : ℝ) ≤ (low : ℝ) / 2 ^ 31 := by positivity
  have hhigh0 : (0 : ℝ) ≤ (high : ℝ) / 2 ^ 31 := by positivity
  have hhigh1 : (high : ℝ) / 2 ^ 31 ≤ 1 := by
    rw [div_le_one h31]
    have h := (Nat.cast_le (α := ℝ)).mpr hh1; cast_powers at h; exact h
  have hlow1 : (low : ℝ) / 2 ^ 31 ≤ 1 := by
    have : (low : ℝ) ≤ high := by exact_mod_cast hlh
    exact (div_le_div_of_nonneg_right this h31.le).trans hhigh1
  set B := (b : ℝ) / 2 ^ 31
  have hB1 : B ≤ 1 := by
    rw [div_le_one h31]
    have h := (Nat.cast_le (α := ℝ)).mpr hb1; cast_powers at h; exact h
  have hBp : 0 < B := by linarith
  have hbpos : 0 < b := by
    by_contra h0
    have h0 : b = 0 := by omega
    simp only [B, h0, Nat.cast_zero, zero_div] at hBp
    exact lt_irrefl _ hBp
  -- The slope.
  have hslope : ((divideByShare (2 ^ 31) b - 2 ^ 31 : ℕ) : ℝ) / 2 ^ 31 ≤ 1 / B - 1 := by
    have hq := (divideByShare_error (2 ^ 31) b hbpos (by
      calc 2 ^ 31 * 2 ^ 31 < 1 * 2 ^ 64 := by norm_num
        _ ≤ b * 2 ^ 64 := Nat.mul_le_mul_right _ hbpos)).2
    have hcast : divideByShare ((2 ^ 31 : ℕ) : ℤ) b = divideByShare (2 ^ 31) b := by norm_num
    rw [hcast] at hq
    cast_powers at hq
    have hinv : (0 : ℝ) ≤ 1 / B - 1 := by rw [sub_nonneg, le_div_iff₀ hBp]; linarith
    rcases Nat.le_total (2 ^ 31) (divideByShare (2 ^ 31) b) with h | h
    · rw [Nat.cast_sub h, sub_div]
      cast_powers
      rw [div_self (ne_of_gt h31)]
      have : (divideByShare (2 ^ 31) b : ℝ) / 2 ^ 31 ≤ 1 / B := by
        rw [div_le_iff₀ h31]; refine hq.trans (le_of_eq ?_); simp only [B]; ring
      linarith
    · rw [Nat.sub_eq_zero_of_le h]; simpa using hinv
  set slope := divideByShare (2 ^ 31) b - 2 ^ 31
  set G := gradientFactor ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31)
    ((mid : ℝ) / 2 ^ 27 - 1 / 2 ^ 27) ((reference : ℝ) / 2 ^ 40) ((surface : ℝ) / 2 ^ 40)
  have hG0 : 0 ≤ G := le_trans (le_min hlow0 hhigh0) hgb.1
  have hG1 : G ≤ 1 := le_trans hgb.2 (max_le hlow1 hhigh1)
  set f := factorFx low high reference surface mid
  have hf0 : (0 : ℝ) ≤ (f : ℝ) / 2 ^ 31 := by positivity
  have hinv0 : 0 ≤ 1 / B - 1 := by rw [sub_nonneg, le_div_iff₀ hBp]; linarith
  have hinv1 : 1 / B ≤ 5 / 2 := by rw [div_le_iff₀ hBp]; linarith
  -- The room above ambient pressure.
  have hroom : ((min (fineDown a + timesFx mid slope) (2 ^ 32 - 1) : ℕ) : ℝ) / 2 ^ 27 ≤
      a / 2 ^ 40 + mid / 2 ^ 27 * (1 / B - 1) := by
    have h1 : ((min (fineDown a + timesFx mid slope) (2 ^ 32 - 1) : ℕ) : ℝ) ≤
        ((fineDown a + timesFx mid slope : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    have h2 := (natDiv_real (mid * slope) (2 ^ 31) (Nat.two_pow_pos _)).2
    cast_powers at h2
    have h3 : (timesFx mid slope : ℝ) ≤ mid * (1 / B - 1) := by
      refine h2.trans ?_
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hslope (Nat.cast_nonneg _)
    rw [Nat.cast_add] at h1
    have h4 := (fineDown_real a ha0).2
    calc _ ≤ ((fineDown a : ℝ) + mid * (1 / B - 1)) / 2 ^ 27 :=
          div_le_div_of_nonneg_right (h1.trans (by linarith)) (by positivity)
      _ = (fineDown a : ℝ) / 2 ^ 27 + mid / 2 ^ 27 * (1 / B - 1) := by ring
      _ ≤ _ := by linarith
  unfold allowedFx
  simp only []
  set room := min (fineDown a + timesFx mid slope) (2 ^ 32 - 1)
  have h1 : ((min (mid + timesFx room f) (2 ^ 32 - 1) : ℕ) : ℝ) ≤ ((mid + timesFx room f : ℕ) : ℝ) :=
    Nat.cast_le.mpr (min_le_left _ _)
  have h2 := (natDiv_real (room * f) (2 ^ 31) (Nat.two_pow_pos _)).2
  cast_powers at h2
  have h3 : (timesFx room f : ℝ) / 2 ^ 27 ≤ room / 2 ^ 27 * G := by
    calc _ ≤ ((room : ℝ) * f / 2 ^ 31) / 2 ^ 27 := by gcongr; exact h2
      _ = room / 2 ^ 27 * (f / 2 ^ 31) := by ring
      _ ≤ _ := by gcongr
  rw [Nat.cast_add] at h1
  have h4 : (room : ℝ) / 2 ^ 27 * G ≤ (a / 2 ^ 40 + mid / 2 ^ 27 * (1 / B - 1)) * G :=
    mul_le_mul_of_nonneg_right hroom hG0
  have hsl : slidingAllowed ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40)
      ((surface : ℝ) / 2 ^ 40) ((a : ℝ) / 2 ^ 40) B ((mid : ℝ) / 2 ^ 27 - 1 / 2 ^ 27) =
      (mid : ℝ) / 2 ^ 27 + (a / 2 ^ 40 + mid / 2 ^ 27 * (1 / B - 1)) * G -
        1 / 2 ^ 27 * (1 + (1 / B - 1) * G) := by
    unfold slidingAllowed allowedTension; ring
  have h5 : 1 / 2 ^ 27 * (1 + (1 / B - 1) * G) ≤ 5 / 2 / 2 ^ 27 := by
    have : (1 / B - 1) * G ≤ 1 / B - 1 := mul_le_of_le_one_right hinv0 hG1
    rw [show (5 : ℝ) / 2 / 2 ^ 27 = 1 / 2 ^ 27 * (5 / 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hsl]
  calc _ ≤ ((mid : ℝ) + timesFx room f) / 2 ^ 27 := by gcongr
    _ = (mid : ℝ) / 2 ^ 27 + timesFx room f / 2 ^ 27 := by ring
    _ ≤ _ := by linarith

/-- At the pressure the search reports, less a step, the real allowance is within
two and a half steps of the tension. -/
theorem ceilingFx_safe (low high : ℕ) (reference surface tension a : ℤ) (b : ℕ) (hlh : low ≤ high)
    (hh1 : high ≤ 2 ^ 31) (hs0 : 0 ≤ surface) (hr0 : 0 ≤ reference) (ha0 : 0 ≤ a)
    (hb0 : (2 : ℝ) / 5 ≤ (b : ℝ) / 2 ^ 31) (hb1 : b ≤ 2 ^ 31) (ht0 : 0 ≤ tension)
    (ht1 : tension ≤ 16 * 2 ^ 40) :
    0 ≤ ceilingFx low high reference surface tension a b ∧
    (tension : ℝ) / 2 ^ 40 - 5 / 2 / 2 ^ 27 ≤
      slidingAllowed ((low : ℝ) / 2 ^ 31) ((high : ℝ) / 2 ^ 31) ((reference : ℝ) / 2 ^ 40)
        ((surface : ℝ) / 2 ^ 40) ((a : ℝ) / 2 ^ 40) ((b : ℝ) / 2 ^ 31)
        ((ceilingFx low high reference surface tension a b : ℝ) / 2 ^ 40 - 1 / 2 ^ 27) := by
  have hT : fineUp tension ≤ 2 ^ 31 := by unfold fineUp fineDown; omega
  have hstart : fineUp tension ≤ allowedFx low high reference surface a b (fineUp tension) := by
    unfold allowedFx; exact le_min (Nat.le_add_right _ _) (hT.trans (by norm_num))
  have h := halveFx_safe _ _ hstart 31
  unfold ceilingFx
  set c := ((halveFx (fineUp tension) (allowedFx low high reference surface a b))^[31]
    (0, fineUp tension)).2
  refine ⟨by positivity, ?_⟩
  have h1 := allowedFx_le low high reference surface a b c hlh hh1 hs0 hr0 ha0 hb0 hb1
  have h2 : (fineUp tension : ℝ) / 2 ^ 27 ≤
      (allowedFx low high reference surface a b c : ℝ) / 2 ^ 27 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have h3 := (fineUp_real tension ht0).1
  have e : (((c : ℤ) * 2 ^ 13 : ℤ) : ℝ) / 2 ^ 40 = c / 2 ^ 27 := by push_cast; ring
  rw [e]; linarith

/-! ### The reference -/

/-- One compartment's GF Low ceiling in `refresh_gradient_reference`. -/
def gfLowCeilingFx (low : ℕ) (tension a : ℤ) (b : ℕ) : ℤ :=
  let above := tension - portionFx a low
  let bottom := b + (portionFx ((2 ^ 31 - b : ℕ) : ℤ) low).toNat
  min (divideByShare (portionFx above b) bottom : ℤ) tension

/-- From the computed GF Low ceiling down, a compartment is within its GF Low
allowance to within `2^-26` bar. -/
theorem gfLowCeilingFx_covers (low : ℕ) (tension a : ℤ) (b : ℕ) (hl : low ≤ 2 ^ 31)
    (ht0 : 0 ≤ tension) (ht1 : tension ≤ 16 * 2 ^ 40) (ha0 : 0 ≤ a)
    (hb0 : (2 : ℝ) / 5 ≤ (b : ℝ) / 2 ^ 31) (hb1 : b ≤ 2 ^ 31) (r : ℝ)
    (hr : (gfLowCeilingFx low tension a b : ℝ) / 2 ^ 40 ≤ r) :
    (tension : ℝ) / 2 ^ 40 - 1 / 2 ^ 26 ≤
      allowedTension ((a : ℝ) / 2 ^ 40) ((b : ℝ) / 2 ^ 31) ((low : ℝ) / 2 ^ 31) r := by
  have hu : (0 : ℝ) < 2 ^ 40 := by positivity
  have h31 : (0 : ℝ) < 2 ^ 31 := by positivity
  have haR : (0 : ℝ) ≤ (a : ℝ) / 2 ^ 40 := by
    have : (0 : ℝ) ≤ a := by exact_mod_cast ha0
    positivity
  have ht0R : (0 : ℝ) ≤ (tension : ℝ) / 2 ^ 40 := by
    have : (0 : ℝ) ≤ tension := by exact_mod_cast ht0
    positivity
  have ht1R : (tension : ℝ) / 2 ^ 40 ≤ 16 := by
    rw [div_le_iff₀ hu]; exact_mod_cast ht1
  have hg0 : (0 : ℝ) ≤ (low : ℝ) / 2 ^ 31 := by positivity
  have hg1 : (low : ℝ) / 2 ^ 31 ≤ 1 := by
    rw [div_le_one h31]
    have h := (Nat.cast_le (α := ℝ)).mpr hl; cast_powers at h; exact h
  have hB1 : (b : ℝ) / 2 ^ 31 ≤ 1 := by
    rw [div_le_one h31]
    have h := (Nat.cast_le (α := ℝ)).mpr hb1; cast_powers at h; exact h
  have e1 := portionFx_error a low
  have e2 := portionFx_error (tension - portionFx a low) b
  have e3 : |(portionFx ((2 ^ 31 - b : ℕ) : ℤ) low : ℝ) - (2 ^ 31 - b) * (low / 2 ^ 31)| ≤ 1 / 2 := by
    have h := portionFx_error ((2 ^ 31 - b : ℕ) : ℤ) low
    have hc : (((2 ^ 31 - b : ℕ) : ℤ) : ℝ) = 2 ^ 31 - b := by
      rw [Int.cast_natCast, Nat.cast_sub hb1]; cast_powers
    rwa [hc] at h
  have hrest0 := portionFx_nonneg ((2 ^ 31 - b : ℕ) : ℤ) low (Int.natCast_nonneg _) hl
  have hvpos := portionFx_nonneg (tension - portionFx a low) b
  unfold gfLowCeilingFx at hr
  simp only [] at hr
  have hrestc : ((portionFx ((2 ^ 31 - b : ℕ) : ℤ) low).toNat : ℝ) =
      (portionFx ((2 ^ 31 - b : ℕ) : ℤ) low : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hrest0]
  set rest := portionFx ((2 ^ 31 - b : ℕ) : ℤ) low
  set pa := portionFx a low
  set v := portionFx (tension - pa) b
  set τ := (tension : ℝ) / 2 ^ 40
  set α := (a : ℝ) / 2 ^ 40
  set β := (b : ℝ) / 2 ^ 31
  set g := (low : ℝ) / 2 ^ 31
  have hβp : 0 < β := by linarith
  have hbpos : 0 < b := by
    by_contra h0
    have h0 : b = 0 := by omega
    simp only [β, h0, Nat.cast_zero, zero_div] at hβp
    exact lt_irrefl _ hβp
  rw [show allowedTension α β g r = r + g * (α + (r / β - r)) by unfold allowedTension; ring]
  have hinv0 : 0 ≤ 1 / β - 1 := by rw [sub_nonneg, le_div_iff₀ hβp]; linarith
  have hinv1 : 1 / β ≤ 5 / 2 := by rw [div_le_iff₀ hβp]; linarith
  have hgα : 0 ≤ g * α := mul_nonneg hg0 haR
  have hsl : ∀ x : ℝ, x + g * (α + (x / β - x)) = x * (1 + g * (1 / β - 1)) + g * α :=
    fun x => by ring
  rw [hsl]
  have hS0 : 0 ≤ g * (1 / β - 1) := mul_nonneg hg0 hinv0
  have hS1 : g * (1 / β - 1) ≤ 3 / 2 :=
    (mul_le_of_le_one_left hinv0 hg1).trans (by linarith)
  set S := 1 + g * (1 / β - 1)
  have hsmall : (0 : ℝ) < 1 / 2 ^ 26 := by positivity
  rcases min_cases (divideByShare v (b + rest.toNat) : ℤ) tension with ⟨hm, -⟩ | ⟨hm, -⟩
  · -- The quotient.
    rw [hm, Int.cast_natCast] at hr
    have hr0 : 0 ≤ r := le_trans (by positivity) hr
    have hA : τ - g * α - 1 / 2 ^ 41 ≤ ((tension - pa : ℤ) : ℝ) / 2 ^ 40 := by
      rw [le_div_iff₀ hu, Int.cast_sub]
      have : (τ - g * α - 1 / 2 ^ 41) * 2 ^ 40 = tension - a * g - 1 / 2 := by
        simp only [τ, α]; field_simp
      rw [this]; linarith [(abs_le.mp e1).2]
    have hA1 : ((tension - pa : ℤ) : ℝ) / 2 ^ 40 ≤ 16 + 1 / 2 ^ 41 := by
      rw [div_le_iff₀ hu, Int.cast_sub]
      have h1 : (tension : ℝ) ≤ 16 * 2 ^ 40 := by exact_mod_cast ht1
      have h2 : 0 ≤ (a : ℝ) * g := by
        have : (0 : ℝ) ≤ a := by exact_mod_cast ha0
        positivity
      have h3 : ((16 : ℝ) + 1 / 2 ^ 41) * 2 ^ 40 = 16 * 2 ^ 40 + 1 / 2 := by norm_num
      linarith [(abs_le.mp e1).1]
    by_cases hneg : tension - pa ≤ 0
    · have : ((tension - pa : ℤ) : ℝ) / 2 ^ 40 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) hu.le
      have h1 : 0 ≤ r * S := mul_nonneg hr0 (by linarith)
      have h2 : (1 : ℝ) / 2 ^ 41 ≤ 1 / 2 ^ 26 := by norm_num
      linarith
    · push Not at hneg
      have hv0 : 0 ≤ v := hvpos hneg.le hb1
      obtain ⟨vn, hvn⟩ := Int.eq_ofNat_of_zero_le hv0
      set A := ((tension - pa : ℤ) : ℝ) / 2 ^ 40
      set V := (v : ℝ) / 2 ^ 40
      have hV : |V - A * β| ≤ 1 / 2 ^ 41 := by
        rw [show V - A * β = ((v : ℝ) - ((tension - pa : ℤ) : ℝ) * β) / 2 ^ 40 by
          simp only [V, A]; ring, abs_div, abs_of_pos hu, div_le_iff₀ hu]
        exact e2.trans (by norm_num)
      set B := ((b + rest.toNat : ℕ) : ℝ) / 2 ^ 31
      have hB : |B - (β + g * (1 - β))| ≤ 1 / 2 ^ 32 := by
        rw [show B - (β + g * (1 - β)) = ((rest : ℝ) - (2 ^ 31 - b) * g) / 2 ^ 31 by
          simp only [B, β]; rw [Nat.cast_add, hrestc]; field_simp; ring, abs_div, abs_of_pos h31,
          div_le_iff₀ h31]
        exact e3.trans (by norm_num)
      have hB' := abs_le.mp hB
      have hV' := abs_le.mp hV
      have hD : S * β = β + g * (1 - β) := by simp only [S]; field_simp
      have hη : (1 : ℝ) / 2 ^ 32 ≤ 1 / 1000 := by norm_num
      have hη' : (1 : ℝ) / 2 ^ 41 ≤ 1 / 1000 := by norm_num
      have hgβ : 0 ≤ g * (1 - β) := mul_nonneg hg0 (by linarith)
      have hBp : 0 < B := by linarith [hB'.1]
      have hAp : 0 < A := div_pos (by exact_mod_cast hneg) hu
      have hfit : vn * 2 ^ 31 < (b + rest.toNat) * 2 ^ 64 := by
        have h1 : V ≤ 17 := by nlinarith [hV'.2]
        have h2 : (vn : ℝ) ≤ 17 * 2 ^ 40 := by
          have : (v : ℝ) ≤ 17 * 2 ^ 40 := (div_le_iff₀ hu).mp h1
          rwa [hvn, Int.cast_natCast] at this
        have h3 : vn ≤ 17 * 2 ^ 40 := by exact_mod_cast h2
        calc vn * 2 ^ 31 ≤ 17 * 2 ^ 40 * 2 ^ 31 := Nat.mul_le_mul_right _ h3
          _ < 2 ^ 20 * 2 ^ 64 := by norm_num
          _ ≤ (b + rest.toNat) * 2 ^ 64 := by
            refine Nat.mul_le_mul_right _ ?_
            have : (2 : ℝ) / 5 * 2 ^ 31 ≤ b := (le_div_iff₀ h31).mp hb0
            have h4 : ((2 ^ 20 : ℕ) : ℝ) ≤ b := by cast_powers; exact le_trans (by norm_num) this
            exact (Nat.cast_le.mp h4).trans (Nat.le_add_right _ _)
      have hq := (divideByShare_error vn (b + rest.toNat) (by omega) hfit).1
      rw [← Int.cast_natCast (R := ℝ) vn, ← hvn] at hq
      -- `y` is the exact quotient of the rounded parts.
      set y := V / B
      have hyr : y - 1 / 2 ^ 40 ≤ r := by
        refine le_trans ?_ hr
        rw [le_div_iff₀ hu]
        have : (y - 1 / 2 ^ 40) * 2 ^ 40 = v / B - 1 := by simp only [y, V]; field_simp
        rw [this]; exact hq.le
      have hyB : y * B = V := by simp only [y]; field_simp
      have hy0 : 0 ≤ y := div_nonneg (div_nonneg (by exact_mod_cast hv0) hu.le) hBp.le
      have hy17 : y ≤ 17 := by
        rw [div_le_iff₀ hBp]
        have : A * β ≤ (16 + 1 / 1000) * β := mul_le_mul_of_nonneg_right (by linarith) hβp.le
        linarith [hV'.2, hB'.1]
      have h1 : y * (S * β) ≥ A * β - (1 / 2 ^ 41 + 17 / 2 ^ 32) := by
        rw [hD]
        have : y * (B - (β + g * (1 - β))) ≤ 17 * (1 / 2 ^ 32) :=
          mul_le_mul hy17 hB'.2 |> fun h => by
            rcases le_total 0 (B - (β + g * (1 - β))) with h0 | h0
            · exact mul_le_mul hy17 hB'.2 h0 (by norm_num)
            · exact (mul_nonpos_of_nonneg_of_nonpos hy0 h0).trans (by positivity)
        linarith [hV'.1]
      have h2 : A - 5 / 2 * (1 / 2 ^ 41 + 17 / 2 ^ 32) ≤ y * S := by
        have h3 : (A - 5 / 2 * (1 / 2 ^ 41 + 17 / 2 ^ 32)) * β ≤ y * S * β := by
          have : (1 / 2 ^ 41 + 17 / 2 ^ 32 : ℝ) ≤ 5 / 2 * (1 / 2 ^ 41 + 17 / 2 ^ 32) * β := by
            nlinarith [show (0 : ℝ) < 1 / 2 ^ 41 + 17 / 2 ^ 32 by positivity]
          linarith
        exact le_of_mul_le_mul_right h3 hβp
      have h4 : (y - 1 / 2 ^ 40) * S ≤ r * S := mul_le_mul_of_nonneg_right hyr (by linarith)
      have h5 : 1 / 2 ^ 40 * S ≤ 1 / 2 ^ 40 * (5 / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h6 : (1 : ℝ) / 2 ^ 41 + 5 / 2 * (1 / 2 ^ 41 + 17 / 2 ^ 32) + 1 / 2 ^ 40 * (5 / 2) ≤
        1 / 2 ^ 26 := by norm_num
      linarith
  · -- The tension itself.
    rw [hm] at hr
    have : τ * 1 ≤ r * S := mul_le_mul hr (by linarith) (by norm_num) (ht0R.trans hr)
    linarith

/-- `deepest` in `refresh_gradient_reference`. -/
def deepestFx {m : ℕ} (low : ℕ) (surface : ℤ) (tension a : Fin m → ℤ) (b : Fin m → ℕ) : ℤ :=
  (Finset.univ : Finset (Fin m)).fold max surface fun i =>
    gfLowCeilingFx low (tension i) (a i) (b i)

/-- One refresh. `owes` is `owes_at_surface`. -/
def refreshFx {m : ℕ} (low : ℕ) (surface : ℤ) (tension a : Fin m → ℤ) (b : Fin m → ℕ)
    (owes : Bool) (previous : Option ℤ) : Option ℤ :=
  let deepest := deepestFx low surface tension a b
  let deepened :=
    if surface < deepest then
      match previous with
      | some existing => if existing < deepest then some deepest else some existing
      | none => some deepest
    else previous
  if owes then deepened else none

/-- After any refresh, a reference deeper than the surface leaves every compartment
within its GF Low allowance there, to within `2^-26` bar. -/
theorem refreshFx_covers {m : ℕ} (low : ℕ) (surface : ℤ) (tension a : Fin m → ℤ) (b : Fin m → ℕ)
    (owes : Bool) (previous : Option ℤ) (i : Fin m) (hl : low ≤ 2 ^ 31)
    (ht0 : 0 ≤ tension i) (ht1 : tension i ≤ 16 * 2 ^ 40) (ha0 : 0 ≤ a i)
    (hb0 : (2 : ℝ) / 5 ≤ (b i : ℝ) / 2 ^ 31) (hb1 : b i ≤ 2 ^ 31)
    (hs : surface < (refreshFx low surface tension a b owes previous).getD surface) :
    (tension i : ℝ) / 2 ^ 40 - 1 / 2 ^ 26 ≤
      allowedTension ((a i : ℝ) / 2 ^ 40) ((b i : ℝ) / 2 ^ 31) ((low : ℝ) / 2 ^ 31)
        (((refreshFx low surface tension a b owes previous).getD surface : ℝ) / 2 ^ 40) := by
  refine gfLowCeilingFx_covers low _ _ _ hl ht0 ht1 ha0 hb0 hb1 _ ?_
  refine div_le_div_of_nonneg_right (Int.cast_le.mpr ?_) (by positivity)
  have hi : gfLowCeilingFx low (tension i) (a i) (b i) ≤ deepestFx low surface tension a b :=
    (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  refine hi.trans ?_
  unfold refreshFx at hs ⊢
  set d := deepestFx low surface tension a b
  cases owes with
  | false => simp at hs
  | true =>
    simp only [ite_true] at hs ⊢
    split_ifs at hs ⊢ with h1
    · cases previous with
      | none => simp
      | some e =>
        simp only
        split_ifs with h2
        · simp
        · simpa using h2
    · exact (not_lt.mp h1).trans hs.le

end DecoSpec
