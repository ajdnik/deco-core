import DecoSpec.FixedOxygenLimit

/-! The limit the CNS clock runs against, and one charge to it, in fixed point:
`cns_clock_limit_minutes` and the charge in `accumulate_unchecked`, in
`src/oxygen.rs`.

Past the table the limit is `45 * 2^(-F (p - 1.6))` with `F = 10 log2 (120 / 45)`.
It is within a millisecond of the real one everywhere. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- The end of the CNS table, 1.6 bar as stored. -/
def tableEndFx : ℤ := millibarFx 1600

/-- The continuation past the table, in milliseconds and before the floor, `β`
steps of `2^-40` bar past the end. -/
def continuationFx (β : ℤ) : ℤ :=
  let steps := β * 2 ^ 16
  ((2700000 * exp2Fx (-(steps * 14 + scaleFx steps cnsFallFx)) + 2 ^ 31) / 2 ^ 32 : ℕ)

/-- `cns_clock_limit_minutes`, in milliseconds, for a pressure of at least half a
bar. -/
def cnsClockLimitFx (p : ℤ) : ℤ :=
  if p ≤ tableEndFx then limitFx cnsNodes p
  else max (continuationFx (min (p - tableEndFx) (2 * 2 ^ 40))) 1000

/-- The real limit the clock runs against, table and continuation. -/
noncomputable def cnsLimit (x : ℝ) : ℝ := cnsClockLimit (realLimit cnsNodes x) x

theorem cnsContinuation_exp (x : ℝ) :
    cnsContinuation x = 45 * Real.exp (-(10 * Real.log (8 / 3) * (x - 8 / 5))) := by
  unfold cnsContinuation
  rw [Real.rpow_def_of_pos (by norm_num), show (45 / 120 : ℝ) = (8 / 3)⁻¹ by norm_num, Real.log_inv]
  congr 2; ring

/-- The fall in the exponent, `ln (8/3)` ten times a bar, is just under 9.81. -/
theorem fall_bounds : 0 < 10 * Real.log (8 / 3) ∧ 10 * Real.log (8 / 3) ≤ 981 / 100 := by
  obtain ⟨h1, h2⟩ := log_eight_thirds_certified_bounds
  constructor
  · have : (0 : ℝ) < 980829253011726236856446 / 10 ^ 24 := by norm_num
    linarith
  · have : (980829253011726236856456 : ℝ) / 10 ^ 24 ≤ 981 / 1000 := by norm_num
    linarith

/-- Next to the table's end the continuation is next to 45 minutes. -/
theorem cnsContinuation_near (x : ℝ) (h : |x - 8 / 5| ≤ 1 / 2 ^ 37) :
    |cnsContinuation x - 45| ≤ 1 / 2 ^ 26 := by
  obtain ⟨hF0, hF1⟩ := fall_bounds
  have h1 := exp_close (-(10 * Real.log (8 / 3) * (x - 8 / 5))) 0 (981 / 100 * (1 / 2 ^ 37))
    (by norm_num) (by
      rw [sub_zero, abs_neg, abs_mul, abs_of_pos hF0]
      exact mul_le_mul hF1 h (abs_nonneg _) (by norm_num))
  rw [Real.exp_zero, one_mul] at h1
  rw [cnsContinuation_exp, show ∀ y : ℝ, 45 * y - 45 = 45 * (y - 1) from fun y => by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 45)]
  refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
  norm_num

/-- The computed continuation, up to two bar past the table. -/
theorem continuationFx_error (β : ℤ) (x : ℝ) (h0 : 0 ≤ β) (h2 : β ≤ 2 * 2 ^ 40)
    (hx : |(β : ℝ) / 2 ^ 40 - (x - 8 / 5)| ≤ 1 / 2 ^ 37) :
    |(continuationFx β : ℝ) - 60000 * cnsContinuation x| ≤ 11 / 20 := by
  obtain ⟨hF0, hF1⟩ := fall_bounds
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL := log_two_certified_bounds
  have hf := cnsFallFx_error
  have hsc := scaleFx_error (β * 2 ^ 16) cnsFallFx
  have hβ0 : (0 : ℝ) ≤ β := by exact_mod_cast h0
  have hβ2 : (β : ℝ) / 2 ^ 40 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast h2
  have hs0 := ((scaleFx_range (β * 2 ^ 16) cnsFallFx (by unfold cnsFallFx; norm_num)).1
    (by positivity)).1
  unfold continuationFx
  simp only
  have hle : -(β * 2 ^ 16 * 14 + scaleFx (β * 2 ^ 16) cnsFallFx) ≤ 31 * 2 ^ 56 := by
    have : 0 ≤ β * 2 ^ 16 := by positivity
    linarith
  have hx2 := exp2Fx_error _ hle
  rw [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_mul] at hx2
  rw [Int.cast_mul] at hsc
  generalize scaleFx (β * 2 ^ 16) cnsFallFx = σ at hsc hx2 ⊢
  generalize exp2Fx (-(β * 2 ^ 16 * 14 + σ)) = r at hx2 ⊢
  rw [show (((2 : ℤ) ^ 16 : ℤ) : ℝ) = 2 ^ 16 by norm_num] at hsc hx2
  rw [show ((14 : ℤ) : ℝ) = 14 by norm_num] at hx2
  set g := (cnsFallFx : ℝ) / 2 ^ 64
  set K := 10 * Real.log (8 / 3)
  set L := Real.log 2
  set b := (β : ℝ) / 2 ^ 40
  have hb0 : 0 ≤ b := by positivity
  set y := x - 8 / 5
  -- The exponent.
  have hexp : |-((β : ℝ) * 2 ^ 16 * 14 + σ) / 2 ^ 56 * L - -(K * y)| ≤ 80 / 2 ^ 40 := by
    have a1 : |((σ : ℝ) - β * 2 ^ 16 * g) / 2 ^ 56 * L| ≤ 1 / 2 / 2 ^ 56 * 1 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56), abs_of_pos hL0]
      exact mul_le_mul (div_le_div_of_nonneg_right hsc (by positivity))
        (hL.2.trans (by norm_num)) hL0.le (by positivity)
    have a2 : |b * (14 + g - K / L) * L| ≤ 2 * (1 / 2 ^ 64) * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_pos hL0]
      exact mul_le_mul (mul_le_mul hβ2 hf (abs_nonneg _) (by norm_num))
        (hL.2.trans (by norm_num)) hL0.le (by positivity)
    have a3 : |K * (b - y)| ≤ 981 / 100 * (1 / 2 ^ 37) := by
      rw [abs_mul, abs_of_pos hF0]; exact mul_le_mul hF1 hx (abs_nonneg _) (by norm_num)
    have hKL : K / L * L = K := div_mul_cancel₀ _ hL0.ne'
    rw [show -((β : ℝ) * 2 ^ 16 * 14 + σ) / 2 ^ 56 * L - -(K * y) =
        -((σ - β * 2 ^ 16 * g) / 2 ^ 56 * L) - b * (14 + g - K / L) * L - K * (b - y) by
      simp only [b]; linear_combination (-(β : ℝ) / 2 ^ 40) * hKL]
    rw [← abs_neg] at a1
    refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add a1 a2)) a3)).trans ?_
    norm_num
  have hc := exp_close _ _ _ (by norm_num : (80 : ℝ) / 2 ^ 40 ≤ 1 / 8) hexp
  rw [cnsContinuation_exp]
  change |_ - 60000 * (45 * Real.exp (-(K * y)))| ≤ _
  set E' := Real.exp (-((β : ℝ) * 2 ^ 16 * 14 + σ) / 2 ^ 56 * L)
  set E := Real.exp (-(K * y))
  have hE : E ≤ 2 := by
    have h1 : -(K * y) ≤ 1 / 8 := by
      have := (abs_le.mp hx).2
      have h3 : -y ≤ 1 / 2 ^ 37 := by linarith
      have h4 : K * -y ≤ 981 / 100 * (1 / 2 ^ 37) :=
        (mul_le_mul_of_nonneg_left h3 hF0.le).trans (mul_le_mul_of_nonneg_right hF1 (by positivity))
      have h5 : (981 : ℝ) / 100 * (1 / 2 ^ 37) ≤ 1 / 8 := by norm_num
      linarith
    have h2 := exp_close (1 / 8) 0 (1 / 8) le_rfl (by norm_num)
    rw [Real.exp_zero, one_mul] at h2
    have := (abs_le.mp h2).2
    have : E ≤ Real.exp (1 / 8) := Real.exp_le_exp.mpr h1
    linarith
  have hc' : |E' - E| ≤ 2 * (8 / 7 * (80 / 2 ^ 40)) :=
    hc.trans (mul_le_mul_of_nonneg_right hE (by positivity))
  have hE' : E' / 2 ^ 60 ≤ 3 / 2 ^ 60 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := (abs_le.mp hc').2
    have : (2 : ℝ) * (8 / 7 * (80 / 2 ^ 40)) ≤ 1 := by norm_num
    linarith
  -- The product with 45 minutes, to nearest.
  have hq := natDiv_real (2700000 * r + 2 ^ 31) (2 ^ 32) (by positivity)
  generalize (2700000 * r + 2 ^ 31) / 2 ^ 32 = q at hq ⊢
  cast_powers at hq
  rw [Int.cast_natCast]
  have hq' : |(q : ℝ) - 2700000 * (r / 2 ^ 32)| ≤ 1 / 2 := by
    rw [show (2700000 * (r : ℝ) + 2 ^ 31) / 2 ^ 32 = 2700000 * (r / 2 ^ 32) + 1 / 2 by ring] at hq
    rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
  have h3 : |2700000 * ((r : ℝ) / 2 ^ 32 - E)| ≤
      2700000 * (1 / 2 ^ 33 + 3 / 2 ^ 60 + 2 * (8 / 7 * (80 / 2 ^ 40))) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2700000)]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le _ E' _).trans
      (add_le_add (hx2.trans (add_le_add le_rfl hE')) hc')) (by norm_num)
  rw [show (q : ℝ) - 60000 * (45 * E) = (q - 2700000 * (r / 2 ^ 32)) +
    2700000 * (r / 2 ^ 32 - E) by ring]
  refine ((abs_add_le _ _).trans (add_le_add hq' h3)).trans ?_
  norm_num

/-- `max` with one second moves by no more than its argument. -/
theorem floor_close (a b d : ℝ) (h : |a - 60000 * b| ≤ d) :
    |max a 1000 - 60000 * max (1 / 60) b| ≤ d := by
  have e : 60000 * max (1 / 60) b = max (60000 * b) 1000 := by
    rw [mul_max_of_nonneg _ _ (by norm_num), max_comm]; norm_num
  rw [e]
  exact (abs_max_sub_max_le_abs _ _ _).trans h

/-- The end of the table and past it the table gives 45 minutes; just short of it,
the last segment's line. -/
theorem table_end_near (x : ℝ) (h : |x - 8 / 5| ≤ 1 / 2 ^ 37) :
    |realLimit cnsNodes x - 45| ≤ 1 / 2 ^ 26 := by
  have hs : (1 : ℝ) / 2 ^ 37 ≤ 1 / 1000 := by norm_num
  have h' := abs_le.mp h
  have hx : ∀ y : ℝ, y ≤ 3 / 2 → ¬x ≤ y := fun y hy hc => by linarith [h'.1]
  have hline := (nodeLine_slope (1500, 120) (1600, 45) (by norm_num) (by norm_num) (by norm_num)).2 x
  have hend : realLimit cnsNodes x =
      if x ≤ ((1600 : ℕ) : ℝ) / 1000 then nodeLine (1500, 120) (1600, 45) x else ((45 : ℕ) : ℝ) := by
    simp only [cnsNodes, realLimit, realTable]
    repeat rw [ite_eq_right (hx _ (by norm_num))]
  rw [hend]
  split_ifs
  · rw [show (((1500, 120) : ℕ × ℕ), ((1600, 45) : ℕ × ℕ)).2.2 = 45 from rfl,
      show ((((1600, 45) : ℕ × ℕ).1 : ℕ) : ℝ) / 1000 = 8 / 5 by norm_num] at hline
    have h45 : ((((1600, 45) : ℕ × ℕ).2 : ℕ) : ℝ) = 45 := by norm_num
    rw [h45] at hline
    refine hline.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_)
    norm_num
  · norm_num

/-- The limit the clock runs against is within a millisecond of the real one, at a
real pressure within `2^-38` bar of the stored one. -/
theorem cnsClockLimitFx_error (p : ℤ) (x : ℝ) (hpx : |(p : ℝ) / 2 ^ 40 - x| ≤ 1 / 2 ^ 38) :
    |(cnsClockLimitFx p : ℝ) - 60000 * cnsLimit x| ≤ 1 := by
  have h1600 : ((1600 : ℕ) : ℝ) / 1000 = 8 / 5 := by norm_num
  have htab := (publishedLimits_error p x hpx).1
  have hstr := straddle 1600 p x hpx
  rw [h1600] at hstr
  have hpx' := abs_le.mp hpx
  have hend : |(tableEndFx : ℝ) / 2 ^ 40 - 8 / 5| ≤ 1 / 2 ^ 41 := by
    unfold tableEndFx millibarFx; norm_num [abs_le]
  have hend' := abs_le.mp hend
  have hs : (1 : ℝ) / 2 ^ 38 + 1 / 2 ^ 41 ≤ 1 / 2 ^ 37 := by norm_num
  have h45 : ∀ y : ℝ, |y - 45| ≤ 1 / 2 ^ 26 → max (1 / 60) y = y := fun y hy => by
    have h1 : (1 : ℝ) / 2 ^ 26 ≤ 1 := by norm_num
    exact max_eq_right (by linarith [(abs_le.mp hy).1])
  -- The computed continuation, wherever the pressure is past the end.
  have hcont : tableEndFx < p →
      |((max (continuationFx (min (p - tableEndFx) (2 * 2 ^ 40))) 1000 : ℤ) : ℝ) -
        60000 * max (1 / 60) (cnsContinuation x)| ≤ 11 / 20 := by
    intro hp
    rw [Int.cast_max, Int.cast_ofNat]
    rcases le_total (p - tableEndFx) (2 * 2 ^ 40) with hb | hb
    · rw [min_eq_left hb]
      refine floor_close _ _ _ (continuationFx_error _ x (by omega) hb ?_)
      rw [Int.cast_sub, abs_le]
      constructor <;> linarith [hpx'.1, hpx'.2, hend'.1, hend'.2]
    · -- More than two bar past the end both are at the floor.
      rw [min_eq_right hb]
      have hlow : ∀ y : ℝ, 13 / 5 ≤ y → max (1 / 60) (cnsContinuation y) = 1 / 60 := by
        intro y hy
        refine max_eq_left ((cnsContinuation_antitone (13 / 5) y hy).trans ?_)
        unfold cnsContinuation
        rw [show ((13 / 5 : ℝ) - 8 / 5) / (1 / 10) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have h1 := floor_close _ _ _ (continuationFx_error (2 * 2 ^ 40) (18 / 5) (by norm_num) le_rfl
        (by norm_num))
      have hxl : 13 / 5 ≤ x := by
        have hbR : (2 : ℝ) * 2 ^ 40 ≤ p - tableEndFx := by exact_mod_cast hb
        have h2 : (2 : ℝ) ≤ p / 2 ^ 40 - tableEndFx / 2 ^ 40 := by
          rw [← sub_div, le_div_iff₀ (by positivity)]; exact hbR
        have h3 : (1 : ℝ) / 2 ^ 37 ≤ 1 := by norm_num
        linarith [hpx'.2, hend'.1]
      rw [hlow _ (by norm_num)] at h1
      rw [hlow _ hxl]
      exact h1
  unfold cnsClockLimitFx cnsLimit cnsClockLimit
  split_ifs with hp hx hx
  · exact htab.trans (by norm_num)
  · have hn := hstr (Or.inl ⟨hp, not_le.mp hx⟩)
    have g1 := abs_le.mp (table_end_near x hn)
    have g2 := cnsContinuation_near x hn
    rw [h45 _ g2]
    have g2 := abs_le.mp g2
    have htab := abs_le.mp htab
    have : (1 : ℝ) / 2 ^ 26 * 120000 ≤ 1 / 100 := by norm_num
    rw [abs_le]; constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, htab.1, htab.2]
  · have hn := hstr (Or.inr ⟨not_le.mp hp, hx⟩)
    have g1 := abs_le.mp (table_end_near x hn)
    have g2 := cnsContinuation_near x hn
    have h3 := hcont (not_le.mp hp)
    rw [h45 _ g2] at h3
    have g2 := abs_le.mp g2
    have h3 := abs_le.mp h3
    generalize ((max (continuationFx _) 1000 : ℤ) : ℝ) = v at h3 ⊢
    have : (1 : ℝ) / 2 ^ 26 * 120000 ≤ 1 / 100 := by norm_num
    rw [abs_le]; constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, h3.1, h3.2]
  · exact (hcont (not_le.mp hp)).trans (by norm_num)

/-- A power that is not positive is at most one, to within a step. -/
theorem exp2Fx_nonpos (power : ℤ) (h : power ≤ 0) : exp2Fx power ≤ 2 ^ 34 := by
  have h1 := (abs_le.mp (exp2Fx_error power (by omega))).2
  have hp : (power : ℝ) ≤ 0 := by exact_mod_cast h
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.exp (power / 2 ^ 56 * Real.log 2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hp (by positivity)) hL0.le)
  have h3 : Real.exp (power / 2 ^ 56 * Real.log 2) / 2 ^ 60 ≤ 1 / 2 ^ 60 :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : (1 : ℝ) / 2 ^ 33 + 1 / 2 ^ 60 ≤ 1 := by norm_num
  have h5 : (exp2Fx power : ℝ) / 2 ^ 32 ≤ 4 := by linarith
  rw [div_le_iff₀ (by positivity)] at h5
  have h6 : (exp2Fx power : ℝ) ≤ ((2 ^ 34 : ℕ) : ℝ) := by
    cast_powers; exact h5.trans (by norm_num)
  exact Nat.cast_le.mp h6

theorem cnsClockLimitFx_range (p : ℤ) :
    1000 ≤ cnsClockLimitFx p ∧ cnsClockLimitFx p ≤ 43200000 := by
  have h := cnsLimitFx_range p
  unfold cnsClockLimitFx
  split_ifs
  · omega
  · refine ⟨le_max_right _ _, max_le ?_ (by norm_num)⟩
    unfold continuationFx
    simp only
    have h1 : exp2Fx (-(min (p - tableEndFx) (2 * 2 ^ 40) * 2 ^ 16 * 14 +
        scaleFx (min (p - tableEndFx) (2 * 2 ^ 40) * 2 ^ 16) cnsFallFx)) ≤ 2 ^ 34 := by
      refine exp2Fx_nonpos _ ?_
      have h3 : 0 ≤ min (p - tableEndFx) (2 * 2 ^ 40) * 2 ^ 16 := by
        have : 0 ≤ min (p - tableEndFx) (2 * 2 ^ 40) := le_min (by omega) (by norm_num)
        positivity
      have h4 := ((scaleFx_range _ cnsFallFx (by unfold cnsFallFx; norm_num)).1 h3).1
      omega
    omega

/-! ### One charge -/

/-- `quotient`: whole parts and a fraction of `2^-40`, saturating. -/
def quotientFx (value divisor : ℕ) : ℕ :=
  min (min (value / divisor * 2 ^ 40) (2 ^ 63 - 1) + shareFx (value % divisor) divisor / 2 ^ 24)
    (2 ^ 63 - 1)

/-- Over a divisor below `2^32` it is the exact quotient, rounded down. -/
theorem quotientFx_eq (value divisor : ℕ) (hd : 0 < divisor) (hd1 : divisor < 2 ^ 32)
    (hfit : value * 2 ^ 40 / divisor < 2 ^ 63) :
    quotientFx value divisor = value * 2 ^ 40 / divisor := by
  have hm := Nat.mod_lt value hd
  have hs : shareFx (value % divisor) divisor / 2 ^ 24 = value % divisor * 2 ^ 40 / divisor := by
    unfold shareFx
    rw [ite_eq_right (not_le.mpr hm),
      divideMixed_small _ _ hd1 (Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos 64)),
      Nat.div_div_eq_div_mul, show value % divisor * 2 ^ 64 = value % divisor * 2 ^ 40 * 2 ^ 24 by
        ring, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 24)]
  have he : value * 2 ^ 40 / divisor =
      value / divisor * 2 ^ 40 + value % divisor * 2 ^ 40 / divisor := by
    conv_lhs => rw [← Nat.div_add_mod value divisor]
    rw [show (divisor * (value / divisor) + value % divisor) * 2 ^ 40 =
      value % divisor * 2 ^ 40 + divisor * (value / divisor * 2 ^ 40) by ring,
      Nat.add_mul_div_left _ _ hd, add_comm]
  unfold quotientFx
  rw [hs]
  rw [he] at hfit ⊢
  rw [min_eq_left (by omega), min_eq_left (by omega)]

end DecoSpec
