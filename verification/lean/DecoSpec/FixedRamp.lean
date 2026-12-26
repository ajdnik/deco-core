import DecoSpec.FixedUptake

/-! `HalfTime::ramp_uptake` in `src/fixed.rs`.

Schreiner's equation with the pressure change factored out moves a tissue by
`1 - (1 - e^(-v)) / v` of the change, where `v = ln 2 · t / h`. Under a quarter
of a half-time the code sums that function's own series; past it, it divides
the uptake by `v`. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-- `(1 - e^(-v)) / v`: the share of a steady pressure change still missing. -/
noncomputable def lag (v : ℝ) : ℝ := (1 - Real.exp (-v)) / v

/-- The lag moves no faster than its argument. -/
theorem lag_lipschitz (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : |lag u - lag v| ≤ |u - v| := by
  have key : ∀ a b : ℝ, 0 < a → a ≤ b → 0 ≤ lag a - lag b ∧ lag a - lag b ≤ b - a := by
    intro a b ha hab
    have hb : 0 < b := by linarith
    set d := b - a
    have hd : 0 ≤ d := by simp only [d]; linarith
    have hsplit : Real.exp (-b) = Real.exp (-a) * Real.exp (-d) := by
      rw [← Real.exp_add]; congr 1; simp only [d]; ring
    set A := Real.exp (-a)
    set D := Real.exp (-d)
    have hA0 : 0 < A := Real.exp_pos _
    have hA1 : A ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hD1 : D ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hAl : 1 - a ≤ A := by have := Real.add_one_le_exp (-a); linarith
    have hDl : 1 - d ≤ D := by have := Real.add_one_le_exp (-d); linarith
    -- `D (1 + d) ≤ 1` and `A (1 + a) ≤ 1`, from `1 + x ≤ e^x`.
    have hDu : D * (1 + d) ≤ 1 := by
      have := Real.add_one_le_exp d
      have hm : D * Real.exp d = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-d)]
    have hAu : A * (1 + a) ≤ 1 := by
      have := Real.add_one_le_exp a
      have hm : A * Real.exp a = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    -- `1 - e^(-d) ≥ d e^(-d) ≥ d (1 - d)`.
    have hD2 : d * (1 - d) ≤ 1 - D := by nlinarith
    have hform : lag a - lag b = (d * (1 - A) - a * A * (1 - D)) / (a * b) := by
      unfold lag; rw [hsplit]
      have : b = a + d := by simp only [d]; ring
      rw [this] at hb ⊢
      field_simp
      ring
    rw [hform]
    have hab0 : 0 < a * b := mul_pos ha hb
    constructor
    · refine div_nonneg ?_ hab0.le
      have h1 : a * A * (1 - D) ≤ a * A * d :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    · rw [div_le_iff₀ hab0]
      have h1 : a * A * (d * (1 - d)) ≤ a * A * (1 - D) :=
        mul_le_mul_of_nonneg_left hD2 (by positivity)
      have h2 : a * A * (d * d) ≤ a * (d * d) := by
        have : a * A ≤ a := mul_le_of_le_one_right ha.le hA1
        exact mul_le_mul_of_nonneg_right this (by positivity)
      -- `1 - A - a A ≤ a - a A ≤ a^2`.
      have h3 : d * (1 - A - a * A) ≤ d * (a * a) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hd
      have h4 : d * (a * b) = d * (a * a) + a * (d * d) := by simp only [d]; ring
      rw [h4]; linarith
  rcases le_total u v with h | h
  · obtain ⟨h1, h2⟩ := key u v hu h
    rw [abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]; exact h2
  · obtain ⟨h1, h2⟩ := key v u hv h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_of_nonneg (by linarith)]; exact h2

/-- `ramp_series`: `1 - (1 - e^(-y)) / y`. -/
def rampSeries (y : ℕ) : ℕ := horner y invFactorial

theorem rampSeries_error (y : ℕ) (hy0 : 0 < y) (hy : (y : ℝ) / 2 ^ 64 ≤ 9 / 50) :
    |(rampSeries y : ℝ) / 2 ^ 64 - (1 - lag (y / 2 ^ 64))| ≤ 6 / 2 ^ 64 := by
  have hy' : y < 2 ^ 64 := by
    have h : (y : ℝ) < 2 ^ 64 := by
      rw [div_le_iff₀ (by positivity)] at hy
      have : (0 : ℝ) < 2 ^ 64 := by positivity
      linarith
    have h' : (y : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by cast_powers; exact h
    exact Nat.cast_lt.mp h'
  have hh := horner_error y (hy.trans (by norm_num)) hy' invFactorial realInvFactorial
    invFactorial_error invFactorial_sorted
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy0
  have hu0 : (0 : ℝ) < y / 2 ^ 64 := by positivity
  have hexp := Real.exp_bound (x := -((y : ℝ) / 2 ^ 64))
    (by rw [abs_neg, abs_of_pos hu0]; linarith) (n := 13) (by norm_num)
  rw [abs_neg, abs_of_pos hu0] at hexp
  unfold rampSeries lag
  have hrem : ((y : ℝ) / 2 ^ 64) ^ 12 * (((13 : ℕ).succ : ℝ) / ((13 : ℕ).factorial * (13 : ℕ))) ≤
      4 / 2 ^ 64 := by
    calc _ ≤ (9 / 50 : ℝ) ^ 12 * (((13 : ℕ).succ : ℝ) / ((13 : ℕ).factorial * (13 : ℕ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0.le hy 12) (by positivity)
      _ ≤ 4 / 2 ^ 64 := by norm_num [Nat.factorial]
  generalize hS : (2 : ℝ) ^ 64 = S at *
  have hS0 : 0 < S := by rw [← hS]; positivity
  set u := (y : ℝ) / S
  have hpoly : ∑ m ∈ Finset.range 13, (-u) ^ m / (m.factorial : ℝ) =
      1 - u + u * realHorner u realInvFactorial := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, realInvFactorial,
      realHorner, Nat.factorial]
    push_cast
    ring
  rw [hpoly] at hexp
  set H := realHorner u realInvFactorial
  set c := ((13 : ℕ).succ : ℝ) / ((13 : ℕ).factorial * (13 : ℕ))
  have hq : |(Real.exp (-u) - (1 - u + u * H)) / u| ≤ 4 / S := by
    rw [abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
    calc _ ≤ u ^ 13 * c := hexp
      _ = u ^ 12 * c * u := by ring
      _ ≤ 4 / S * u := mul_le_mul_of_nonneg_right hrem hu0.le
  calc |(horner y invFactorial : ℝ) / S - (1 - (1 - Real.exp (-u)) / u)|
      = |((horner y invFactorial : ℝ) / S - H) - (Real.exp (-u) - (1 - u + u * H)) / u| := by
        congr 1; field_simp; ring
    _ ≤ 2 / S + 4 / S := (abs_sub _ _).trans (add_le_add hh hq)
    _ = 6 / S := by ring

/-- The uptake times the half-time over `ln 2`, in milliseconds with 64
fractional bits, as the code assembles it from two words. -/
def lagMillis (uptake h : ℕ) : ℕ := uptake * h + uptake * h * invLn2Fx / 2 ^ 64

/-- The code's word-by-word sum, with its two carries, is that number. -/
theorem lagMillis_words (x c : ℕ) :
    let ms := x / 2 ^ 64
    let fraction := x % 2 ^ 64
    let extraMs := ms * c / 2 ^ 64
    let sum := ms * c % 2 ^ 64 + fraction * c / 2 ^ 64
    let total := fraction + sum % 2 ^ 64
    (ms + extraMs + sum / 2 ^ 64 + total / 2 ^ 64) * 2 ^ 64 + total % 2 ^ 64 =
      x + x * c / 2 ^ 64 := by
  intro ms fraction extraMs sum total
  have hx : x * c = 2 ^ 64 * (ms * c) + fraction * c := by
    conv_lhs => rw [← Nat.div_add_mod x (2 ^ 64)]
    simp only [ms, fraction]; ring
  have hd : x * c / 2 ^ 64 = ms * c + fraction * c / 2 ^ 64 := by
    rw [hx, Nat.mul_add_div (Nat.two_pow_pos 64)]
  rw [hd]
  simp only [total, sum, extraMs, ms, fraction]
  generalize x / 2 ^ 64 * c = p
  generalize x % 2 ^ 64 * c / 2 ^ 64 = q
  omega

/-- `HalfTime::ramp_uptake`. -/
def rampOf (t h : ℕ) : ℕ :=
  if t * reciprocal h < 2 ^ 62 then rampSeries (mulFraction (t * reciprocal h) ln2Fx)
  else (2 ^ 64 - 1) - divideMixed (lagMillis (uptakeOf t h) h) t

/-- Past a sixth, at least a twenty-fifth of a steady change has arrived. -/
theorem lag_le (v : ℝ) (hv : 17 / 100 ≤ v) : lag v ≤ 97 / 100 := by
  have hv0 : 0 < v := by linarith
  unfold lag
  rw [div_le_iff₀ hv0]
  set E := Real.exp (-(v / 2))
  have hE : Real.exp (-v) = E * E := by rw [← Real.exp_add]; congr 1; ring
  have h1 : 1 - v / 2 ≤ E := by have := Real.add_one_le_exp (-(v / 2)); linarith
  have hE0 : 0 < E := Real.exp_pos _
  have h2 : E * (1 + v / 2) ≤ 1 := by
    have := Real.add_one_le_exp (v / 2)
    have hm : E * Real.exp (v / 2) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h3 : E ≤ 93 / 100 := by nlinarith
  rw [hE]
  nlinarith

theorem lag_nonneg (v : ℝ) (hv : 0 < v) : 0 ≤ lag v :=
  div_nonneg (by have := Real.exp_le_one_iff.mpr (by linarith : -v ≤ 0); linarith) hv.le

theorem log_two_rough : 69 / 100 ≤ Real.log 2 ∧ Real.log 2 ≤ 7 / 10 :=
  ⟨le_trans (by norm_num) log_two_certified_bounds.1,
    log_two_certified_bounds.2.trans (by norm_num)⟩

/-- Under a quarter of a half-time. -/
private theorem rampOf_series_error (t h : ℕ) (ht : 1 ≤ t) (hh : 0 < h) (hh1 : h ≤ 2 ^ 26)
    (hsmall : t * reciprocal h < 2 ^ 62) :
    |(rampSeries (mulFraction (t * reciprocal h) ln2Fx) : ℝ) / 2 ^ 64 -
      (1 - lag (t / h * Real.log 2))| ≤ ((t : ℝ) + 8) / 2 ^ 64 := by
  obtain ⟨hc1, hc2⟩ := reciprocal_count t h hh
  have hP := mulFraction_real (t * reciprocal h) ln2Fx
  have hln := ln2Fx_error
  obtain ⟨hL1, hL2⟩ := log_two_rough
  have hL0 : 0 < Real.log 2 := by linarith
  -- The series argument is not zero.
  have hr : 2 ^ 37 ≤ reciprocal h := by
    unfold reciprocal
    rw [Nat.le_div_iff_mul_le hh]
    calc 2 ^ 37 * h ≤ 2 ^ 37 * 2 ^ 26 := Nat.mul_le_mul_left _ hh1
      _ ≤ 2 ^ 64 - 1 := by norm_num
  have hy0 : 0 < mulFraction (t * reciprocal h) ln2Fx := by
    unfold mulFraction
    refine Nat.div_pos ?_ (Nat.two_pow_pos 64)
    calc 2 ^ 64 ≤ 1 * 2 ^ 37 * ln2Fx := by unfold ln2Fx; norm_num
      _ ≤ t * reciprocal h * ln2Fx := Nat.mul_le_mul_right _ (Nat.mul_le_mul ht hr)
  have hPs : ((t * reciprocal h : ℕ) : ℝ) / 2 ^ 64 ≤ 1 / 4 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hsmall.le
    rw [Nat.cast_pow] at h
    calc _ ≤ ((2 : ℕ) : ℝ) ^ 62 / 2 ^ 64 := div_le_div_of_nonneg_right h (by positivity)
      _ = 1 / 4 := by norm_num
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  rw [Nat.cast_mul] at hP hPs
  have hser := rampSeries_error (mulFraction (t * reciprocal h) ln2Fx) hy0
  have hyR : (0 : ℝ) < mulFraction (t * reciprocal h) ln2Fx := by exact_mod_cast hy0
  set y := (mulFraction (t * reciprocal h) ln2Fx : ℝ)
  have hx'0 : (0 : ℝ) ≤ t * reciprocal h / 2 ^ 64 := by positivity
  have hyx : |y / 2 ^ 64 - t * reciprocal h / 2 ^ 64 * Real.log 2| ≤ 2 / 2 ^ 64 := by
    generalize hS : (2 : ℝ) ^ 64 = S at *
    have hS0 : 0 < S := by rw [← hS]; positivity
    set x' := (t : ℝ) * reciprocal h / S
    have h1 : |y / S - x' * (ln2Fx / S)| ≤ 1 / S := by
      rw [show y / S - x' * (ln2Fx / S) = (y - t * reciprocal h * ln2Fx / S) / S by
        simp only [x']; field_simp, abs_div, abs_of_pos hS0]
      refine div_le_div_of_nonneg_right ?_ hS0.le
      rw [abs_le]; constructor <;> linarith [hP.1, hP.2]
    have h2 : |x' * (ln2Fx / S - Real.log 2)| ≤ 1 * (1 / S) := by
      rw [abs_mul, abs_of_nonneg hx'0]
      exact mul_le_mul (by linarith) hln (abs_nonneg _) (by norm_num)
    calc _ = |(y / S - x' * (ln2Fx / S)) + x' * (ln2Fx / S - Real.log 2)| := by congr 1; ring
      _ ≤ 1 / S + 1 * (1 / S) := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 / S := by ring
  have hy5 : y / 2 ^ 64 ≤ 9 / 50 := by
    have h1 := (abs_le.mp hyx).2
    have h2 : (2 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    have h3 : (t : ℝ) * reciprocal h / 2 ^ 64 * Real.log 2 ≤ 1 / 4 * (7 / 10) :=
      mul_le_mul hPs hL2 hL0.le (by norm_num)
    linarith
  have hser := hser hy5
  have hlip := lag_lipschitz (y / 2 ^ 64) (t / h * Real.log 2) (by positivity) (by positivity)
  generalize hS : (2 : ℝ) ^ 64 = S at *
  have hS0 : 0 < S := by rw [← hS]; positivity
  have hd : |y / S - t / h * Real.log 2| ≤ 2 / S + t / S := by
    have h1 : |t * reciprocal h / S * Real.log 2 - t / h * Real.log 2| ≤ t / S := by
      rw [← sub_mul, abs_mul, abs_of_pos hL0, abs_sub_comm, abs_of_nonneg (by linarith)]
      have : 0 ≤ (t : ℝ) / S := by positivity
      nlinarith
    exact (abs_sub_le _ _ _).trans (add_le_add hyx h1)
  calc |(rampSeries (mulFraction (t * reciprocal h) ln2Fx) : ℝ) / S -
        (1 - lag (t / h * Real.log 2))|
      = |((rampSeries (mulFraction (t * reciprocal h) ln2Fx) : ℝ) / S - (1 - lag (y / S))) -
          (lag (y / S) - lag (t / h * Real.log 2))| := by congr 1; ring
    _ ≤ 6 / S + (2 / S + t / S) := (abs_sub _ _).trans (add_le_add hser (hlip.trans hd))
    _ = ((t : ℝ) + 8) / S := by ring

/-- Past a quarter of a half-time, before the division: the quotient the code
approximates is close to the lag. -/
private theorem lagMillis_error (t h : ℕ) (ht : 1 ≤ t) (hh : 0 < h)
    (hbig : 2 ^ 62 ≤ t * reciprocal h) :
    |(lagMillis (uptakeOf t h) h : ℝ) / t / 2 ^ 64 - lag (t / h * Real.log 2)| ≤
      (6 * (t : ℝ) + 60) / 2 ^ 64 ∧ (h : ℝ) / t ≤ 4 := by
  obtain ⟨hc1, -⟩ := reciprocal_count t h hh
  obtain ⟨hUlt, hU⟩ := uptakeOf_error t h hh
  have hinv := invLn2Fx_error
  obtain ⟨hL1, hL2⟩ := log_two_rough
  have hL0 : 0 < Real.log 2 := by linarith
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htp : (0 : ℝ) < t := by linarith
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hx : (1 : ℝ) / 4 ≤ t / h := by
    have h := (Nat.cast_le (α := ℝ)).mpr hbig
    rw [Nat.cast_pow, Nat.cast_mul] at h
    refine le_trans ?_ hc1
    calc (1 : ℝ) / 4 = ((2 : ℕ) : ℝ) ^ 62 / 2 ^ 64 := by norm_num
      _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
  have hht : (h : ℝ) / t ≤ 4 := by
    rw [div_le_iff₀ htp]; rw [le_div_iff₀ hhR] at hx; linarith
  refine ⟨?_, hht⟩
  have hM := natDiv_real (uptakeOf t h * h * invLn2Fx) (2 ^ 64) (Nat.two_pow_pos 64)
  unfold lagMillis
  rw [Nat.cast_add, Nat.cast_mul (uptakeOf t h)]
  rw [Nat.cast_mul, Nat.cast_mul] at hM
  have hU1 : (uptakeOf t h : ℝ) / 2 ^ 64 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h := (Nat.cast_le (α := ℝ)).mpr hUlt.le; cast_powers at h; exact h
  have hU0 : (0 : ℝ) ≤ (uptakeOf t h : ℝ) / 2 ^ 64 := by positivity
  generalize uptakeOf t h * h * invLn2Fx / 2 ^ 64 = m at hM ⊢
  cast_powers at hM
  set U := (uptakeOf t h : ℝ)
  set c := (invLn2Fx : ℝ)
  generalize hS : (2 : ℝ) ^ 64 = S at *
  have hS1 : 1 ≤ S := by rw [← hS]; norm_num
  have hS0 : 0 < S := by linarith
  set w := (h : ℝ) / t
  have hw0 : 0 < w := by positivity
  set E := 1 - Real.exp (-(t / h * Real.log 2))
  have hlag : lag (t / h * Real.log 2) = E * w * (1 / Real.log 2) := by
    unfold lag; simp only [w, E]; field_simp
  rw [hlag]
  have hI : 1 / Real.log 2 ≤ 3 / 2 := by rw [div_le_iff₀ hL0]; linarith
  have hI0 : 0 < 1 / Real.log 2 := by positivity
  have h1 : |(m - U * h * c / S) / t / S| ≤ 1 / S := by
    rw [abs_div, abs_div, abs_of_pos hS0, abs_of_pos htp]
    refine div_le_div_of_nonneg_right ?_ hS0.le
    rw [div_le_iff₀ htp, one_mul]
    refine le_trans ?_ htR
    rw [abs_le]; constructor <;> linarith [hM.1, hM.2]
  have h2 : |(U / S - E) * w * (1 / Real.log 2)| ≤ (t + 8) / S * 4 * (3 / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos hw0, abs_of_pos hI0]
    exact mul_le_mul (mul_le_mul hU hht hw0.le (by positivity)) hI hI0.le (by positivity)
  have h3 : |U / S * w * (1 + c / S - 1 / Real.log 2)| ≤ 1 * 4 * (1 / S) := by
    rw [abs_mul, abs_mul, abs_of_pos hw0, abs_of_nonneg hU0]
    exact mul_le_mul (mul_le_mul hU1 hht hw0.le (by norm_num)) hinv (abs_nonneg _) (by norm_num)
  calc |(U * h + m) / t / S - E * w * (1 / Real.log 2)|
      = |(m - U * h * c / S) / t / S + (U / S - E) * w * (1 / Real.log 2) +
          U / S * w * (1 + c / S - 1 / Real.log 2)| := by
        congr 1; simp only [w]; field_simp; ring
    _ ≤ 1 / S + (t + 8) / S * 4 * (3 / 2) + 1 * 4 * (1 / S) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = (6 * (t : ℝ) + 53) / S := by ring
    _ ≤ (6 * (t : ℝ) + 60) / S := div_le_div_of_nonneg_right (by linarith) hS0.le

/-- Past a quarter of a half-time the lag is shorter than the duration, so the
division in `ramp_uptake` gives a share below one. This holds for every duration
and every half-time that fits a `u32`. -/
theorem lagMillis_lt (t h : ℕ) (ht : 1 ≤ t) (hh : 0 < h) (hh1 : h < 2 ^ 32)
    (hbig : 2 ^ 62 ≤ t * reciprocal h) :
    lagMillis (uptakeOf t h) h < t * 2 ^ 64 := by
  by_cases ht1 : t ≤ 2 ^ 50
  · have htp : (0 : ℝ) < t := by exact_mod_cast ht
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    obtain ⟨herr, hht⟩ := lagMillis_error t h ht hh hbig
    obtain ⟨hL1, -⟩ := log_two_rough
    have hx : (1 : ℝ) / 4 ≤ t / h := by
      rw [le_div_iff₀ hhR]; rw [div_le_iff₀ htp] at hht; linarith
    have hlag := lag_le (t / h * Real.log 2) (by nlinarith)
    have ht50 : (t : ℝ) ≤ 2 ^ 50 := by
      have h := (Nat.cast_le (α := ℝ)).mpr ht1; cast_powers at h; exact h
    have hε : (6 * (t : ℝ) + 60) / 2 ^ 64 ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      calc 6 * (t : ℝ) + 60 ≤ 6 * 2 ^ 50 + 60 := by linarith
        _ ≤ 1 / 100 * 2 ^ 64 := by norm_num
    have hMR : (lagMillis (uptakeOf t h) h : ℝ) / t / 2 ^ 64 ≤ 98 / 100 := by
      linarith [(abs_le.mp herr).2]
    have h1 : (lagMillis (uptakeOf t h) h : ℝ) < t * 2 ^ 64 := by
      rw [div_div, div_le_iff₀ (by positivity)] at hMR
      have : (0 : ℝ) < t * 2 ^ 64 := by positivity
      linarith
    have h2 : ((lagMillis (uptakeOf t h) h : ℕ) : ℝ) < ((t * 2 ^ 64 : ℕ) : ℝ) := by
      cast_powers; exact h1
    exact Nat.cast_lt.mp h2
  · -- The lag is at most twice the half-time, which is far less.
    have h1 : uptakeOf t h * h ≤ 2 ^ 64 * 2 ^ 32 :=
      Nat.mul_le_mul (uptakeOf_error t h hh).1.le hh1.le
    have h2 : uptakeOf t h * h * invLn2Fx / 2 ^ 64 ≤ uptakeOf t h * h :=
      mulFraction_le _ _ (by unfold invLn2Fx; norm_num)
    unfold lagMillis
    omega

/-- The computed share of a steady pressure change is within
`(7 t + 70) / 2^64` of the real one, for any duration up to `2^50` milliseconds
and any half-time up to `2^26` (eighteen hours). -/
theorem rampOf_error (t h : ℕ) (ht : 1 ≤ t) (ht1 : t ≤ 2 ^ 50) (hh : 0 < h) (hh1 : h ≤ 2 ^ 26) :
    rampOf t h < 2 ^ 64 ∧
      |(rampOf t h : ℝ) / 2 ^ 64 - (1 - lag (t / h * Real.log 2))| ≤
        (7 * (t : ℝ) + 70) / 2 ^ 64 := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htp : (0 : ℝ) < t := by linarith
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  unfold rampOf
  split_ifs with hsmall
  · refine ⟨?_, ?_⟩
    · unfold rampSeries
      have := horner_lt (mulFraction (t * reciprocal h) ln2Fx) ?_ 11
      · simpa [invFactorial] using this
      · exact (mulFraction_le _ _ (by unfold ln2Fx; norm_num)).trans_lt
          (hsmall.trans (by norm_num))
    · exact (rampOf_series_error t h ht hh hh1 hsmall).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · refine ⟨(Nat.sub_le _ _).trans_lt (by norm_num), ?_⟩
    push Not at hsmall
    obtain ⟨herr, hht⟩ := lagMillis_error t h ht hh hsmall
    obtain ⟨hL1, hL2⟩ := log_two_rough
    have hx : (1 : ℝ) / 4 ≤ t / h := by
      rw [le_div_iff₀ hhR]; rw [div_le_iff₀ htp] at hht; linarith
    have hv : 17 / 100 ≤ (t : ℝ) / h * Real.log 2 := by nlinarith
    have hlag1 := lag_le _ hv
    have hlag0 := lag_nonneg (t / h * Real.log 2) (by linarith)
    set lg := lag (t / h * Real.log 2)
    have ht50 : (t : ℝ) ≤ 2 ^ 50 := by
      have h := (Nat.cast_le (α := ℝ)).mpr ht1; cast_powers at h; exact h
    have hεs : (6 * (t : ℝ) + 60) / 2 ^ 64 ≤ 1 / 100 := by
      rw [div_le_iff₀ (by positivity)]
      calc 6 * (t : ℝ) + 60 ≤ 6 * 2 ^ 50 + 60 := by linarith
        _ ≤ 1 / 100 * 2 ^ 64 := by norm_num
    -- The lag in milliseconds is below the duration.
    have hMR : (lagMillis (uptakeOf t h) h : ℝ) / t / 2 ^ 64 ≤ 98 / 100 := by
      linarith [(abs_le.mp herr).2]
    have hMt := lagMillis_lt t h ht hh (hh1.trans_lt (by norm_num)) hsmall
    -- It is at most `2^27` milliseconds, whatever the duration.
    have hM27 : lagMillis (uptakeOf t h) h ≤ 2 ^ 27 * 2 ^ 64 := by
      have hU := (uptakeOf_error t h hh).1
      have h1 : uptakeOf t h * h ≤ 2 ^ 64 * 2 ^ 26 := Nat.mul_le_mul hU.le hh1
      have h2 : uptakeOf t h * h * invLn2Fx / 2 ^ 64 ≤ uptakeOf t h * h :=
        mulFraction_le _ _ (by unfold invLn2Fx; norm_num)
      unfold lagMillis
      calc _ ≤ 2 ^ 64 * 2 ^ 26 + 2 ^ 64 * 2 ^ 26 := Nat.add_le_add h1 (h2.trans h1)
        _ = 2 ^ 27 * 2 ^ 64 := by norm_num
    have hq : |(divideMixed (lagMillis (uptakeOf t h) h) t : ℝ) / 2 ^ 64 -
        (lagMillis (uptakeOf t h) h : ℝ) / t / 2 ^ 64| ≤ ((t : ℝ) + 2) / 2 ^ 64 := by
      set M := lagMillis (uptakeOf t h) h
      have hbound : |(divideMixed M t : ℝ) - (M : ℝ) / t| ≤ (t : ℝ) + 2 := by
        by_cases hsm : t < 2 ^ 32
        · rw [divideMixed_small M t hsm hMt]
          have := natDiv_real M t (by omega)
          rw [abs_le]; constructor <;> linarith [this.1, this.2]
        · push Not at hsm
          obtain ⟨-, hup, hlo⟩ := divideMixed_error M t (by omega) hMt
          obtain ⟨hd32, hd31, -⟩ := mixedShift_spec t
          have hs0 : mixedShift t ≠ 0 := by
            intro h0; rw [h0, pow_zero, Nat.div_one] at hd32; omega
          have hd31 : 2 ^ 31 ≤ t / 2 ^ mixedShift t :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (hd31 hs0)
          have hlt : M / 2 ^ mixedShift t / 2 ^ 64 < t / 2 ^ mixedShift t := by
            refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (by norm_num : 2 ^ 27 < 2 ^ 31) hd31)
            calc M / 2 ^ mixedShift t / 2 ^ 64 ≤ M / 2 ^ 64 :=
                  Nat.div_le_div_right (Nat.div_le_self _ _)
              _ ≤ 2 ^ 27 := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hM27)
          have hlo := hlo hlt
          -- `M / t` is at most `2^59`, so a part in `2^30` of it is under `t`.
          have ht32 : (2 : ℝ) ^ 32 ≤ t := by
            have h := (Nat.cast_le (α := ℝ)).mpr hsm; cast_powers at h; exact h
          have hM27R : (M : ℝ) ≤ 2 ^ 27 * 2 ^ 64 := by
            have h := (Nat.cast_le (α := ℝ)).mpr hM27; cast_powers at h; exact h
          have hrel : (M : ℝ) / t / 2 ^ 30 ≤ t := by
            rw [div_div, div_le_iff₀ (by positivity)]
            calc (M : ℝ) ≤ 2 ^ 27 * 2 ^ 64 := hM27R
              _ ≤ 2 ^ 32 * (2 ^ 32 * 2 ^ 30) := by norm_num
              _ ≤ t * (t * 2 ^ 30) := by gcongr
          rw [abs_le]; constructor <;> linarith
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
      exact div_le_div_of_nonneg_right hbound (by positivity)
    have hqle : divideMixed (lagMillis (uptakeOf t h) h) t ≤ 2 ^ 64 - 1 := by
      have h1 : (divideMixed (lagMillis (uptakeOf t h) h) t : ℝ) / 2 ^ 64 ≤ 99 / 100 := by
        have h2 := (abs_le.mp hq).2
        have h3 : ((t : ℝ) + 2) / 2 ^ 64 ≤ (6 * (t : ℝ) + 60) / 2 ^ 64 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have h2 : (divideMixed (lagMillis (uptakeOf t h) h) t : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by
        cast_powers
        rw [div_le_iff₀ (by positivity)] at h1
        have : (0 : ℝ) < 2 ^ 64 := by positivity
        linarith
      exact Nat.le_sub_one_of_lt (Nat.cast_lt.mp h2)
    rw [Nat.cast_sub hqle, Nat.cast_sub Nat.one_le_two_pow]
    cast_powers
    set q := (divideMixed (lagMillis (uptakeOf t h) h) t : ℝ)
    set r := (lagMillis (uptakeOf t h) h : ℝ) / t
    have hS0 : (0 : ℝ) < 2 ^ 64 := by positivity
    generalize (2 : ℝ) ^ 64 = S at *
    calc |(S - 1 - q) / S - (1 - lg)| = |-(1 / S) - (q / S - r / S) - (r / S - lg)| := by
          congr 1; field_simp; ring
      _ ≤ 1 / S + (t + 2) / S + (6 * t + 60) / S := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ hq)) herr)
          rw [abs_neg, abs_of_pos (by positivity)]
      _ = (7 * (t : ℝ) + 63) / S := by ring
      _ ≤ (7 * (t : ℝ) + 70) / S := div_le_div_of_nonneg_right (by linarith) hS0.le

end DecoSpec
