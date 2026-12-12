import DecoSpec.Kinetics

/-! Absolute forward-error accounting for the two Rust interpolation branches.
The real variables es/ec/em/ea are signed operation residuals. Their bounds are
hypotheses, not axioms asserting that Rust or libm has been verified. -/
namespace DecoSpec

/-- Exact interpolation at a given decay factor. -/
noncomputable def exactInterpolation (initial inspired decay : ℝ) : ℝ :=
  inspired + (initial - inspired) * decay

/-- Rust branch shape, with one additive residual per rounded operation. -/
noncomputable def roundedInterpolation
    (initial inspired decay es ec em ea : ℝ) : ℝ :=
  if 1 / 2 < decay then
    initial + ((inspired - initial + es) * (1 - decay + ec) + em) + ea
  else
    inspired + ((initial - inspired + es) * decay + em) + ea

private theorem abs_four (a b c d : ℝ) :
    |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith [abs_add (a + b + c) d, abs_add (a + b) c, abs_add a b]

private theorem abs_five (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  linarith [abs_add (a + b + c + d) e, abs_four a b c d]

/-- Decay-factor error is amplified only by the endpoint tension difference. -/
theorem interpolation_decay_sensitivity (initial inspired computed exact : ℝ) :
    |exactInterpolation initial inspired computed - exactInterpolation initial inspired exact| =
      |initial - inspired| * |computed - exact| := by
  rw [show exactInterpolation initial inspired computed - exactInterpolation initial inspired exact =
    (initial - inspired) * (computed - exact) by unfold exactInterpolation; ring]
  exact abs_mul _ _

/-- Lower-decay branch: subtraction residual is attenuated by at least one half. -/
theorem interpolation_low_error (initial inspired computed exact es em ea eps delta : ℝ)
    (heps : 0 ≤ eps) (hd0 : 0 ≤ computed) (hd1 : computed ≤ 1 / 2)
    (hspan : |initial - inspired| ≤ 16) (hdecay : |computed - exact| ≤ delta)
    (hs : |es| ≤ eps) (hm : |em| ≤ eps) (ha : |ea| ≤ eps) :
    |(inspired + ((initial - inspired + es) * computed + em) + ea) -
      exactInterpolation initial inspired exact| ≤ 16 * delta + 5 / 2 * eps := by
  have h0 : |(initial - inspired) * (computed - exact)| ≤ 16 * delta := by
    rw [abs_mul]
    exact mul_le_mul hspan hdecay (abs_nonneg _) (by norm_num)
  have h1 : |es * computed| ≤ eps * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hd0]
    exact mul_le_mul hs hd1 hd0 heps
  rw [show (inspired + ((initial - inspired + es) * computed + em) + ea) -
      exactInterpolation initial inspired exact =
      (initial - inspired) * (computed - exact) + es * computed + em + ea by
        unfold exactInterpolation; ring]
  have h := abs_four ((initial - inspired) * (computed - exact)) (es * computed) em ea
  linarith

/-- Upper-decay branch also accounts for rounding the complement `1-decay`. -/
theorem interpolation_high_error (initial inspired computed exact es ec em ea eps delta : ℝ)
    (heps : 0 ≤ eps) (hd0 : 1 / 2 ≤ computed) (hd1 : computed ≤ 1)
    (hspan : |initial - inspired| ≤ 16) (hdecay : |computed - exact| ≤ delta)
    (hs : |es| ≤ eps) (hc : |ec| ≤ eps) (hm : |em| ≤ eps) (ha : |ea| ≤ eps) :
    |(initial + ((inspired - initial + es) * (1 - computed + ec) + em) + ea) -
      exactInterpolation initial inspired exact| ≤
      16 * delta + 37 / 2 * eps + eps ^ 2 := by
  have hspan' : |inspired - initial| ≤ 16 := by simpa only [abs_sub_comm] using hspan
  have hdecay' : |exact - computed| ≤ delta := by simpa only [abs_sub_comm] using hdecay
  have h0 : |(inspired - initial) * (exact - computed)| ≤ 16 * delta := by
    rw [abs_mul]
    exact mul_le_mul hspan' hdecay' (abs_nonneg _) (by norm_num)
  have hc0 : 0 ≤ 1 - computed := by linarith
  have hc1 : 1 - computed ≤ 1 / 2 := by linarith
  have h1 : |es * (1 - computed)| ≤ eps * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hs hc1 hc0 heps
  have hsum : |inspired - initial + es| ≤ 16 + eps := by
    linarith [abs_add (inspired - initial) es]
  have h2 : |(inspired - initial + es) * ec| ≤ (16 + eps) * eps := by
    rw [abs_mul]
    exact mul_le_mul hsum hc (abs_nonneg _) (by linarith)
  rw [show (initial + ((inspired - initial + es) * (1 - computed + ec) + em) + ea) -
      exactInterpolation initial inspired exact =
      (inspired - initial) * (exact - computed) + es * (1 - computed) +
        (inspired - initial + es) * ec + em + ea by unfold exactInterpolation; ring]
  have h := abs_five ((inspired - initial) * (exact - computed))
    (es * (1 - computed)) ((inspired - initial + es) * ec) em ea
  nlinarith

/-- Both Rust branch shapes satisfy one explicit absolute-error contract. -/
theorem interpolation_rounding_bound (initial inspired computed exact es ec em ea eps delta : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (heps : 0 ≤ eps) (hd0 : 0 ≤ computed) (hd1 : computed ≤ 1)
    (hdecay : |computed - exact| ≤ delta)
    (hs : |es| ≤ eps) (hc : |ec| ≤ eps) (hm : |em| ≤ eps) (ha : |ea| ≤ eps) :
    |roundedInterpolation initial inspired computed es ec em ea -
      exactInterpolation initial inspired exact| ≤ 16 * delta + 37 / 2 * eps + eps ^ 2 := by
  have hspan : |initial - inspired| ≤ 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold roundedInterpolation
  split_ifs with h
  · exact interpolation_high_error initial inspired computed exact es ec em ea eps delta
      heps (le_of_lt h) hd1 hspan hdecay hs hc hm ha
  · have hlo := interpolation_low_error initial inspired computed exact es em ea eps delta
      heps hd0 (le_of_not_gt h) hspan hdecay hs hm ha
    nlinarith [sq_nonneg eps]

/-- Connect the error ledger to the previously checked real Haldane equation. -/
theorem haldane_rounding_bound (initial inspired k t computed es ec em ea eps delta : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (heps : 0 ≤ eps) (hd0 : 0 ≤ computed) (hd1 : computed ≤ 1)
    (hdecay : |computed - Real.exp (-k * t)| ≤ delta)
    (hs : |es| ≤ eps) (hc : |ec| ≤ eps) (hm : |em| ≤ eps) (ha : |ea| ≤ eps) :
    |roundedInterpolation initial inspired computed es ec em ea -
      haldane initial inspired k t| ≤ 16 * delta + 37 / 2 * eps + eps ^ 2 := by
  exact interpolation_rounding_bound initial inspired computed (Real.exp (-k * t))
    es ec em ea eps delta hi0 hi1 hp0 hp1 heps hd0 hd1 hdecay hs hc hm ha

/-- A conservative numeric corollary, conditional on residuals bounded by 2^-48. -/
theorem haldane_rounding_budget (initial inspired k t computed es ec em ea delta : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (hd0 : 0 ≤ computed) (hd1 : computed ≤ 1)
    (hdecay : |computed - Real.exp (-k * t)| ≤ delta)
    (hs : |es| ≤ 1 / 2 ^ 48) (hc : |ec| ≤ 1 / 2 ^ 48)
    (hm : |em| ≤ 1 / 2 ^ 48) (ha : |ea| ≤ 1 / 2 ^ 48) :
    |roundedInterpolation initial inspired computed es ec em ea -
      haldane initial inspired k t| ≤ 16 * delta + 1 / 10 ^ 13 := by
  have h := haldane_rounding_bound initial inspired k t computed es ec em ea
    (1 / 2 ^ 48) delta hi0 hi1 hp0 hp1 (by norm_num) hd0 hd1 hdecay hs hc hm ha
  have hbudget : (37 / 2 : ℝ) * (1 / 2 ^ 48) + (1 / 2 ^ 48) ^ 2 ≤ 1 / 10 ^ 13 := by norm_num
  linarith

private theorem exp_distance_ordered (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  have hm : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have hy1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
  have hp : Real.exp y * Real.exp (x - y) = Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - y))
    (Real.exp_pos y).le
  have hb := mul_le_mul_of_nonneg_right hy1 (sub_nonneg.mpr hxy)
  rw [abs_of_nonpos (sub_nonpos.mpr hm), abs_of_nonpos (sub_nonpos.mpr hxy)]
  nlinarith

/-- On nonpositive arguments, real exp is 1-Lipschitz. -/
theorem nonpositive_exp_lipschitz (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · exact exp_distance_ordered x y h hy
  · simpa only [abs_sub_comm] using exp_distance_ordered y x h hx

/-- Separate rounded division error from the libm approximation error. -/
theorem haldane_decay_error_sources (t halfTime argument computed divError libError : ℝ)
    (ht : 0 ≤ t) (hh : 0 < halfTime) (hx : argument ≤ 0)
    (hdiv : |argument - (-t / halfTime)| ≤ divError)
    (hlib : |computed - Real.exp (argument * Real.log 2)| ≤ libError) :
    |computed - Real.exp (-(decayRate halfTime) * t)| ≤
      libError + Real.log 2 * divError := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he : -t / halfTime ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le
  have h := nonpositive_exp_lipschitz (argument * Real.log 2)
    ((-t / halfTime) * Real.log 2)
    (mul_nonpos_of_nonpos_of_nonneg hx hl) (mul_nonpos_of_nonpos_of_nonneg he hl)
  rw [← sub_mul, abs_mul, abs_of_nonneg hl] at h
  have hd := mul_le_mul_of_nonneg_right hdiv hl
  have htriangle := abs_sub_le computed (Real.exp (argument * Real.log 2))
    (Real.exp ((-t / halfTime) * Real.log 2))
  have harg : -(decayRate halfTime) * t = (-t / halfTime) * Real.log 2 := by
    unfold decayRate
    ring
  rw [harg]
  nlinarith

/-- Final conditional bound, with independent contracts for each numerical layer. -/
theorem haldane_forward_error (initial inspired t halfTime argument computed
    es ec em ea divError libError : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (ht : 0 ≤ t) (hh : 0 < halfTime) (hx : argument ≤ 0)
    (hd0 : 0 ≤ computed) (hd1 : computed ≤ 1)
    (hdiv : |argument - (-t / halfTime)| ≤ divError)
    (hlib : |computed - Real.exp (argument * Real.log 2)| ≤ libError)
    (hs : |es| ≤ 1 / 2 ^ 48) (hc : |ec| ≤ 1 / 2 ^ 48)
    (hm : |em| ≤ 1 / 2 ^ 48) (ha : |ea| ≤ 1 / 2 ^ 48) :
    |roundedInterpolation initial inspired computed es ec em ea -
      haldane initial inspired (decayRate halfTime) t| ≤
      16 * (libError + Real.log 2 * divError) + 1 / 10 ^ 13 := by
  exact haldane_rounding_budget initial inspired (decayRate halfTime) t computed
    es ec em ea (libError + Real.log 2 * divError) hi0 hi1 hp0 hp1 hd0 hd1
    (haldane_decay_error_sources t halfTime argument computed divError libError ht hh hx hdiv hlib)
    hs hc hm ha

end DecoSpec
