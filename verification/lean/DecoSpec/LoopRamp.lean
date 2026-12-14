import DecoSpec.SchreinerRounding

/-! Ingredients for depth changes on a rebreather loop, under rounding.

A loop leg is run as a Schreiner transit on an equivalent gas, at ambient
pressures shifted by the setpoint, for a duration rounded from the leg's pace.
This file bounds the two effects that the open-circuit transit does not have:

* the real Schreiner result's sensitivity to the duration of a ramp over a
  fixed pressure change (`schreiner_duration_close`);
* a transit whose ambient pressures and gas fraction carry the larger
  rounding errors of the equivalent gas (`fpRate_error_loose`). -/
namespace DecoSpec

/-- The ramp factor `(1 - e^-u)/u`, compared at two nearby arguments. -/
private theorem ramp_factor_close (u u' δ : ℝ) (hu : 0 < u) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hd : |u' - u| ≤ δ * u) :
    |(1 - Real.exp (-u')) / u' - (1 - Real.exp (-u)) / u| ≤ 3 * δ := by
  have hu' : (3 / 4) * u ≤ u' := by have := (abs_le.mp hd).1; nlinarith
  have hu'p : 0 < u' := by linarith
  rw [show (1 - Real.exp (-u')) / u' - (1 - Real.exp (-u)) / u =
      (Real.exp (-u) - Real.exp (-u')) / u' + (1 - Real.exp (-u)) * (u - u') / (u * u') by
    field_simp; ring]
  have h1 : |(Real.exp (-u) - Real.exp (-u')) / u'| ≤ 4 / 3 * δ := by
    rw [abs_div, abs_of_pos hu'p, div_le_iff₀ hu'p]
    have hl := nonpositive_exp_lipschitz (-u) (-u') (by linarith) (by linarith)
    rw [show -u - -u' = u' - u by ring] at hl
    nlinarith
  have h2 : |(1 - Real.exp (-u)) * (u - u') / (u * u')| ≤ 4 / 3 * δ := by
    have he := Real.add_one_le_exp (-u)
    have he0 : 0 ≤ 1 - Real.exp (-u) := by
      have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [abs_div, abs_mul, abs_of_nonneg he0, abs_of_pos (mul_pos hu hu'p),
      div_le_iff₀ (mul_pos hu hu'p), abs_sub_comm]
    have : (1 - Real.exp (-u)) * |u' - u| ≤ u * (δ * u) :=
      mul_le_mul (by linarith) hd (abs_nonneg _) hu.le
    calc (1 - Real.exp (-u)) * |u' - u| ≤ u * (δ * u) := this
      _ = δ * u * u := by ring
      _ ≤ δ * u * (4 / 3 * u') :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδ0 hu.le)
      _ = 4 / 3 * δ * (u * u') := by ring
  have := abs_add_le ((Real.exp (-u) - Real.exp (-u')) / u')
    ((1 - Real.exp (-u)) * (u - u') / (u * u'))
  linarith

/-- A ramp over a fixed pressure change `Δ`, run for `t'` instead of `t`: the
real Schreiner result moves by at most `(2|A - P| + 3|Δ|) δ` when `t'` is
within `δ t` of `t`. -/
theorem schreiner_duration_close (P A Δ k t t' δ : ℝ) (hk : 0 < k) (ht : 0 < t)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hd : |t' - t| ≤ δ * t) :
    |schreiner P A (Δ / t') k t' - schreiner P A (Δ / t) k t| ≤
      (2 * |A - P| + 3 * |Δ|) * δ := by
  have ht' : (3 / 4) * t ≤ t' := by have := (abs_le.mp hd).1; nlinarith
  have ht'p : 0 < t' := by linarith
  set u := k * t
  set u' := k * t'
  have hu : 0 < u := mul_pos hk ht
  have hdu : |u' - u| ≤ δ * u := by
    simp only [u, u']
    rw [← mul_sub, abs_mul, abs_of_pos hk]
    calc k * |t' - t| ≤ k * (δ * t) := mul_le_mul_of_nonneg_left hd hk.le
      _ = δ * (k * t) := by ring
  -- Over a whole ramp, `R (t - (1 - E)/k) = Δ (1 - (1 - E)/(k t))`.
  have hform : ∀ s : ℝ, 0 < s → schreiner P A (Δ / s) k s =
      A * (1 - Real.exp (-(k * s))) + P * Real.exp (-(k * s)) +
        Δ * (1 - (1 - Real.exp (-(k * s))) / (k * s)) := by
    intro s hs
    unfold schreiner
    rw [show -k * s = -(k * s) by ring]
    field_simp
    ring
  rw [hform t' ht'p, hform t ht]
  -- The decays: within `2δ` of each other.
  have hE : |Real.exp (-u') - Real.exp (-u)| ≤ 2 * δ := by
    have hmin : -u' ≤ -(u * (1 - δ)) ∧ -u ≤ -(u * (1 - δ)) := by
      have := (abs_le.mp hdu).1
      constructor <;> nlinarith
    rcases le_total u u' with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by
        have := Real.exp_le_exp.mpr (show -u' ≤ -u by linarith); linarith)]
      have := exp_sub_le_exp_mul (-u') (-u)
      have hy := mul_exp_neg_le_one (u * (1 - δ))
      have hEu : Real.exp (-u) ≤ Real.exp (-(u * (1 - δ))) := Real.exp_le_exp.mpr hmin.2
      have hdd : -u - -u' ≤ δ * u := by have := (abs_le.mp hdu).2; linarith
      have : Real.exp (-u) * (-u - -u') ≤ Real.exp (-(u * (1 - δ))) * (δ * u) :=
        mul_le_mul hEu hdd (by linarith) (Real.exp_pos _).le
      have : Real.exp (-(u * (1 - δ))) * (δ * u) ≤ 2 * δ := by
        have : u * (1 - δ) * Real.exp (-(u * (1 - δ))) ≤ 1 := hy
        have h34 : (3 / 4) * u ≤ u * (1 - δ) := by nlinarith
        nlinarith [Real.exp_pos (-(u * (1 - δ)))]
      linarith
    · rw [abs_of_nonneg (by
        have := Real.exp_le_exp.mpr (show -u ≤ -u' by linarith); linarith)]
      have := exp_sub_le_exp_mul (-u) (-u')
      have hy := mul_exp_neg_le_one (u * (1 - δ))
      have hEu : Real.exp (-u') ≤ Real.exp (-(u * (1 - δ))) := Real.exp_le_exp.mpr hmin.1
      have hdd : -u' - -u ≤ δ * u := by have := (abs_le.mp hdu).1; linarith
      have : Real.exp (-u') * (-u' - -u) ≤ Real.exp (-(u * (1 - δ))) * (δ * u) :=
        mul_le_mul hEu hdd (by linarith) (Real.exp_pos _).le
      have : Real.exp (-(u * (1 - δ))) * (δ * u) ≤ 2 * δ := by
        have : u * (1 - δ) * Real.exp (-(u * (1 - δ))) ≤ 1 := hy
        have h34 : (3 / 4) * u ≤ u * (1 - δ) := by nlinarith
        nlinarith [Real.exp_pos (-(u * (1 - δ)))]
      linarith
  have hφ := ramp_factor_close u u' δ hu hδ0 hδ1 hdu
  rw [show A * (1 - Real.exp (-u')) + P * Real.exp (-u') + Δ * (1 - (1 - Real.exp (-u')) / u') -
      (A * (1 - Real.exp (-u)) + P * Real.exp (-u) + Δ * (1 - (1 - Real.exp (-u)) / u)) =
      -((A - P) * (Real.exp (-u') - Real.exp (-u))) -
        Δ * ((1 - Real.exp (-u')) / u' - (1 - Real.exp (-u)) / u) by ring]
  have h1 : |(A - P) * (Real.exp (-u') - Real.exp (-u))| ≤ |A - P| * (2 * δ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hE (abs_nonneg _)
  have h2 : |Δ * ((1 - Real.exp (-u')) / u' - (1 - Real.exp (-u)) / u)| ≤ |Δ| * (3 * δ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hφ (abs_nonneg _)
  have := abs_sub (-((A - P) * (Real.exp (-u') - Real.exp (-u))))
    (Δ * ((1 - Real.exp (-u')) / u' - (1 - Real.exp (-u)) / u))
  rw [abs_neg] at this
  nlinarith

-- binary64Max is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- `fpRate_error` with the larger errors of a rebreather loop's equivalent gas:
a fraction off by up to `2^-42` and shifted ambient pressures off by up to
`4·2^-47`, as low as zero. The transit's pressure change is computed to within
`2^-37` bar. -/
theorem fpRate_error_loose (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour fc fr fromc fromr toc tor t : ℝ)
    (hfc : |fc - fr| ≤ 1 / 2 ^ 42) (hfr0 : 0 ≤ fr) (hfr1 : fr ≤ 1)
    (hfrom : |fromc - fromr| ≤ 4 / 2 ^ 47) (hto : |toc - tor| ≤ 4 / 2 ^ 47)
    (hfr' : 0 ≤ fromr ∧ fromr ≤ 16) (htr' : 0 ≤ tor ∧ tor ≤ 16)
    (hvap : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (ht0 : 1 / 2 ^ 40 ≤ t) (ht1 : t ≤ 2 ^ 40) :
    t * |rnd (rnd (fc * rnd (rnd (toc - vapour) - rnd (fromc - vapour))) / t) -
      fr * (tor - fromr) / t| ≤ 1 / 2 ^ 37 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
  have ha := abs_le.mp hfrom
  have hb := abs_le.mp hto
  have hs := e (fromc - vapour) (by rw [abs_le]; constructor <;> linarith)
  have he := e (toc - vapour) (by rw [abs_le]; constructor <;> linarith)
  set s := rnd (fromc - vapour)
  set en := rnd (toc - vapour)
  have hD := e (en - s) (by
    have := abs_le.mp hs; have := abs_le.mp he; rw [abs_le]; constructor <;> linarith)
  set D := rnd (en - s)
  have hDr : |D - (tor - fromr)| ≤ 11 / 2 ^ 47 := by
    have hid : D - (tor - fromr) = (D - (en - s)) + (en - (toc - vapour)) - (s - (fromc - vapour)) +
        (toc - tor) - (fromc - fromr) := by ring
    rw [hid]
    have := abs_sub ((D - (en - s)) + (en - (toc - vapour)) - (s - (fromc - vapour)) + (toc - tor))
      (fromc - fromr)
    have := abs_add_le ((D - (en - s)) + (en - (toc - vapour)) - (s - (fromc - vapour))) (toc - tor)
    have := abs_sub ((D - (en - s)) + (en - (toc - vapour))) (s - (fromc - vapour))
    have := abs_add_le (D - (en - s)) (en - (toc - vapour))
    linarith
  have hDb : |D| ≤ 17 := by
    have := abs_sub_abs_le_abs_sub D (tor - fromr)
    have : |tor - fromr| ≤ 16 := by rw [abs_le]; constructor <;> linarith
    have : (11 : ℝ) / 2 ^ 47 ≤ 1 / 2 := by norm_num
    linarith
  have hfc1 : |fc| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub fc fr; rw [abs_of_nonneg hfr0] at this
    have : (1 : ℝ) / 2 ^ 42 ≤ 1 := by norm_num
    linarith
  have hprod : |fc * D| ≤ 34 := by
    rw [abs_mul]; calc |fc| * |D| ≤ 2 * 17 := mul_le_mul hfc1 hDb (abs_nonneg _) (by norm_num)
      _ = 34 := by norm_num
  have hy := e (fc * D) (hprod.trans (by norm_num))
  set y := rnd (fc * D)
  have hyr : |y - fr * (tor - fromr)| ≤ 535 / 2 ^ 47 := by
    have hid : y - fr * (tor - fromr) = (y - fc * D) + fc * (D - (tor - fromr)) +
        (fc - fr) * (tor - fromr) := by ring
    rw [hid]
    have h1 : |fc * (D - (tor - fromr))| ≤ 2 * (11 / 2 ^ 47) := by
      rw [abs_mul]; exact mul_le_mul hfc1 hDr (abs_nonneg _) (by norm_num)
    have h2 : |(fc - fr) * (tor - fromr)| ≤ 1 / 2 ^ 42 * 16 := by
      rw [abs_mul]
      exact mul_le_mul hfc (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by positivity)
    have := abs_add_le ((y - fc * D) + fc * (D - (tor - fromr))) ((fc - fr) * (tor - fromr))
    have := abs_add_le (y - fc * D) (fc * (D - (tor - fromr)))
    linarith
  have hyb : |y| ≤ 35 := by
    have := abs_sub_abs_le_abs_sub y (fc * D)
    have : (1 : ℝ) / 2 ^ 47 ≤ 1 := by norm_num
    linarith
  -- The division, with relative error and the true subnormal floor.
  have hq : |y / t| ≤ binary64Max := by
    rw [abs_div, abs_of_pos htp, div_le_iff₀ htp]
    unfold binary64Max
    have h1 : (2 : ℝ) ^ (60 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (60 : ℤ) = 2 ^ 60 := by norm_num
    have h3 : (35 : ℝ) ≤ 2 ^ 60 * (1 / 2 ^ 40) := by norm_num
    have h4 : 2 ^ 60 * (1 / 2 ^ 40) ≤ (2 : ℝ) ^ 60 * t := mul_le_mul_of_nonneg_left ht0 (by norm_num)
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
  have hqd : |y / t| ≤ 2 ^ 60 := by
    rw [abs_div, abs_of_pos htp, div_le_iff₀ htp]
    have : (35 : ℝ) ≤ 2 ^ 60 * (1 / 2 ^ 40) := by norm_num
    have : 2 ^ 60 * (1 / 2 ^ 40) ≤ (2 : ℝ) ^ 60 * t := mul_le_mul_of_nonneg_left ht0 (by norm_num)
    linarith
  have hdiv := binary64_rounding_error (y / t) (rnd (y / t)) hq (hr _ hqd)
  have hfloor : t * ((2 : ℝ) ^ (-1074 : ℤ) / 2) ≤ 1 / 2 ^ 60 := by
    have : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
    have hq0 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := (zpow_pos (by norm_num) _).le
    calc t * ((2 : ℝ) ^ (-1074 : ℤ) / 2) ≤ 2 ^ 40 * (1 / 2 ^ 100 / 2) :=
          mul_le_mul ht1 (by linarith) (by positivity) (by positivity)
      _ ≤ 1 / 2 ^ 60 := by norm_num
  rw [show rnd (y / t) - fr * (tor - fromr) / t =
      (rnd (y / t) - y / t) + (y - fr * (tor - fromr)) / t by field_simp; ring]
  calc t * |(rnd (y / t) - y / t) + (y - fr * (tor - fromr)) / t|
      ≤ t * (|rnd (y / t) - y / t| + |(y - fr * (tor - fromr)) / t|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) htp.le
    _ = t * |rnd (y / t) - y / t| + |y - fr * (tor - fromr)| := by
        rw [abs_div, abs_of_pos htp]; field_simp
    _ ≤ t * (|y / t| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2) + 535 / 2 ^ 47 :=
        add_le_add (mul_le_mul_of_nonneg_left hdiv htp.le) hyr
    _ = |y| / 2 ^ 53 + t * ((2 : ℝ) ^ (-1074 : ℤ) / 2) + 535 / 2 ^ 47 := by
        rw [abs_div, abs_of_pos htp]; field_simp
    _ ≤ 35 / 2 ^ 53 + 1 / 2 ^ 60 + 535 / 2 ^ 47 := by
        have : |y| / 2 ^ 53 ≤ 35 / 2 ^ 53 := div_le_div_of_nonneg_right hyb (by norm_num)
        linarith
    _ ≤ 1 / 2 ^ 37 := by norm_num

-- 2^-1074 is past Lean's default limits on evaluating and unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- Relative rounding error for a value well inside the normal range. -/
theorem rnd_rel_error_normal (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (x : ℝ)
    (hx : |x| ≤ 2 ^ 60) (hlo : 1 / 2 ^ 100 ≤ |x|) : |rnd x - x| ≤ |x| / 2 ^ 52 := by
  have hmax : |x| ≤ binary64Max := by
    refine hx.trans ?_
    unfold binary64Max
    have h1 : (2 : ℝ) ^ (60 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (60 : ℤ) = 2 ^ 60 := by norm_num
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
  have h := binary64_rounding_error x (rnd x) hmax (hr x hx)
  have hq : (2 : ℝ) ^ (-1074 : ℤ) / 2 ≤ 1 / 2 ^ 153 := by
    have : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-153 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have : (2 : ℝ) ^ (-153 : ℤ) = 1 / 2 ^ 153 := by norm_num
    have : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := (zpow_pos (by norm_num) _).le
    linarith
  have : (1 : ℝ) / 2 ^ 153 ≤ |x| / 2 ^ 53 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) / 2 ^ 100 * 2 ^ 153 = 2 ^ 53 := by norm_num
    nlinarith
  have : |x| / 2 ^ 53 + |x| / 2 ^ 53 ≤ |x| / 2 ^ 52 := by
    have := abs_nonneg x
    have : |x| / 2 ^ 53 + |x| / 2 ^ 53 = |x| / 2 ^ 52 := by ring
    linarith
  linarith

/-- The duration of a loop leg as `ramp_loop_unchecked` computes it, through its
pace in minutes per bar: `span · (t / span)`, each step rounded, is within
`t/2^50` of `t`. -/
theorem loop_duration_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60)) (span t : ℝ)
    (hs0 : 1 / 2 ^ 17 ≤ span) (hs1 : span ≤ 32) (ht0 : 1 / 2 ^ 39 ≤ t) (ht1 : t ≤ 2 ^ 39) :
    |rnd (span * rnd (t / span)) - t| ≤ t / 2 ^ 50 := by
  have hsp : 0 < span := lt_of_lt_of_le (by positivity) hs0
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
  set x := t / span
  have hxp : 0 < x := div_pos htp hsp
  have hx1 : x ≤ 2 ^ 56 := by
    rw [div_le_iff₀ hsp]
    have : (2 : ℝ) ^ 56 * (1 / 2 ^ 17) = 2 ^ 39 := by norm_num
    nlinarith
  have hx0 : 1 / 2 ^ 44 ≤ x := by
    rw [le_div_iff₀ hsp]
    have : (1 : ℝ) / 2 ^ 44 * 32 = 1 / 2 ^ 39 := by norm_num
    nlinarith
  have e1 := rnd_rel_error_normal rnd hr x (by rw [abs_of_pos hxp]; linarith)
    (by rw [abs_of_pos hxp]; linarith [show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 44 by norm_num])
  rw [abs_of_pos hxp] at e1
  set p := rnd x
  have hpa := abs_le.mp e1
  have hx52 : x / 2 ^ 52 ≤ x / 2 := by
    apply div_le_div_of_nonneg_left hxp.le (by norm_num) (by norm_num)
  have hp0 : x / 2 ≤ p := by linarith
  have hp1 : p ≤ 2 * x := by linarith
  have hsx : span * x = t := by simp only [x]; field_simp
  have hy0 : 0 < span * p := mul_pos hsp (by linarith)
  have hy1 : span * p ≤ 2 * t := by nlinarith
  have hy2 : t / 2 ≤ span * p := by nlinarith
  have e2 := rnd_rel_error_normal rnd hr (span * p)
    (by rw [abs_of_pos hy0]; have : (2 : ℝ) * 2 ^ 39 ≤ 2 ^ 60 := by norm_num
        linarith)
    (by rw [abs_of_pos hy0]
        have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 39 / 2 := by norm_num
        linarith)
  rw [abs_of_pos hy0] at e2
  have hmid : |span * p - t| ≤ t / 2 ^ 52 := by
    rw [← hsx, ← mul_sub, abs_mul, abs_of_pos hsp]
    calc span * |p - x| ≤ span * (x / 2 ^ 52) := mul_le_mul_of_nonneg_left e1 hsp.le
      _ = span * x / 2 ^ 52 := by ring
  have := abs_sub_le (rnd (span * p)) (span * p) t
  have : span * p / 2 ^ 52 ≤ 2 * t / 2 ^ 52 := div_le_div_of_nonneg_right hy1 (by norm_num)
  have : 2 * t / 2 ^ 52 + t / 2 ^ 52 ≤ t / 2 ^ 50 := by
    have : 2 * t / 2 ^ 52 + t / 2 ^ 52 = (3 / 4) * (t / 2 ^ 50) := by ring
    rw [this]; have : 0 ≤ t / 2 ^ 50 := by positivity
    linarith
  linarith

end DecoSpec
