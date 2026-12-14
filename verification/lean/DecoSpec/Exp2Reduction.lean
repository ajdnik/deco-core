import DecoSpec.Exp2Composition
import DecoSpec.Exp2Limits
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Argument reduction and scaling for libm 0.2.16's exp2 central region,
composed with the rounded table/polynomial core.

The operations Rust performs outside the core are explicit `Binary64Nearest`
premises, in the style of the Haldane division contract:

```text
s  = x + redux          (redux = 0x1.8p52 / 256)
uf = s - redux
z0 = x - uf
z  = z0 - offset[i]
r  = core(table[i], z)
result = r * 2^scale    (scalbn; one rounding)
```

The index `i` and `scale` are the integer decomposition of `k + 128`, where
`s = redux + k/256`. Rust extracts them from the bits of `s`; that bit-level
correspondence is covered by `tests/exp2_model`, not by these theorems. -/
namespace DecoSpec

/-- libm's reduction constant `0x1.8p52 / 256 = 3 * 2^43`. -/
noncomputable def exp2Redux : ℝ := 3 * 2 ^ 43

/-- Table index selected by the reduced multiple `k` of `1/256`. -/
def exp2Index (k : ℤ) : ℕ := ((k + 128) % 256).toNat

/-- Power-of-two scale selected by the reduced multiple `k` of `1/256`. -/
def exp2Scale (k : ℤ) : ℤ := (k + 128) / 256

theorem exp2Index_lt (k : ℤ) : exp2Index k < 256 := by
  unfold exp2Index
  have h0 := Int.emod_nonneg (k + 128) (by norm_num : (256 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (k + 128) (by norm_num : (0 : ℤ) < 256)
  omega

/-- `k/256` splits into the table node and the power-of-two scale. -/
theorem exp2_index_scale (k : ℤ) :
    (k : ℝ) / 256 = exp2Scale k + ((exp2Index k : ℝ) - 128) / 256 := by
  have hd := Int.mul_ediv_add_emod (k + 128) 256
  have h0 := Int.emod_nonneg (k + 128) (by norm_num : (256 : ℤ) ≠ 0)
  have hi : ((exp2Index k : ℤ)) = (k + 128) % 256 := by
    unfold exp2Index
    exact Int.toNat_of_nonneg h0
  have hint : (k : ℤ) = 256 * exp2Scale k + (exp2Index k : ℤ) - 128 := by
    unfold exp2Scale
    omega
  have hreal : (k : ℝ) = 256 * (exp2Scale k : ℝ) + (exp2Index k : ℝ) - 128 := by
    exact_mod_cast hint
  rw [hreal]
  ring

/-- Binary64 values of magnitude at least `2^44` lie on the `1/256` grid. -/
theorem binary64_large_grid (v : ℝ) (hv : Binary64Value v) (hlarge : 2 ^ 44 ≤ |v|) :
    ∃ n : ℤ, v = n / 256 := by
  obtain ⟨m, e, hm, he0, he1, rfl⟩ := hv
  have hm' : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
  have he : -8 ≤ e := by
    by_contra h
    push Not at h
    have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-9 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hp : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
    have : |(m : ℝ) * 2 ^ e| < 2 ^ 44 := by
      rw [abs_mul, abs_of_pos hp]
      calc |(m : ℝ)| * 2 ^ e ≤ |(m : ℝ)| * 2 ^ (-9 : ℤ) :=
             mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
           _ < 2 ^ 53 * 2 ^ (-9 : ℤ) :=
             mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num) _)
           _ = 2 ^ 44 := by norm_num
    linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, e = -8 + j := ⟨(e + 8).toNat, by omega⟩
  refine ⟨m * 2 ^ j, ?_⟩
  rw [hj, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  push_cast
  norm_num
  ring

/-- Adding `redux` rounds `x` to a nearest multiple of `1/256`. -/
theorem exp2_redux_nearest (x s : ℝ) (hx : |x| ≤ 1076)
    (hs : Binary64Nearest (x + exp2Redux) s) :
    ∃ k : ℤ, s = exp2Redux + k / 256 ∧ |x - k / 256| ≤ 1 / 512 := by
  have hxb := abs_le.mp hx
  have hgrid : |(x + exp2Redux) / (2 : ℝ) ^ (-8 : ℤ)| ≤ 2 ^ 53 - 1 := by
    rw [abs_le]
    unfold exp2Redux
    norm_num
    constructor <;> nlinarith
  have herr := binary64_grid_error _ s (-8) (by norm_num) (by norm_num) hgrid hs
  norm_num at herr
  have hb := abs_le.mp herr
  have hlarge : (2 : ℝ) ^ 44 ≤ |s| := by
    rw [abs_of_pos (by unfold exp2Redux at hb; norm_num at hb; linarith)]
    unfold exp2Redux at hb
    norm_num at hb ⊢
    linarith
  obtain ⟨n, hn⟩ := binary64_large_grid s hs.1 hlarge
  refine ⟨n - 3 * 2 ^ 51, ?_, ?_⟩
  · rw [hn]
    unfold exp2Redux
    push_cast
    ring
  · have hk : x - ((n - 3 * 2 ^ 51 : ℤ) : ℝ) / 256 = (x + exp2Redux) - s := by
      rw [hn]
      unfold exp2Redux
      push_cast
      ring
    rw [hk, abs_sub_comm]
    norm_num at herr ⊢
    linarith [hb.1, hb.2]

/-- Removing `redux` and subtracting the node are both exact. -/
theorem exp2_reduction_exact (x uf z0 : ℝ) (k : ℤ) (hxv : Binary64Value x)
    (hk : |x - k / 256| ≤ 1 / 512) (hkb : |k| ≤ 2 ^ 20)
    (huf : Binary64Nearest (exp2Redux + k / 256 - exp2Redux) uf)
    (hz0 : Binary64Nearest (x - uf) z0) :
    uf = k / 256 ∧ z0 = x - k / 256 := by
  have hkv : Binary64Value ((k : ℝ) / 256) := by
    refine ⟨k, -8, by omega, by norm_num, by norm_num, ?_⟩
    norm_num
    ring
  have hu : uf = k / 256 := by
    apply binary64_nearest_exact _ _ hkv
    simpa only [add_sub_cancel_left] using huf
  refine ⟨hu, ?_⟩
  rw [hu] at hz0
  apply binary64_nearest_exact _ _ _ hz0
  rcases eq_or_ne k 0 with h0 | h0
  · subst h0
    simpa using hxv
  · -- A nonzero node forces |x| ≥ 1/512, so every representation of x has
    -- exponent at least -61 and the difference fits a common grid.
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs h0
      exact_mod_cast this
    have hxl : 1 / 512 ≤ |x| := by
      have ht := abs_sub_abs_le_abs_sub ((k : ℝ) / 256) x
      rw [abs_sub_comm] at ht
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)] at ht
      linarith
    obtain ⟨m, e, hm, he0, he1, rfl⟩ := hxv
    have hm' : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    have he : -61 ≤ e := by
      by_contra h
      push Not at h
      have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-62 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hp : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
      have : |(m : ℝ) * 2 ^ e| < 1 / 512 := by
        rw [abs_mul, abs_of_pos hp]
        calc |(m : ℝ)| * 2 ^ e ≤ |(m : ℝ)| * 2 ^ (-62 : ℤ) :=
               mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
             _ < 2 ^ 53 * 2 ^ (-62 : ℤ) :=
               mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num) _)
             _ = 1 / 512 := by norm_num
      linarith
    -- Common exponent f = min e (-8).
    set f : ℤ := min e (-8) with hf
    obtain ⟨a, ha⟩ : ∃ a : ℕ, e = f + a := ⟨(e - f).toNat, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (-8 : ℤ) = f + b := ⟨(-8 - f).toNat, by omega⟩
    have hfp : (0 : ℝ) < 2 ^ f := zpow_pos (by norm_num) _
    have hx' : (m : ℝ) * 2 ^ e = ((m * 2 ^ a : ℤ) : ℝ) * 2 ^ f := by
      rw [ha, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      push_cast
      ring
    have hk' : (k : ℝ) / 256 = ((k * 2 ^ b : ℤ) : ℝ) * 2 ^ f := by
      have h8 : (2 : ℝ) ^ (-8 : ℤ) = 2 ^ f * 2 ^ b := by
        rw [hb, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      have : (k : ℝ) / 256 = k * 2 ^ (-8 : ℤ) := by norm_num; ring
      rw [this, h8]
      push_cast
      ring
    set N : ℤ := m * 2 ^ a - k * 2 ^ b with hN
    have hdiff : (m : ℝ) * 2 ^ e - k / 256 = (N : ℝ) * 2 ^ f := by
      rw [hx', hk', hN]
      push_cast
      ring
    rw [hdiff]
    have hf61 : (2 : ℝ) ^ (-61 : ℤ) ≤ 2 ^ f :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hNr : |(N : ℝ)| < 2 ^ 53 := by
      have hd : |(N : ℝ) * 2 ^ f| ≤ 1 / 512 := by rw [← hdiff]; exact hk
      rw [abs_mul, abs_of_pos hfp] at hd
      have h1 : |(N : ℝ)| * 2 ^ (-61 : ℤ) ≤ 1 / 512 :=
        (mul_le_mul_of_nonneg_left hf61 (abs_nonneg _)).trans hd
      norm_num at h1 ⊢
      linarith
    have hNi : |N| < 2 ^ 53 := by exact_mod_cast hNr
    exact ⟨N, f, hNi, by omega, by omega, rfl⟩

/-- Subtracting the table offset rounds once and keeps the reduced argument
inside the polynomial certificate's interval. -/
theorem exp2_offset_rounding (z0 eps z : ℝ) (hz0 : |z0| ≤ 1 / 512)
    (heps : |eps| ≤ 1 / 2 ^ 39) (hz : Binary64Nearest (z0 - eps) z) :
    |z - (z0 - eps)| ≤ 1 / 2 ^ 62 ∧ |z| ≤ 1 / 500 := by
  have hd : |z0 - eps| ≤ 1 / 512 + 1 / 2 ^ 39 :=
    (abs_sub _ _).trans (add_le_add hz0 heps)
  have hgrid : |(z0 - eps) / (2 : ℝ) ^ (-61 : ℤ)| ≤ 2 ^ 53 - 1 := by
    rw [abs_div, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    apply (div_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
    refine hd.trans ?_
    norm_num
  have herr := binary64_grid_error _ z (-61) (by norm_num) (by norm_num) hgrid hz
  have h1 : |z - (z0 - eps)| ≤ 1 / 2 ^ 62 := by
    refine herr.trans (le_of_eq ?_)
    norm_num
  refine ⟨h1, ?_⟩
  have ht := abs_add_le (z - (z0 - eps)) (z0 - eps)
  rw [sub_add_cancel] at ht
  have : 1 / 2 ^ 62 + (1 / 512 + 1 / 2 ^ 39) ≤ (1 : ℝ) / 500 := by norm_num
  linarith

theorem exp_int_mul_log_two (j : ℤ) : Real.exp (j * Real.log 2) = (2 : ℝ) ^ j := by
  rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]

-- `binary64Max` and 2^-1074 are past Lean's default limits on evaluating and
-- unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- Scaling a core result that is accurate for the reduced argument. -/
theorem exp2_scaled_accuracy (x z0 eps z c core result : ℝ) (j : ℤ)
    (hx : x = j + (c - eps) + z0) (hc : |c| ≤ 3 / 5) (hz : |z| ≤ 1 / 500)
    (hzz : |z - (z0 - eps)| ≤ 1 / 2 ^ 62)
    (hcore : |core - Real.exp ((c + z) * Real.log 2)| ≤ 2 / 10 ^ 13)
    (hj : j ≤ 0)
    (hres : Binary64Nearest (core * (2 : ℝ) ^ j) result) :
    |result - Real.exp (x * Real.log 2)| ≤
      Real.exp (x * Real.log 2) / 10 ^ 12 + (2 : ℝ) ^ (-1074 : ℤ) / 2 := by
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl1 : Real.log 2 ≤ 7 / 10 := by linarith [log_two_certified_bounds.2]
  have hcb := abs_le.mp hc
  have hzb := abs_le.mp hz
  have hzzb := abs_le.mp hzz
  set y := c + (z0 - eps) with hy
  set E := Real.exp (y * Real.log 2) with hE
  have hp : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  have hp1 : (2 : ℝ) ^ j ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hj
  -- exp(x log 2) = 2^j * E
  have hsplit : Real.exp (x * Real.log 2) = (2 : ℝ) ^ j * E := by
    rw [hE, ← exp_int_mul_log_two, ← Real.exp_add, hx, hy]
    ring_nf
  -- Lipschitz step from z to z0 - eps
  have hy1 : y * Real.log 2 ≤ Real.log 2 := by
    have : y ≤ 1 := by rw [hy]; linarith
    nlinarith
  have hcz : (c + z) * Real.log 2 ≤ Real.log 2 := by
    have : c + z ≤ 1 := by linarith
    nlinarith
  have hlip := exp_lipschitz_below_log_two _ _ hcz hy1
  have hdist : |(c + z) * Real.log 2 - y * Real.log 2| ≤ 7 / 10 * (1 / 2 ^ 62) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hl0, hy]
    have : c + z - (c + (z0 - eps)) = z - (z0 - eps) := by ring
    rw [this]
    nlinarith [abs_nonneg (z - (z0 - eps))]
  have hcoreE : |core - E| ≤ 3 / 10 ^ 13 := by
    have ht := abs_sub_le core (Real.exp ((c + z) * Real.log 2)) E
    have : 2 * (7 / 10 * (1 / 2 ^ 62)) + 2 / 10 ^ 13 ≤ (3 : ℝ) / 10 ^ 13 := by norm_num
    linarith
  have hE2 : E ≤ 2 := by
    calc E ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hy1
         _ = 2 := Real.exp_log (by norm_num)
  have hcoreb : |core| ≤ 3 := by
    have ht := abs_add_le (core - E) E
    rw [sub_add_cancel, abs_of_pos (Real.exp_pos _)] at ht
    have : (3 : ℝ) / 10 ^ 13 ≤ 1 := by norm_num
    linarith
  have hprod : |core * 2 ^ j| ≤ 3 * 2 ^ j := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hcoreb hp.le
  have hmax : |core * 2 ^ j| ≤ binary64Max := by
    refine hprod.trans ?_
    have : (3 : ℝ) ≤ binary64Max := by norm_num [binary64Max]
    nlinarith
  have hround := binary64_rounding_error _ _ hmax hres
  have hscaled : |core * 2 ^ j - 2 ^ j * E| ≤ 2 ^ j * (3 / 10 ^ 13) := by
    rw [show core * 2 ^ j - 2 ^ j * E = 2 ^ j * (core - E) by ring, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hcoreE hp.le
  -- 2^j ≤ 2 * exp(x log 2)
  have hjexp : (2 : ℝ) ^ j ≤ 2 * Real.exp (x * Real.log 2) := by
    have h1 : Real.exp (((j : ℝ) - 1) * Real.log 2) ≤ Real.exp (x * Real.log 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hl0)
    have h2 : Real.exp (((j : ℝ) - 1) * Real.log 2) = 2 ^ j / 2 := by
      rw [sub_mul, Real.exp_sub, exp_int_mul_log_two, one_mul, Real.exp_log (by norm_num)]
    linarith
  rw [hsplit] at hjexp ⊢
  have ht := abs_sub_le result (core * 2 ^ j) (2 ^ j * E)
  have hr2 : |result - core * 2 ^ j| ≤ 3 * 2 ^ j / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2 := by
    have := div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    linarith
  have hfinal : 2 ^ j * (3 / 10 ^ 13) + 3 * 2 ^ j / 2 ^ 53 ≤ (2 : ℝ) ^ j * E / 10 ^ 12 := by
    have : (2 : ℝ) ^ j * (3 / 10 ^ 13 + 3 / 2 ^ 53) ≤ 2 * (2 ^ j * E) * (3 / 10 ^ 13 + 3 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_right hjexp (by norm_num)
    have hc' : 2 * (3 / 10 ^ 13 + 3 / 2 ^ 53 : ℝ) ≤ 1 / 10 ^ 12 := by norm_num
    nlinarith [mul_pos hp (Real.exp_pos (y * Real.log 2))]
  linarith

/-- Accuracy of libm's exp2 on its central nonpositive region, including the
reduction, offset subtraction, rounded table/polynomial core and final scaling
through the subnormal range. The integer `k` is the multiple of `1/256` that
the rounded `redux` addition selects. -/
theorem binary64_exp2_central_accuracy (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (x s uf z0 : ℝ) (hxv : Binary64Value x) (hx0 : -1075 < x) (hx1 : x ≤ 0)
    (hs : Binary64Nearest (x + exp2Redux) s)
    (huf : Binary64Nearest (s - exp2Redux) uf)
    (hz0 : Binary64Nearest (x - uf) z0) :
    ∃ k : ℤ, s = exp2Redux + k / 256 ∧
      ∀ z result : ℝ,
        Binary64Nearest (z0 - exp2TableOffset (exp2Index k)) z →
        Binary64Nearest (binary64Exp2Core rnd (exp2TableValue (exp2Index k)) z *
          (2 : ℝ) ^ exp2Scale k) result →
        |result - Real.exp (x * Real.log 2)| ≤
          Real.exp (x * Real.log 2) / 10 ^ 12 + (2 : ℝ) ^ (-1074 : ℤ) / 2 := by
  have hxa : |x| ≤ 1076 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨k, hsk, hk⟩ := exp2_redux_nearest x s hxa hs
  refine ⟨k, hsk, ?_⟩
  intro z result hz hres
  have hkb : |k| ≤ 2 ^ 20 := by
    have hb := abs_le.mp hk
    have hlo : (-(2 : ℝ) ^ 20) ≤ k := by linarith
    have hhi : (k : ℝ) ≤ 2 ^ 20 := by linarith
    exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [hsk] at huf
  obtain ⟨_, hz0e⟩ := exp2_reduction_exact x uf z0 k hxv hk hkb huf hz0
  have hi := exp2Index_lt k
  have hz0b : |z0| ≤ 1 / 512 := by rw [hz0e]; exact hk
  obtain ⟨hzz, hzb⟩ := exp2_offset_rounding z0 _ z hz0b
    (exp2_table_offset_bound _ hi) hz
  have hcore := binary64_exp2_table_core_accuracy rnd hr _ hi z hzb
  have hj : exp2Scale k ≤ 0 := by
    have hkx : (k : ℝ) ≤ 1 / 2 := by
      have := (abs_le.mp hk).1
      linarith
    have hk0 : k ≤ 0 := by
      by_contra h
      push Not at h
      have : (1 : ℝ) ≤ k := by exact_mod_cast h
      linarith
    unfold exp2Scale
    omega
  apply exp2_scaled_accuracy x z0 (exp2TableOffset (exp2Index k)) z
    (((exp2Index k : ℝ) - 128) / 256 + exp2TableOffset (exp2Index k))
    (binary64Exp2Core rnd (exp2TableValue (exp2Index k)) z) result (exp2Scale k)
    _ (exp2_table_argument_bound _ hi) hzb hzz hcore hj hres
  have hsplit := exp2_index_scale k
  linarith

-- `binary64Max` and 2^-1074 are past Lean's default limits on evaluating and
-- unifying literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- The scaled central output is never negative. -/
theorem binary64_exp2_central_nonneg (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd 31)
    (x s uf z0 z computed : ℝ) (k : ℤ) (hxv : Binary64Value x) (hx0 : -1075 < x) (hx1 : x ≤ 0)
    (hs : Binary64Nearest (x + exp2Redux) s)
    (huf : Binary64Nearest (s - exp2Redux) uf)
    (hz0 : Binary64Nearest (x - uf) z0) (hsk : s = exp2Redux + k / 256)
    (hz : Binary64Nearest (z0 - exp2TableOffset (exp2Index k)) z)
    (hres : Binary64Nearest (binary64Exp2Core rnd (exp2TableValue (exp2Index k)) z *
      (2 : ℝ) ^ exp2Scale k) computed) : 0 ≤ computed := by
  obtain ⟨k', hsk', hacc⟩ := binary64_exp2_central_accuracy rnd hr x s uf z0 hxv hx0 hx1 hs huf hz0
  have hkk : k = k' := by
    have : (k : ℝ) = k' := by linarith
    exact_mod_cast this
  subst hkk
  have h := abs_le.mp (hacc z computed hz hres)
  have he := Real.exp_pos (x * Real.log 2)
  have hq : 0 < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hsmall : Real.exp (x * Real.log 2) / 10 ^ 12 ≤ Real.exp (x * Real.log 2) :=
    div_le_self he.le (by norm_num)
  have h1 := h.1
  apply binary64_value_nonneg computed hres.1
  -- Name the least subnormal so linarith treats it as one quantity.
  generalize (2 : ℝ) ^ (-1074 : ℤ) = q at h1 hq ⊢
  linarith

/-- The Haldane kernel on libm's central exp2 region, with no remaining exp2
error premise: only the binary64 operation contracts and the output's upper
bound of one (checked by the Kani harness `exp2_nonpositive_polynomial_range`).
Its lower bound of zero is `binary64_exp2_central_nonneg`. -/
theorem binary64_haldane_central_error (rnd : ℝ → ℝ)
    (hr : RoundsNearestOn rnd 31)
    (initial inspired t halfTime argument s uf z0 : ℝ)
    (hi0 : 0 ≤ initial) (hi1 : initial ≤ 16)
    (hp0 : 0 ≤ inspired) (hp1 : inspired ≤ 16)
    (ht0 : 0 ≤ t) (ht1 : t ≤ binary64Max) (hh : 1 ≤ halfTime)
    (hdiv : Binary64Nearest (-t / halfTime) argument) (hx0 : -1075 < argument)
    (hs : Binary64Nearest (argument + exp2Redux) s)
    (huf : Binary64Nearest (s - exp2Redux) uf)
    (hz0 : Binary64Nearest (argument - uf) z0) :
    ∃ k : ℤ, s = exp2Redux + k / 256 ∧
      ∀ z computed : ℝ,
        Binary64Nearest (z0 - exp2TableOffset (exp2Index k)) z →
        Binary64Nearest (binary64Exp2Core rnd (exp2TableValue (exp2Index k)) z *
          (2 : ℝ) ^ exp2Scale k) computed →
        computed ≤ 1 →
        |binary64Interpolation rnd initial inspired computed -
          haldane initial inspired (decayRate halfTime) t| ≤
          16 * ((1 / 10 ^ 12 + (2 : ℝ) ^ (-1074 : ℤ) / 2) + Real.log 2 *
            (|(-t / halfTime)| / 2 ^ 53 + (2 : ℝ) ^ (-1074 : ℤ) / 2)) + 1 / 10 ^ 13 := by
  have hx1 : argument ≤ 0 := binary64_nearest_nonpositive _ _
    (haldane_argument_nonpos t halfTime ht0 (by linarith)) hdiv
  obtain ⟨k, hsk, hacc⟩ := binary64_exp2_central_accuracy rnd hr argument s uf z0
    hdiv.1 hx0 hx1 hs huf hz0
  refine ⟨k, hsk, fun z computed hz hres hd1 => ?_⟩
  have hd0 := binary64_exp2_central_nonneg rnd hr argument s uf z0 z computed k hdiv.1 hx0 hx1
    hs huf hz0 hsk hz hres
  apply binary64_haldane_forward_error rnd hr initial inspired t halfTime argument computed
    _ hi0 hi1 hp0 hp1 ht0 ht1 hh hd0 hd1 hdiv
  have h := hacc z computed hz hres
  have hle : Real.exp (argument * Real.log 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx1
      (Real.log_nonneg (by norm_num)))
  have : Real.exp (argument * Real.log 2) / 10 ^ 12 ≤ 1 / 10 ^ 12 :=
    div_le_div_of_nonneg_right hle (by norm_num)
  linarith

end DecoSpec
