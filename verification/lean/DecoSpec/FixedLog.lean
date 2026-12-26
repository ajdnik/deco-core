import DecoSpec.FixedUptake

/-! The logarithm kernel of `src/fixed.rs`, `log2`.

The argument is brought into `[1, 2)`, divided by the nearest node `2^(k/32)`
below it, and the rest goes through the series of `ln (1 + z)`. The result is a
count of `2^-56`, and within `17/16` of one such step of the real logarithm for
every argument a `u64` holds (`log2Fx_error`). -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-! ### The series -/

/-- `ln (1 + z)` for `z` below `1 / 45`. -/
def logSeries (z : ℕ) : ℕ := z - mulFraction z (horner z invInteger)

theorem horner_invInteger_lt (z : ℕ) (hz : z < 2 ^ 64) : horner z invInteger < 2 ^ 64 := by
  have hp : ((2 ^ 64 - 1) :: invInteger).Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr ⟨fun c hc => by have := invInteger_lt c hc; omega, invInteger_sorted⟩
  have := horner_le_head z hz _ _ hp
  omega

theorem logSeries_error (z : ℕ) (hz : (z : ℝ) / 2 ^ 64 ≤ 1 / 45) :
    |(logSeries z : ℝ) / 2 ^ 64 - Real.log (1 + z / 2 ^ 64)| ≤ 2 / 2 ^ 64 := by
  have hz' : z < 2 ^ 64 := by
    have h : (z : ℝ) < 2 ^ 64 := by
      rw [div_le_iff₀ (by positivity)] at hz
      have : (0 : ℝ) < 2 ^ 64 := by positivity
      linarith
    have h' : (z : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by cast_powers; exact h
    exact Nat.cast_lt.mp h'
  have hh := horner_error z (hz.trans (by norm_num)) hz' _ _ invInteger_error invInteger_sorted
  have hm := mulFraction_real z (horner z invInteger)
  have hle := mulFraction_le z _ (horner_invInteger_lt z hz')
  unfold logSeries
  rw [Nat.cast_sub hle]
  generalize horner z invInteger = t at hh hm ⊢
  have hu0 : (0 : ℝ) ≤ z / 2 ^ 64 := by positivity
  have hx : |-((z : ℝ) / 2 ^ 64)| = (z : ℝ) / 2 ^ 64 := by rw [abs_neg, abs_of_nonneg hu0]
  have hlog := Real.abs_log_sub_add_sum_range_le (x := -((z : ℝ) / 2 ^ 64))
    (by rw [hx]; linarith) 11
  rw [hx] at hlog
  have hrem : ((z : ℝ) / 2 ^ 64) ^ (11 + 1) / (1 - z / 2 ^ 64) ≤ 1 / 2 / 2 ^ 64 := by
    calc _ ≤ (1 / 45 : ℝ) ^ (11 + 1) / (1 - 1 / 45) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hu0 hz _) (by norm_num) (by linarith)
      _ ≤ 1 / 2 / 2 ^ 64 := by norm_num
  have hlog := hlog.trans hrem
  generalize hS : (2 : ℝ) ^ 64 = S at *
  have hS0 : 0 < S := by rw [← hS]; positivity
  set u := (z : ℝ) / S
  have hpoly : ∑ i ∈ Finset.range 11, (-u) ^ (i + 1) / ((i : ℝ) + 1) =
      -(u - u * realHorner u realInvInteger) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, realInvInteger, realHorner]
    push_cast
    ring
  rw [hpoly, sub_neg_eq_add] at hlog
  set H := realHorner u realInvInteger
  set y := (mulFraction z t : ℝ)
  have hy : |y / S - u * (t / S)| ≤ 1 / S := by
    rw [show y / S - u * (t / S) = (y - z * t / S) / S by simp only [u]; field_simp,
      abs_div, abs_of_pos hS0]
    refine div_le_div_of_nonneg_right ?_ hS0.le
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
  have hd : |u * (t / S - H)| ≤ 1 / 45 * (2 / S) := by
    rw [abs_mul, abs_of_nonneg hu0]
    exact mul_le_mul hz hh (abs_nonneg _) (by norm_num)
  calc |(z - y) / S - Real.log (1 + u)|
      = |-(-(u - u * H) + Real.log (1 + u)) - (y / S - u * (t / S)) - u * (t / S - H)| := by
        congr 1; simp only [u]; ring
    _ ≤ 1 / 2 / S + 1 / S + 1 / 45 * (2 / S) :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (by rw [abs_neg]; exact hlog) hy)) hd)
    _ ≤ 2 / S := by
        rw [show 1 / 2 / S + 1 / S + 1 / 45 * (2 / S) = (139 / 90) / S by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hS0.le

/-! ### The node -/

/-- The mantissa over node `k`, that is times `2^(-k/32)`. -/
def logProbe (m k : ℕ) : ℕ :=
  if k = 0 then m else mulFraction m (2 ^ 64 - nodeUptake.getD k 0)

/-- The last node at or below the mantissa, one bit at a time. The code sets a bit
with `|`, which here adds it: the lower bits are still clear. -/
def logSearch (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | b + 1, k => logSearch m b (if 2 ^ 63 ≤ logProbe m (k + 2 ^ b) then k + 2 ^ b else k)

/-- The search ends on a node at or below the mantissa whose successor is above it. -/
theorem logSearch_spec (m : ℕ) : ∀ b k, 2 ^ 63 ≤ logProbe m k →
    (k + 2 ^ b = 32 ∨ logProbe m (k + 2 ^ b) < 2 ^ 63) →
    logSearch m b k < k + 2 ^ b ∧ 2 ^ 63 ≤ logProbe m (logSearch m b k) ∧
      (logSearch m b k + 1 = 32 ∨ logProbe m (logSearch m b k + 1) < 2 ^ 63) := by
  intro b
  induction b with
  | zero => intro k h1 h2; exact ⟨by simp [logSearch], h1, by simpa [logSearch] using h2⟩
  | succ b ih =>
    intro k h1 h2
    have hp : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [pow_succ]; ring
    have hb : 0 < 2 ^ b := Nat.two_pow_pos b
    rw [hp, ← add_assoc] at h2 ⊢
    rw [logSearch]
    split_ifs with h
    · exact ih _ h h2
    · have := ih k h1 (Or.inr (not_le.mp h))
      exact ⟨by omega, this.2⟩

/-- `2^(-k/32)`. -/
noncomputable def nodeShare (k : ℕ) : ℝ := Real.exp (-(k / 32) * Real.log 2)

theorem logProbe_error (m k : ℕ) (hm : m < 2 ^ 64) (hk : k < 32) :
    |(logProbe m k : ℝ) / 2 ^ 63 - m / 2 ^ 63 * nodeShare k| ≤ 4 / 2 ^ 64 := by
  unfold logProbe
  split_ifs with h0
  · subst h0; simp only [nodeShare, Nat.cast_zero, zero_div, neg_zero, zero_mul, Real.exp_zero,
      mul_one, sub_self, abs_zero]; positivity
  · have hn := nodeUptake_error k hk
    obtain ⟨-, -, hlt, -⟩ := nodeUptake_certificate k hk
    have hf := mulFraction_real m (2 ^ 64 - nodeUptake.getD k 0)
    rw [Nat.cast_sub (by omega)] at hf
    cast_powers at hf
    change |_ - (1 - nodeShare k)| ≤ _ at hn
    set N := (nodeUptake.getD k 0 : ℝ)
    set F := (mulFraction m (2 ^ 64 - nodeUptake.getD k 0) : ℝ)
    set E := nodeShare k
    have hmR : (m : ℝ) / 2 ^ 63 ≤ 2 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hm.le; cast_powers at h
      rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ^ 64 = 2 * 2 ^ 63 by norm_num]
    have h1 : |(F - m * (2 ^ 64 - N) / 2 ^ 64) / 2 ^ 63| ≤ 1 / 2 ^ 63 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 63)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_le]; constructor <;> linarith [hf.1, hf.2]
    have h2 : |(m : ℝ) / 2 ^ 63 * (N / 2 ^ 64 - (1 - E))| ≤ 2 * (1 / 2 ^ 64) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m / 2 ^ 63)]
      exact mul_le_mul hmR hn (abs_nonneg _) (by norm_num)
    rw [show F / 2 ^ 63 - m / 2 ^ 63 * E = (F - m * (2 ^ 64 - N) / 2 ^ 64) / 2 ^ 63 -
      m / 2 ^ 63 * (N / 2 ^ 64 - (1 - E)) by ring]
    refine ((abs_sub _ _).trans (add_le_add h1 h2)).trans ?_
    norm_num

theorem nodeShare_pos (k : ℕ) : 0 < nodeShare k := Real.exp_pos _

/-- One node further is a factor of `2^(1/32)`, which is below `93 / 91`. -/
theorem nodeShare_step (k : ℕ) : nodeShare k ≤ 93 / 91 * nodeShare (k + 1) := by
  have h32 : Real.exp (Real.log 2 / 32) ≤ 93 / 91 := by
    refine le_of_pow_le_pow_left₀ (n := 32) (by norm_num) (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((32 : ℕ) : ℝ) * (Real.log 2 / 32) = Real.log 2 by push_cast; ring,
      Real.exp_log (by norm_num)]
    norm_num
  have : nodeShare k = Real.exp (Real.log 2 / 32) * nodeShare (k + 1) := by
    unfold nodeShare; rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right h32 (nodeShare_pos _).le

/-- After the search, what is left of the mantissa is between one and `1 + 1/45`. -/
theorem logSearch_rest (m : ℕ) (hm0 : 2 ^ 63 ≤ m) (hm : m < 2 ^ 64) :
    logSearch m 5 0 < 32 ∧ 2 ^ 63 ≤ logProbe m (logSearch m 5 0) ∧
      (logProbe m (logSearch m 5 0) : ℝ) / 2 ^ 63 ≤ 1 + 1 / 45 := by
  obtain ⟨h1, h2, h3⟩ := logSearch_spec m 5 0 (by simpa [logProbe] using hm0) (Or.inl (by norm_num))
  generalize logSearch m 5 0 = k at h1 h2 h3 ⊢
  have h1 : k < 32 := by omega
  refine ⟨h1, h2, ?_⟩
  have he := (abs_le.mp (logProbe_error m k hm h1)).2
  have hs := nodeShare_step k
  have hA0 : (0 : ℝ) ≤ m / 2 ^ 63 := by positivity
  have hA : (m : ℝ) / 2 ^ 63 * nodeShare (k + 1) ≤ 1 + 4 / 2 ^ 64 := by
    rcases h3 with h3 | h3
    · rw [h3]
      have h32 : nodeShare 32 = 1 / 2 := by
        unfold nodeShare
        rw [show -(((32 : ℕ) : ℝ) / 32) * Real.log 2 = -Real.log 2 by push_cast; ring,
          Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num
      have h := (Nat.cast_le (α := ℝ)).mpr hm.le; cast_powers at h
      have : (m : ℝ) / 2 ^ 63 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith [show (2 : ℝ) ^ 64 = 2 * 2 ^ 63 by norm_num]
      rw [h32]
      have : (0 : ℝ) ≤ 4 / 2 ^ 64 := by positivity
      linarith
    · have hk : k + 1 < 32 := by
        by_contra hc
        have hk : k + 1 = 32 := by omega
        rw [hk] at h3
        have : logProbe m 32 = m * 2 ^ 64 / 2 ^ 64 := by
          simp [logProbe, mulFraction, nodeUptake]
        rw [this, Nat.mul_div_cancel _ (Nat.two_pow_pos 64)] at h3
        omega
      have := (abs_le.mp (logProbe_error m (k + 1) hm hk)).1
      have h4 : (logProbe m (k + 1) : ℝ) / 2 ^ 63 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h := (Nat.cast_le (α := ℝ)).mpr h3.le; cast_powers at h; exact h
      linarith
  have h5 : (m : ℝ) / 2 ^ 63 * nodeShare k ≤ 93 / 91 * (1 + 4 / 2 ^ 64) := by
    calc _ ≤ (m : ℝ) / 2 ^ 63 * (93 / 91 * nodeShare (k + 1)) := mul_le_mul_of_nonneg_left hs hA0
      _ = 93 / 91 * (m / 2 ^ 63 * nodeShare (k + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by norm_num)
  have h6 : (93 : ℝ) / 91 * (1 + 4 / 2 ^ 64) + 4 / 2 ^ 64 ≤ 1 + 1 / 45 := by norm_num
  linarith

/-! ### The logarithm -/

/-- `log2`, for a `value` that is not zero; the argument stands for
`value / 2^32`, and the result is a count of `2^-56`. The code's leading zeros are
`64 - Nat.size value`, and its shift drops the leading one that is subtracted
here. -/
def log2Fx (value : ℕ) : ℤ :=
  let m := value * 2 ^ (64 - Nat.size value)
  let k := logSearch m 5 0
  let natural := logSeries (2 * logProbe m k - 2 ^ 64)
  let part := natural + mulFraction natural invLn2Fx
  ((Nat.size value : ℤ) - 33) * 2 ^ 56 + ((k * 2 ^ 51 + part / 2 ^ 8 : ℕ) : ℤ)

/-- Logarithms of nearby numbers no smaller than one. -/
theorem log_close (a b d : ℝ) (ha : 1 ≤ a) (hd : d ≤ 1 / 1000) (h : |a - b| ≤ d) :
    |Real.log a - Real.log b| ≤ 5 / 4 * d := by
  have h' := abs_le.mp h
  have hb : 999 / 1000 ≤ b := by linarith
  have hd0 : 0 ≤ d := (abs_nonneg _).trans h
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div ha0.ne' hb0.ne'] at h1
  rw [Real.log_div hb0.ne' ha0.ne'] at h2
  have h3 : a / b - 1 ≤ 5 / 4 * d := by
    rw [sub_le_iff_le_add, div_le_iff₀ hb0]; nlinarith
  have h4 : b / a - 1 ≤ 5 / 4 * d := by
    rw [sub_le_iff_le_add, div_le_iff₀ ha0]; nlinarith
  rw [abs_le]; constructor <;> linarith

/-- The fractional part: within `17/16` steps of the logarithm of the mantissa. -/
theorem logPart_error (m : ℕ) (hm0 : 2 ^ 63 ≤ m) (hm : m < 2 ^ 64) :
    let k := logSearch m 5 0
    let natural := logSeries (2 * logProbe m k - 2 ^ 64)
    |((k * 2 ^ 51 + (natural + mulFraction natural invLn2Fx) / 2 ^ 8 : ℕ) : ℝ) / 2 ^ 56 -
      Real.log (m / 2 ^ 63) / Real.log 2| ≤ 17 / 2 ^ 60 := by
  intro k natural
  obtain ⟨hk, hr0, hr1⟩ := logSearch_rest m hm0 hm
  have he := logProbe_error m k hm hk
  change 2 ^ 63 ≤ logProbe m k at hr0
  change (logProbe m k : ℝ) / 2 ^ 63 ≤ _ at hr1
  set z := 2 * logProbe m k - 2 ^ 64 with hz
  have hzR : (z : ℝ) / 2 ^ 64 = (logProbe m k : ℝ) / 2 ^ 63 - 1 := by
    rw [hz, Nat.cast_sub (by omega)]; cast_powers
    rw [show (2 : ℝ) ^ 64 = 2 * 2 ^ 63 by norm_num]; field_simp
  have hs := logSeries_error z (by rw [hzR]; linarith)
  have hnat : natural ≤ z := Nat.sub_le _ _
  have hnat1 : (natural : ℝ) / 2 ^ 64 ≤ 1 := by
    have h1 : (natural : ℝ) ≤ z := by exact_mod_cast hnat
    have := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ 64)
    linarith
  rw [hzR, add_sub_cancel] at hs
  change |(natural : ℝ) / 2 ^ 64 - _| ≤ _ at hs
  have hR1 : 1 ≤ (logProbe m k : ℝ) / 2 ^ 63 := by
    rw [one_le_div (by positivity)]
    have h := (Nat.cast_le (α := ℝ)).mpr hr0; cast_powers at h; exact h
  have hlc := log_close _ _ _ hR1 (by norm_num) he
  have hA : (0 : ℝ) < m / 2 ^ 63 := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  rw [Real.log_mul hA.ne' (nodeShare_pos k).ne',
    show Real.log (nodeShare k) = -(k / 32) * Real.log 2 by unfold nodeShare; rw [Real.log_exp]]
    at hlc
  have hi := invLn2Fx_error
  have hf := mulFraction_real natural invLn2Fx
  have hq := natDiv_real (natural + mulFraction natural invLn2Fx) (2 ^ 8) (by norm_num)
  obtain ⟨l1, l2⟩ := log_two_certified_bounds
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 1 / Real.log 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ hL0]; norm_num at l1; linarith
  have hLi : 0 < 1 / Real.log 2 := by positivity
  rw [Nat.cast_add] at hq ⊢
  generalize (natural + mulFraction natural invLn2Fx) / 2 ^ 8 = q at hq ⊢
  cast_powers at hq ⊢
  set F := (mulFraction natural invLn2Fx : ℝ)
  set P := (natural : ℝ)
  set I := (invLn2Fx : ℝ)
  set la := Real.log ((m : ℝ) / 2 ^ 63)
  set lr := Real.log ((logProbe m k : ℝ) / 2 ^ 63)
  set J := 1 / Real.log 2
  have hP0 : 0 ≤ P / 2 ^ 64 := by positivity
  -- Down from 64 to 56 bits.
  have b1 : |(q : ℝ) / 2 ^ 56 - (P + F) / 2 ^ 64| ≤ 1 / 2 ^ 56 := by
    rw [show (q : ℝ) / 2 ^ 56 - (P + F) / 2 ^ 64 = (q - (P + F) / 2 ^ 8) / 2 ^ 56 by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
  -- From the natural logarithm to base two.
  have b2 : |(F - P * I / 2 ^ 64) / 2 ^ 64| ≤ 1 / 2 ^ 64 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]; constructor <;> linarith [hf.1, hf.2]
  have b3 : |P / 2 ^ 64 * (1 + I / 2 ^ 64 - J)| ≤ 1 * (1 / 2 ^ 64) := by
    rw [abs_mul, abs_of_nonneg hP0]
    exact mul_le_mul hnat1 hi (abs_nonneg _) (by norm_num)
  have b4 : |(P / 2 ^ 64 - lr + (lr - (la + -(k / 32) * Real.log 2))) * J| ≤
      (2 / 2 ^ 64 + 5 / 4 * (4 / 2 ^ 64)) * (3 / 2) := by
    rw [abs_mul, abs_of_pos hLi]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hs hlc)) hL hLi.le (by positivity)
  have hJ : Real.log 2 * J = 1 := by simp only [J]; field_simp
  rw [show ((k : ℝ) * 2 ^ 51 + q) / 2 ^ 56 - la / Real.log 2 =
      (q / 2 ^ 56 - (P + F) / 2 ^ 64) + (F - P * I / 2 ^ 64) / 2 ^ 64 +
        P / 2 ^ 64 * (1 + I / 2 ^ 64 - J) +
        (P / 2 ^ 64 - lr + (lr - (la + -(k / 32) * Real.log 2))) * J by
    rw [show la / Real.log 2 = la * J by simp only [J]; ring]
    linear_combination (-(k : ℝ) / 32) * hJ]
  refine (abs_add_four_le _ _ _ _).trans
    ((add_le_add (add_le_add (add_le_add b1 b2) b3) b4).trans ?_)
  norm_num

/-- The computed logarithm is within `17/16` of a step of `2^-56` of the real one,
for every nonzero argument. -/
theorem log2Fx_error (value : ℕ) (hv0 : 0 < value) (hv : value < 2 ^ 64) :
    |(log2Fx value : ℝ) / 2 ^ 56 - Real.log (value / 2 ^ 32) / Real.log 2| ≤ 17 / 2 ^ 60 := by
  have hs1 : Nat.size value ≤ 64 := Nat.size_le.mpr hv
  have hs0 : 0 < Nat.size value := Nat.size_pos.mpr hv0
  have hlt := Nat.lt_size_self value
  have hge : 2 ^ (Nat.size value - 1) ≤ value := Nat.lt_size.mp (by omega)
  have hm : value * 2 ^ (64 - Nat.size value) < 2 ^ 64 := by
    calc _ < 2 ^ Nat.size value * 2 ^ (64 - Nat.size value) :=
          Nat.mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have hm0 : 2 ^ 63 ≤ value * 2 ^ (64 - Nat.size value) := by
    calc 2 ^ 63 = 2 ^ (Nat.size value - 1) * 2 ^ (64 - Nat.size value) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hge
  have h := logPart_error _ hm0 hm
  have hvR : (0 : ℝ) < value := by exact_mod_cast hv0
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (((value * 2 ^ (64 - Nat.size value) : ℕ) : ℝ) / 2 ^ 63) / Real.log 2 =
      Real.log (value / 2 ^ 32) / Real.log 2 - ((Nat.size value : ℝ) - 33) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hs1]
    field_simp
    push_cast
    ring
  simp only at h
  rw [hlog] at h
  unfold log2Fx
  simp only
  rw [Int.cast_add, Int.cast_natCast]
  refine le_of_eq_of_le ?_ h
  congr 1
  push_cast
  ring

end DecoSpec
