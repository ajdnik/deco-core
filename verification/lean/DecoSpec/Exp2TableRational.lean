import DecoSpec.Exp2TableCertificate

/-! Computable rational form of the exp2 table certificate.

Each table entry's three inequalities are evaluated in exact rational arithmetic
by the kernel (`decide +kernel`; no `native_decide`, no compiler trust). The
lemmas below transfer those rational facts to the real-number certificate rule
`exp2_table_from_taylor`. -/
namespace DecoSpec

/-- Exact rational value of finite binary64 fields, using only natural powers:
`m * 2^(k - 1075)` with `k = max exponent 1`. -/
def binary64DecodeQ (negative : Bool) (exponent fraction : ℕ) : ℚ :=
  (if negative then -1 else 1) *
    (((if exponent = 0 then fraction else 2 ^ 52 + fraction) *
      2 ^ (if exponent = 0 then 1 else exponent) : ℕ) : ℚ) / ((2 ^ 1075 : ℕ) : ℚ)

set_option exponentiation.threshold 1100 in
theorem binary64DecodeQ_cast (negative : Bool) (exponent fraction : ℕ) :
    ((binary64DecodeQ negative exponent fraction : ℚ) : ℝ) =
      binary64Decode negative exponent fraction := by
  have hpow (k : ℕ) : (2 : ℝ) ^ ((k : ℤ) - 1075) = 2 ^ k / 2 ^ 1075 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    norm_cast
  unfold binary64DecodeQ binary64Decode
  by_cases he : exponent = 0
  · have h1 : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (1 : ℕ) / 2 ^ 1075 := by
      rw [show (-1074 : ℤ) = ((1 : ℕ) : ℤ) - 1075 by norm_num]
      exact hpow 1
    simp only [he, ite_true, h1]
    cases negative <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> push_cast <;> ring
  · simp only [he, ite_false, hpow]
    cases negative <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> push_cast <;> ring

/-- Rational counterpart of `logTwoCenter`. -/
def logTwoQ : ℚ := 693147180559945309417232 / 10 ^ 24

/-- Rational counterpart of `exp2TableTaylor`, as a computable sum. -/
def taylorQ (x : ℚ) : ℚ :=
  ∑ m ∈ Finset.range 20, x ^ m / (m.factorial : ℚ)

theorem taylorQ_cast (c : ℚ) :
    ((taylorQ (c * logTwoQ) : ℚ) : ℝ) = exp2TableTaylor (c : ℝ) := by
  unfold taylorQ exp2TableTaylor logTwoQ logTwoCenter
  push_cast
  rfl

/-- The three per-entry checks: argument range, offset size, Taylor accuracy. -/
def exp2EntryCheck (value offset : ℕ → ℚ) (i : ℕ) : Bool :=
  decide (|((i : ℚ) - 128) / 256 + offset i| ≤ 3 / 5) &&
  decide (|offset i| ≤ 1 / 2 ^ 39) &&
  decide (|value i - taylorQ ((((i : ℚ) - 128) / 256 + offset i) * logTwoQ)| ≤ 9 / 10 ^ 20)

/-- Passing checks yield the real-valued table facts used downstream. -/
theorem exp2_entry_of_checks (value offset : ℕ → ℚ)
    (h : (List.range 256).all (exp2EntryCheck value offset) = true)
    (i : ℕ) (hi : i < 256) :
    |((i : ℝ) - 128) / 256 + (offset i : ℝ)| ≤ 3 / 5 ∧
    |(offset i : ℝ)| ≤ 1 / 2 ^ 39 ∧
    |(value i : ℝ) - Real.exp ((((i : ℝ) - 128) / 256 + (offset i : ℝ)) * Real.log 2)| ≤
      1 / 10 ^ 19 := by
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold exp2EntryCheck at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have harg := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h1)
  have hoff := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h2)
  push_cast at harg hoff
  refine ⟨harg, hoff, ?_⟩
  have hval := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h3)
  rw [Rat.cast_abs, Rat.cast_sub, taylorQ_cast] at hval
  have hq : ((((i : ℚ) - 128) / 256 + offset i : ℚ) : ℝ) =
      ((i : ℝ) - 128) / 256 + (offset i : ℝ) := by push_cast; ring
  have hr : (((9 : ℚ) / 10 ^ 20 : ℚ) : ℝ) = 9 / 10 ^ 20 := by norm_num
  rw [hq, hr] at hval
  exact exp2_table_from_taylor _ _ harg hval

end DecoSpec
