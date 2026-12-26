import DecoSpec.FixedArithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The constants of `src/fixed_tables.rs`, certified against the real numbers
they stand for.

`verification/check_fixed_model.py` checks that the literals here are the ones
in the Rust source. Each is within one step of `2^-64` of its value. -/
namespace DecoSpec

/-- A rational enclosure obtained from the logarithm series with a proved tail. -/
theorem log_two_certified_bounds :
    693147180559945309417230 / (10 : ℝ) ^ 24 ≤ Real.log 2 ∧
    Real.log 2 ≤ 693147180559945309417234 / (10 : ℝ) ^ 24 := by
  have t : |(2⁻¹ : ℝ)| = 2⁻¹ := by rw [abs_of_pos]; norm_num
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 80
  rw [t] at h
  norm_num1 at h
  rw [one_div (2 : ℝ), Real.log_inv] at h
  have hb := abs_le.mp h
  constructor <;> linarith

/-- `LN_2`. -/
def ln2Fx : ℕ := 0xb17217f7d1cf79ac

theorem ln2Fx_error : |(ln2Fx : ℝ) / 2 ^ 64 - Real.log 2| ≤ 1 / 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := log_two_certified_bounds
  unfold ln2Fx
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- `INV_LN_2_FRACTION`: the reciprocal of `ln 2`, less one. -/
def invLn2Fx : ℕ := 0x71547652b82fe177

theorem invLn2Fx_error : |1 + (invLn2Fx : ℝ) / 2 ^ 64 - 1 / Real.log 2| ≤ 1 / 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := log_two_certified_bounds
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 1 / Real.log 2 ≤ 1 / (693147180559945309417230 / (10 : ℝ) ^ 24) :=
    one_div_le_one_div_of_le (by norm_num) h1
  have h4 : 1 / (693147180559945309417234 / (10 : ℝ) ^ 24) ≤ 1 / Real.log 2 :=
    one_div_le_one_div_of_le hL h2
  unfold invLn2Fx
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- `NODE_UPTAKE`: `1 - 2^(-i/32)`. -/
def nodeUptake : List ℕ :=
  [0x0000000000000000, 0x057c4d248dd5fcc6, 0x0ada82eadb7933d4, 0x101b466423250a35,
   0x153f391822dbc6d1, 0x1a46f918837cb758, 0x1f332113d56b1eef, 0x24044868250dc8ab,
   0x28bb03352962950c, 0x2d57e26e0ed51ba6, 0x31db73eae07b7f1c, 0x3646427991d0d85d,
   0x3a98d5eeaaf92523, 0x3ed3b335998f6baa, 0x42f75c60a7f3c941, 0x470450b89d046117,
   0x4afb0ccc06219b7c, 0x4edc0a7e2d53da70, 0x52a7c115bd5eb53a, 0x565ea54b1583f108,
   0x5a0129564eaec716, 0x5d8fbcfcf3b697e7, 0x610acd9f6e5eee52, 0x6472c6462ab1aac7,
   0x67c80fae72475691, 0x6b0b10570108f69f, 0x6e3c2c8c54ee3cca, 0x715bc674ba32ac40,
   0x746a3e1c15742919, 0x7767f17f6d257ad9, 0x7a553c9833b784eb, 0x7d32796753d45e29]

/-- What the table certificate checks, in integers: the 32nd power of each
entry's complement brackets `2^-i`. -/
theorem nodeUptake_certificate : ∀ i < 32,
    (2 ^ 64 - nodeUptake.getD i 0 - 1) ^ 32 * 2 ^ i ≤ (2 ^ 64) ^ 32 ∧
      (2 ^ 64) ^ 32 ≤ (2 ^ 64 - nodeUptake.getD i 0 + 1) ^ 32 * 2 ^ i ∧
      nodeUptake.getD i 0 < 2 ^ 63 + 2 ^ 62 ∧ (nodeUptake.getD i 0 = 0 → i = 0) := by
  decide +kernel

theorem nodeUptake_error (i : ℕ) (hi : i < 32) :
    |(nodeUptake.getD i 0 : ℝ) / 2 ^ 64 - (1 - Real.exp (-(i / 32) * Real.log 2))| ≤ 1 / 2 ^ 64 := by
  obtain ⟨h1, h2, h3, -⟩ := nodeUptake_certificate i hi
  generalize nodeUptake.getD i 0 = m at h1 h2 h3 ⊢
  set x := Real.exp (-(i / 32) * Real.log 2)
  have hx0 : 0 < x := Real.exp_pos _
  -- `x^32 = 2^-i`.
  have hx : x ^ 32 * 2 ^ i = 1 := by
    rw [← Real.exp_nat_mul]
    have : ((2 : ℝ)) ^ i = Real.exp (i * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this, ← Real.exp_add]
    rw [show ((32 : ℕ) : ℝ) * (-(i / 32) * Real.log 2) + i * Real.log 2 = 0 by push_cast; ring,
      Real.exp_zero]
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  have h2' := (Nat.cast_le (α := ℝ)).mpr h2
  have hm1 : ((2 ^ 64 - m - 1 : ℕ) : ℝ) = 2 ^ 64 - m - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; cast_powers
  have hm2 : ((2 ^ 64 - m + 1 : ℕ) : ℝ) = 2 ^ 64 - m + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; cast_powers
  rw [Nat.cast_mul, Nat.cast_pow, hm1] at h1'
  rw [Nat.cast_mul, Nat.cast_pow (2 ^ 64 - m + 1), hm2] at h2'
  cast_powers at h1' h2'
  have hm0 : (0 : ℝ) ≤ 2 ^ 64 - m - 1 := by rw [← hm1]; positivity
  have hSx : ((2 : ℝ) ^ 64) ^ 32 = (x * 2 ^ 64) ^ 32 * 2 ^ i := by
    rw [mul_pow, mul_right_comm, hx, one_mul]
  rw [hSx] at h1' h2'
  generalize (2 : ℝ) ^ 64 = S at *
  have l1 : S - m - 1 ≤ x * S :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) (le_of_mul_le_mul_right h1' hp)
  have l2 : x * S ≤ S - m + 1 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by linarith) (le_of_mul_le_mul_right h2' hp)
  rw [show (m : ℝ) / S - (1 - x) = (m - S + x * S) / S by field_simp; ring,
    abs_div, abs_of_pos hS]
  refine div_le_div_of_nonneg_right ?_ hS.le
  rw [abs_le]; constructor <;> linarith

/-- `INV_FACTORIAL`: `1 / (i + 2)!`. -/
def invFactorial : List ℕ :=
  [0x8000000000000000, 0x2aaaaaaaaaaaaaab, 0x0aaaaaaaaaaaaaab, 0x0222222222222222,
   0x005b05b05b05b05b, 0x000d00d00d00d00d, 0x0001a01a01a01a02, 0x00002e3bc74aad8e,
   0x0000049f93edde28, 0x0000006b99159fd5, 0x00000008f76c77fc]

/-- The real coefficients `INV_FACTORIAL` rounds. -/
noncomputable def realInvFactorial : List ℝ :=
  [1 / 2, 1 / 6, 1 / 24, 1 / 120, 1 / 720, 1 / 5040, 1 / 40320, 1 / 362880, 1 / 3628800,
    1 / 39916800, 1 / 479001600]

theorem invFactorial_error :
    List.Forall₂ (fun (c : ℕ) (r : ℝ) => |(c : ℝ) / 2 ^ 64 - r| ≤ 1 / 2 ^ 64)
      invFactorial realInvFactorial := by
  unfold invFactorial realInvFactorial
  repeat' first
    | exact List.Forall₂.nil
    | refine List.Forall₂.cons (by rw [abs_le]; constructor <;> norm_num) ?_

theorem invFactorial_sorted : invFactorial.Pairwise (· ≥ ·) := by decide

theorem invFactorial_lt : ∀ c ∈ invFactorial, c < 2 ^ 64 := by decide

/-- `INV_INTEGER`: `1 / (i + 2)`. -/
def invInteger : List ℕ :=
  [0x8000000000000000, 0x5555555555555555, 0x4000000000000000, 0x3333333333333333,
   0x2aaaaaaaaaaaaaab, 0x2492492492492492, 0x2000000000000000, 0x1c71c71c71c71c72,
   0x199999999999999a, 0x1745d1745d1745d1]

/-- The real coefficients `INV_INTEGER` rounds. -/
noncomputable def realInvInteger : List ℝ :=
  [1 / 2, 1 / 3, 1 / 4, 1 / 5, 1 / 6, 1 / 7, 1 / 8, 1 / 9, 1 / 10, 1 / 11]

theorem invInteger_error :
    List.Forall₂ (fun (c : ℕ) (r : ℝ) => |(c : ℝ) / 2 ^ 64 - r| ≤ 1 / 2 ^ 64)
      invInteger realInvInteger := by
  unfold invInteger realInvInteger
  repeat' first
    | exact List.Forall₂.nil
    | refine List.Forall₂.cons (by rw [abs_le]; constructor <;> norm_num) ?_

theorem invInteger_sorted : invInteger.Pairwise (· ≥ ·) := by decide

theorem invInteger_lt : ∀ c ∈ invInteger, c < 2 ^ 64 := by decide

/-- `OTU_EXPONENT`: 0.83. -/
def otuExponentFx : ℕ := 0xd47ae147ae147ae1

theorem otuExponentFx_error : |(otuExponentFx : ℝ) / 2 ^ 64 - 83 / 100| ≤ 1 / 2 ^ 64 := by
  unfold otuExponentFx; rw [abs_le]; constructor <;> norm_num

/-- `CNS_FALL_FRACTION`: how many times the CNS limit halves per bar past its
table, less 14. -/
def cnsFallFx : ℕ := 0x267ef9bc299eb3c4

/-- `ln (8 / 3)`, from the logarithm series of `8 / 9` and that of two. -/
theorem log_eight_thirds_certified_bounds :
    980829253011726236856446 / (10 : ℝ) ^ 24 ≤ Real.log (8 / 3) ∧
      Real.log (8 / 3) ≤ 980829253011726236856456 / (10 : ℝ) ^ 24 := by
  have t : |(9⁻¹ : ℝ)| = 9⁻¹ := by rw [abs_of_pos]; norm_num
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(9⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 30
  rw [t] at h
  have h89 : Real.log (1 - 9⁻¹) = 2 * Real.log (8 / 3) - 3 * Real.log 2 := by
    have h1 : (1 - 9⁻¹ : ℝ) = (8 / 3) ^ 2 / 2 ^ 3 := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [h89] at h
  norm_num1 at h
  have hb := abs_le.mp h
  obtain ⟨l1, l2⟩ := log_two_certified_bounds
  constructor <;> linarith

theorem cnsFallFx_error :
    |14 + (cnsFallFx : ℝ) / 2 ^ 64 - 10 * Real.log (8 / 3) / Real.log 2| ≤ 1 / 2 ^ 64 := by
  obtain ⟨l1, l2⟩ := log_two_certified_bounds
  obtain ⟨e1, e2⟩ := log_eight_thirds_certified_bounds
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold cnsFallFx
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ hL]; norm_num at *; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hL]; norm_num at *; linarith

end DecoSpec
