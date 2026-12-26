import DecoSpec.Basic
import DecoSpec.FixedTables

/-! The exponential kernels of `src/fixed.rs`: `uptake` and `ramp_uptake`.

For a duration `t` and a half-time `h`, both in milliseconds, the first is
`1 - 2^(-t/h)`, how far a tissue moves towards a steady inspired pressure. The
second is `1 - (1 - 2^(-t/h)) / (ln 2 · t/h)`, the same for a pressure change
that arrives steadily over `t`.

The computed uptake is within `(t + 8) / 2^64` of the real one for every
duration, and the computed ramp within `(7 t + 70) / 2^64` for up to `2^50`
milliseconds. The part that grows with `t` is the rounded reciprocal of the
half-time, which acts like a half-time a hair longer; so over a dive it adds up
to the length of the dive and not to the number of updates. -/
namespace DecoSpec

-- Literal powers such as `2 ^ 64` unfold deeper than the default allows.
set_option maxRecDepth 20000

/-! ### Alternating series -/

/-- The Horner loop of `decay_series` and `ramp_series`, last coefficient first. -/
def horner (y : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => mulFraction y (c - horner y cs)

noncomputable def realHorner (u : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => u * (c - realHorner u cs)

/-- No subtraction in the loop wraps: the tail is at most the next coefficient,
which is at most this one. -/
theorem horner_le_head (y : ℕ) (hy : y < 2 ^ 64) (c : ℕ) (cs : List ℕ)
    (h : (c :: cs).Pairwise (· ≥ ·)) : horner y cs ≤ c := by
  cases cs with
  | nil => exact Nat.zero_le _
  | cons d ds =>
    have hd : d ≤ c := (List.pairwise_cons.mp h).1 d (by simp)
    rw [horner, mulFraction_comm]
    exact ((mulFraction_le _ _ hy).trans (Nat.sub_le _ _)).trans hd

/-- The computed series is within two steps of the exact polynomial. -/
theorem horner_error (y : ℕ) (hy : (y : ℝ) / 2 ^ 64 ≤ 1 / 3) (hy' : y < 2 ^ 64) :
    ∀ (cs : List ℕ) (rs : List ℝ),
      List.Forall₂ (fun (c : ℕ) (r : ℝ) => |(c : ℝ) / 2 ^ 64 - r| ≤ 1 / 2 ^ 64) cs rs →
      cs.Pairwise (· ≥ ·) →
      |(horner y cs : ℝ) / 2 ^ 64 - realHorner (y / 2 ^ 64) rs| ≤ 2 / 2 ^ 64 := by
  intro cs
  induction cs with
  | nil =>
    intro rs h _
    cases h
    simp only [horner, realHorner, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    positivity
  | cons c cs ih =>
    intro rs h hs
    cases h with
    | @cons _ r _ rs hcr hrest =>
    have hi := ih rs hrest (List.pairwise_cons.mp hs).2
    have hle := horner_le_head y hy' c cs hs
    have hm := mulFraction_real y (c - horner y cs)
    rw [Nat.cast_sub hle] at hm
    simp only [horner, realHorner]
    generalize hS : (2 : ℝ) ^ 64 = S at *
    have hS0 : 0 < S := by rw [← hS]; positivity
    set u := (y : ℝ) / S
    have hu0 : 0 ≤ u := by positivity
    set z := (mulFraction y (c - horner y cs) : ℝ)
    set T := (horner y cs : ℝ)
    have hz : |z / S - u * (c / S - T / S)| ≤ 1 / S := by
      rw [show z / S - u * (c / S - T / S) = (z - y * (c - T) / S) / S by
        simp only [u]; field_simp, abs_div, abs_of_pos hS0]
      refine div_le_div_of_nonneg_right ?_ hS0.le
      rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
    have hd : |u * ((c / S - r) - (T / S - realHorner u rs))| ≤ 1 / 3 * (3 / S) := by
      rw [abs_mul, abs_of_nonneg hu0]
      refine mul_le_mul hy ((abs_sub _ _).trans ?_) (abs_nonneg _) (by norm_num)
      calc _ ≤ 1 / S + 2 / S := add_le_add hcr hi
        _ = 3 / S := by ring
    calc |z / S - u * (r - realHorner u rs)|
        = |(z / S - u * (c / S - T / S)) + u * ((c / S - r) - (T / S - realHorner u rs))| := by
          congr 1; ring
      _ ≤ 1 / S + 1 / 3 * (3 / S) := (abs_add_le _ _).trans (add_le_add hz hd)
      _ = 2 / S := by ring

/-- `decay_series`: `1 - e^(-y)`. -/
def decaySeries (y : ℕ) : ℕ := y - mulFraction y (horner y (invFactorial.take 7))

theorem horner_lt (y : ℕ) (hy : y < 2 ^ 64) (n : ℕ) :
    horner y (invFactorial.take n) < 2 ^ 64 := by
  have hp : ((2 ^ 64 - 1) :: invFactorial.take n).Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr ⟨fun c hc => by
      have := invFactorial_lt c (List.mem_of_mem_take hc); omega,
      invFactorial_sorted.sublist (List.take_sublist _ _)⟩
  have := horner_le_head y hy _ _ hp
  omega

theorem decaySeries_le (y : ℕ) : decaySeries y ≤ y := Nat.sub_le _ _

/-- Within `ln 2 / 32` the series is within two steps of `1 - e^(-y)`. -/
theorem decaySeries_error (y : ℕ) (hy : (y : ℝ) / 2 ^ 64 ≤ 1 / 40) :
    |(decaySeries y : ℝ) / 2 ^ 64 - (1 - Real.exp (-(y / 2 ^ 64)))| ≤ 2 / 2 ^ 64 := by
  have hy' : y < 2 ^ 64 := by
    have h : (y : ℝ) < 2 ^ 64 := by
      rw [div_le_iff₀ (by positivity)] at hy
      have : (0 : ℝ) < 2 ^ 64 := by positivity
      linarith
    have h' : (y : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by cast_powers; exact h
    exact Nat.cast_lt.mp h'
  have hh := horner_error y (hy.trans (by norm_num)) hy' (invFactorial.take 7)
    (realInvFactorial.take 7) (List.forall₂_take 7 invFactorial_error)
    (invFactorial_sorted.sublist (List.take_sublist _ _))
  have hlt := horner_lt y hy' 7
  have hm := mulFraction_real y (horner y (invFactorial.take 7))
  have hle := mulFraction_le y _ hlt
  unfold decaySeries
  rw [Nat.cast_sub hle]
  generalize horner y (invFactorial.take 7) = t at hh hm ⊢
  have hu0 : (0 : ℝ) ≤ y / 2 ^ 64 := by positivity
  have hexp := Real.exp_bound (x := -((y : ℝ) / 2 ^ 64))
    (by rw [abs_neg, abs_of_nonneg hu0]; linarith) (n := 9) (by norm_num)
  have hrem : |-((y : ℝ) / 2 ^ 64)| ^ 9 * (((9 : ℕ).succ : ℝ) / ((9 : ℕ).factorial * (9 : ℕ))) ≤
      1 / 4 / 2 ^ 64 := by
    rw [abs_neg, abs_of_nonneg hu0]
    calc _ ≤ (1 / 40 : ℝ) ^ 9 * (((9 : ℕ).succ : ℝ) / ((9 : ℕ).factorial * (9 : ℕ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hy 9) (by positivity)
      _ ≤ 1 / 4 / 2 ^ 64 := by norm_num [Nat.factorial]
  have hexp := hexp.trans hrem
  generalize hS : (2 : ℝ) ^ 64 = S at *
  have hS0 : 0 < S := by rw [← hS]; positivity
  set u := (y : ℝ) / S
  have hpoly : ∑ m ∈ Finset.range 9, (-u) ^ m / (m.factorial : ℝ) =
      1 - u + u * realHorner u (realInvFactorial.take 7) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, realInvFactorial, List.take,
      realHorner, Nat.factorial]
    push_cast
    ring
  rw [hpoly] at hexp
  set H := realHorner u (realInvFactorial.take 7)
  set z := (mulFraction y t : ℝ)
  have hz : |z / S - u * (t / S)| ≤ 1 / S := by
    rw [show z / S - u * (t / S) = (z - y * t / S) / S by simp only [u]; field_simp,
      abs_div, abs_of_pos hS0]
    refine div_le_div_of_nonneg_right ?_ hS0.le
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
  have hd : |u * (t / S - H)| ≤ 1 / 40 * (2 / S) := by
    rw [abs_mul, abs_of_nonneg hu0]
    exact mul_le_mul hy hh (abs_nonneg _) (by norm_num)
  calc |(y - z) / S - (1 - Real.exp (-u))|
      = |(Real.exp (-u) - (1 - u + u * H)) - (z / S - u * (t / S)) - u * (t / S - H)| := by
        congr 1; simp only [u]; ring
    _ ≤ 1 / 4 / S + 1 / S + 1 / 40 * (2 / S) :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hexp hz)) hd)
    _ ≤ 2 / S := by
        rw [show 1 / 4 / S + 1 / S + 1 / 40 * (2 / S) = (13 / 10) / S by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hS0.le

/-! ### Uptake -/

/-- `uptake`, up to one whole half-time: a table node and a series step. -/
def uptakeWithin (part : ℕ) : ℕ :=
  let node := nodeUptake.getD (part / 2 ^ 59) 0
  let step := decaySeries (mulFraction (part % 2 ^ 59) ln2Fx)
  if node = 0 then step else node + mulFraction (2 ^ 64 - node) step

/-- `uptake`: what is left halves with every whole half-time. -/
def uptakeFx (whole part : ℕ) : ℕ :=
  if whole = 0 then uptakeWithin part
  else if whole < 64 then (2 ^ 64 - 1) - ((2 ^ 64 - 1) - uptakeWithin part) / 2 ^ whole
  else 2 ^ 64 - 1

theorem exp_neg_lipschitz (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
    intro a b ha hab
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]
    have h2 := Real.add_one_le_exp (-(b - a))
    have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [h3]; nlinarith [Real.exp_pos (-a)]
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)]; exact key x y hx h
  · rw [abs_sub_comm (Real.exp _), abs_of_nonneg (by linarith : 0 ≤ x - y)]; exact key y x hy h

theorem uptakeWithin_error (part : ℕ) (hp : part < 2 ^ 64) :
    uptakeWithin part < 2 ^ 64 ∧
      |(uptakeWithin part : ℝ) / 2 ^ 64 - (1 - Real.exp (-(part / 2 ^ 64 * Real.log 2)))| ≤
        6 / 2 ^ 64 := by
  have hi : part / 2 ^ 59 < 32 := by omega
  have hrest : part % 2 ^ 59 < 2 ^ 59 := Nat.mod_lt _ (by positivity)
  have hnode := nodeUptake_error _ hi
  obtain ⟨-, -, hnlt, hn0⟩ := nodeUptake_certificate _ hi
  have hsplit : (part : ℝ) / 2 ^ 64 =
      ((part / 2 ^ 59 : ℕ) : ℝ) / 32 + ((part % 2 ^ 59 : ℕ) : ℝ) / 2 ^ 64 := by
    have h := (Nat.cast_inj (R := ℝ)).mpr (Nat.div_add_mod part (2 ^ 59))
    rw [Nat.cast_add, Nat.cast_mul] at h
    rw [← h]; cast_powers
    rw [add_div]; congr 1
    rw [show (2 : ℝ) ^ 64 = 2 ^ 59 * 32 by norm_num]; field_simp
  unfold uptakeWithin
  simp only
  generalize hidx : part / 2 ^ 59 = i at *
  generalize part % 2 ^ 59 = rest at *
  set node := nodeUptake.getD i 0
  have hrR : (rest : ℝ) / 2 ^ 64 ≤ 1 / 32 := by
    have : (rest : ℝ) ≤ 2 ^ 59 := by
      have := (Nat.cast_le (α := ℝ)).mpr hrest.le; cast_powers at this; exact this
    calc (rest : ℝ) / 2 ^ 64 ≤ 2 ^ 59 / 2 ^ 64 := div_le_div_of_nonneg_right this (by positivity)
      _ = 1 / 32 := by norm_num
  have hrR0 : (0 : ℝ) ≤ (rest : ℝ) / 2 ^ 64 := by positivity
  obtain ⟨hl1, hl2⟩ := log_two_certified_bounds
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 ≤ 7 / 10 := hl2.trans (by norm_num)
  -- The argument of the series.
  have hy := mulFraction_real rest ln2Fx
  have hln := ln2Fx_error
  set y := mulFraction rest ln2Fx
  have hyv : |(y : ℝ) / 2 ^ 64 - rest / 2 ^ 64 * Real.log 2| ≤ 2 / 2 ^ 64 := by
    generalize hS : (2 : ℝ) ^ 64 = S at *
    have hS0 : 0 < S := by rw [← hS]; positivity
    have h1 : |(y : ℝ) / S - rest / S * (ln2Fx / S)| ≤ 1 / S := by
      rw [show (y : ℝ) / S - rest / S * (ln2Fx / S) = (y - rest * ln2Fx / S) / S by field_simp,
        abs_div, abs_of_pos hS0]
      refine div_le_div_of_nonneg_right ?_ hS0.le
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have h2 : |(rest : ℝ) / S * (ln2Fx / S - Real.log 2)| ≤ 1 * (1 / S) := by
      rw [abs_mul, abs_of_nonneg hrR0]
      exact mul_le_mul (by linarith) hln (abs_nonneg _) (by norm_num)
    calc _ = |((y : ℝ) / S - rest / S * (ln2Fx / S)) +
          rest / S * (ln2Fx / S - Real.log 2)| := by congr 1; ring
      _ ≤ 1 / S + 1 * (1 / S) := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 2 / S := by ring
  have hv1 : (rest : ℝ) / 2 ^ 64 * Real.log 2 ≤ 1 / 32 * (7 / 10) :=
    mul_le_mul hrR hL1 hL0.le (by norm_num)
  have hv0 : 0 ≤ (rest : ℝ) / 2 ^ 64 * Real.log 2 := mul_nonneg hrR0 hL0.le
  have hy40 : (y : ℝ) / 2 ^ 64 ≤ 1 / 40 := by
    have := (abs_le.mp hyv).2
    have : (2 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have hser := decaySeries_error y hy40
  have hstepy := decaySeries_le y
  have hylt : y < 2 ^ 59 := (mulFraction_le rest ln2Fx (by unfold ln2Fx; norm_num)).trans_lt hrest
  set step := decaySeries y
  set v := (rest : ℝ) / 2 ^ 64 * Real.log 2
  have hstep : |(step : ℝ) / 2 ^ 64 - (1 - Real.exp (-v))| ≤ 4 / 2 ^ 64 := by
    have h1 := exp_neg_lipschitz (y / 2 ^ 64) v (by positivity) hv0
    have h2 := h1.trans hyv
    calc _ = |((step : ℝ) / 2 ^ 64 - (1 - Real.exp (-(y / 2 ^ 64)))) -
          (Real.exp (-(y / 2 ^ 64)) - Real.exp (-v))| := by congr 1; ring
      _ ≤ 2 / 2 ^ 64 + 2 / 2 ^ 64 := (abs_sub _ _).trans (add_le_add hser h2)
      _ = 4 / 2 ^ 64 := by ring
  have hexp : Real.exp (-((part : ℝ) / 2 ^ 64 * Real.log 2)) =
      Real.exp (-((i : ℝ) / 32) * Real.log 2) * Real.exp (-v) := by
    rw [← Real.exp_add, hsplit]; congr 1; simp only [v]; ring
  rw [hexp]
  by_cases hzero : node = 0
  · rw [ite_eq_left hzero]
    have hi0 : i = 0 := hn0 hzero
    refine ⟨by omega, ?_⟩
    rw [hi0]
    simp only [Nat.cast_zero, zero_div, neg_zero, zero_mul, Real.exp_zero, one_mul]
    exact hstep.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · rw [ite_eq_right hzero]
    have hprod := mulFraction_real (2 ^ 64 - node) step
    have hple : mulFraction (2 ^ 64 - node) step < 2 ^ 64 - node := by
      unfold mulFraction
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega)] at hprod
    cast_powers at hprod
    rw [Nat.cast_add]
    set z := (mulFraction (2 ^ 64 - node) step : ℝ)
    set En := Real.exp (-((i : ℝ) / 32) * Real.log 2)
    have hEn0 : 0 < En := Real.exp_pos _
    have hEn1 : En ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by
        have : (0 : ℝ) ≤ (i : ℝ) / 32 := by positivity
        linarith) hL0.le)
    have hs1 : (step : ℝ) / 2 ^ 64 ≤ 1 := by
      have : (step : ℝ) ≤ y := by exact_mod_cast hstepy
      have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 64)
      linarith
    have hs0 : (0 : ℝ) ≤ (step : ℝ) / 2 ^ 64 := by positivity
    generalize hS : (2 : ℝ) ^ 64 = S at *
    have hS0 : 0 < S := by rw [← hS]; positivity
    set n := (node : ℝ) / S
    set s := (step : ℝ) / S
    have hz : |z / S - (1 - n) * s| ≤ 1 / S := by
      rw [show z / S - (1 - n) * s = (z - (S - node) * step / S) / S by
        simp only [n, s]; field_simp, abs_div, abs_of_pos hS0]
      refine div_le_div_of_nonneg_right ?_ hS0.le
      rw [abs_le]; constructor <;> linarith [hprod.1, hprod.2]
    have h1 : |(n - (1 - En)) * (1 - s)| ≤ 1 / S * 1 := by
      rw [abs_mul]
      exact mul_le_mul hnode (by rw [abs_of_nonneg (by linarith)]; linarith) (abs_nonneg _)
        (by positivity)
    have h2 : |En * (s - (1 - Real.exp (-v)))| ≤ 1 * (4 / S) := by
      rw [abs_mul, abs_of_pos hEn0]
      exact mul_le_mul hEn1 hstep (abs_nonneg _) (by norm_num)
    calc |((node : ℝ) + z) / S - (1 - En * Real.exp (-v))|
        = |(z / S - (1 - n) * s) + (n - (1 - En)) * (1 - s) +
            En * (s - (1 - Real.exp (-v)))| := by congr 1; simp only [n]; ring
      _ ≤ 1 / S + 1 / S * 1 + 1 * (4 / S) :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hz h1)) h2)
      _ = 6 / S := by ring

theorem uptakeFx_error (whole part : ℕ) (hp : part < 2 ^ 64) :
    uptakeFx whole part < 2 ^ 64 ∧
      |(uptakeFx whole part : ℝ) / 2 ^ 64 -
        (1 - Real.exp (-((whole + part / 2 ^ 64) * Real.log 2)))| ≤ 8 / 2 ^ 64 := by
  obtain ⟨hlt, herr⟩ := uptakeWithin_error part hp
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS0 : (0 : ℝ) < 2 ^ 64 := by positivity
  have hsplit : Real.exp (-((whole + (part : ℝ) / 2 ^ 64) * Real.log 2)) =
      Real.exp (-(part / 2 ^ 64 * Real.log 2)) / 2 ^ whole := by
    rw [show -((whole + (part : ℝ) / 2 ^ 64) * Real.log 2) =
      -(part / 2 ^ 64 * Real.log 2) - whole * Real.log 2 by ring, Real.exp_sub,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hE0 := Real.exp_pos (-((part : ℝ) / 2 ^ 64 * Real.log 2))
  have hE1 : Real.exp (-((part : ℝ) / 2 ^ 64 * Real.log 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (part : ℝ) / 2 ^ 64 * Real.log 2 := by positivity
      linarith)
  unfold uptakeFx
  split_ifs with h0 h1
  · subst h0
    refine ⟨hlt, ?_⟩
    rw [hsplit, pow_zero, div_one]
    exact herr.trans (div_le_div_of_nonneg_right (by norm_num) hS0.le)
  · refine ⟨(Nat.sub_le _ _).trans_lt (by norm_num), ?_⟩
    rw [hsplit]
    set w := uptakeWithin part
    have hq := natDiv_real ((2 ^ 64 - 1) - w) (2 ^ whole) (by positivity)
    have hqle : ((2 ^ 64 - 1) - w) / 2 ^ whole ≤ 2 ^ 64 - 1 :=
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    rw [Nat.cast_sub hqle, Nat.cast_sub Nat.one_le_two_pow]
    rw [Nat.cast_sub (by omega), Nat.cast_sub Nat.one_le_two_pow] at hq
    generalize ((2 ^ 64 - 1) - w) / 2 ^ whole = q at hq ⊢
    cast_powers at hq ⊢
    have hP : (2 : ℝ) ≤ 2 ^ whole := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ whole := pow_le_pow_right₀ (by norm_num) (by omega)
    generalize hS : (2 : ℝ) ^ 64 = S at *
    set P := (2 : ℝ) ^ whole
    set E := Real.exp (-((part : ℝ) / S * Real.log 2))
    have hP0 : 0 < P := by linarith
    have ha : |(S - 1 - q) / S - (1 - (S - 1 - w) / P / S)| ≤ 2 / S := by
      rw [show (S - 1 - (q : ℝ)) / S - (1 - (S - 1 - w) / P / S) = ((S - 1 - w) / P - q - 1) / S by
        field_simp; ring, abs_div, abs_of_pos hS0]
      refine div_le_div_of_nonneg_right ?_ hS0.le
      rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
    have hb : |((w : ℝ) / S - (1 - E) + 1 / S) / P| ≤ 6 / S := by
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
      have : |(w : ℝ) / S - (1 - E) + 1 / S| ≤ 6 / S + 1 / S := by
        refine (abs_add_le _ _).trans (add_le_add herr ?_)
        rw [abs_of_pos (by positivity)]
      have h6 : 0 ≤ 6 / S := by positivity
      have : 6 / S + 1 / S ≤ 6 / S * 2 := by
        rw [show 6 / S + 1 / S = 7 / S by ring, show 6 / S * 2 = 12 / S by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hS0.le
      nlinarith
    calc |(S - 1 - (q : ℝ)) / S - (1 - E / P)|
        = |((S - 1 - (q : ℝ)) / S - (1 - (S - 1 - w) / P / S)) +
            ((w : ℝ) / S - (1 - E) + 1 / S) / P| := by congr 1; field_simp; ring
      _ ≤ 2 / S + 6 / S := (abs_add_le _ _).trans (add_le_add ha hb)
      _ = 8 / S := by ring
  · refine ⟨by norm_num, ?_⟩
    rw [hsplit, Nat.cast_sub Nat.one_le_two_pow]
    cast_powers
    have hP : (2 : ℝ) ^ 64 ≤ 2 ^ whole := pow_le_pow_right₀ (by norm_num) (by omega)
    generalize hS : (2 : ℝ) ^ 64 = S at *
    set P := (2 : ℝ) ^ whole
    have hP0 : 0 < P := lt_of_lt_of_le hS0 hP
    set E := Real.exp (-((part : ℝ) / S * Real.log 2))
    have hEP : E / P ≤ 1 / S := by
      calc E / P ≤ 1 / P := div_le_div_of_nonneg_right hE1 hP0.le
        _ ≤ 1 / S := one_div_le_one_div_of_le hS0 hP
    have hEP0 : 0 ≤ E / P := by positivity
    rw [show (S - 1) / S - (1 - E / P) = E / P - 1 / S by field_simp; ring]
    have h1S : 0 < 1 / S := by positivity
    have : 1 / S ≤ 8 / S := div_le_div_of_nonneg_right (by norm_num) hS0.le
    rw [abs_le]; constructor <;> linarith

/-! ### Durations over half-times -/

/-- The rounded reciprocal in `HalfTime`. -/
def reciprocal (h : ℕ) : ℕ := (2 ^ 64 - 1) / h

/-- `HalfTime::uptake`. -/
def uptakeOf (t h : ℕ) : ℕ := uptakeFx (t * reciprocal h / 2 ^ 64) (t * reciprocal h % 2 ^ 64)

/-- The number of half-times the reciprocal gives is at most the real one, and
short of it by at most `t / 2^64`. -/
theorem reciprocal_count (t h : ℕ) (hh : 0 < h) :
    (t : ℝ) * reciprocal h / 2 ^ 64 ≤ t / h ∧
      (t : ℝ) / h - t / 2 ^ 64 ≤ t * reciprocal h / 2 ^ 64 := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : reciprocal h * h ≤ 2 ^ 64 := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have h2 : 2 ^ 64 ≤ reciprocal h * h + h := by
    have := Nat.div_add_mod (2 ^ 64 - 1) h
    have := Nat.mod_lt (2 ^ 64 - 1) hh
    unfold reciprocal; rw [mul_comm]; omega
  have h1' := (Nat.cast_le (α := ℝ)).mpr h1
  have h2' := (Nat.cast_le (α := ℝ)).mpr h2
  cast_powers at h1' h2'
  set r := (reciprocal h : ℝ)
  have hS0 : (0 : ℝ) < 2 ^ 64 := by positivity
  generalize (2 : ℝ) ^ 64 = S at *
  have ht : (0 : ℝ) ≤ t := by positivity
  constructor
  · rw [div_le_div_iff₀ hS0 hhR]; nlinarith
  · rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hhR hS0]; nlinarith

/-- The whole and fractional half-times add up to the product. -/
theorem count_split (x : ℕ) :
    ((x / 2 ^ 64 : ℕ) : ℝ) + ((x % 2 ^ 64 : ℕ) : ℝ) / 2 ^ 64 = x / 2 ^ 64 := by
  have h := (Nat.cast_inj (R := ℝ)).mpr (Nat.div_add_mod x (2 ^ 64))
  rw [Nat.cast_add, Nat.cast_mul] at h
  rw [← h]; cast_powers
  field_simp

/-- The computed uptake is within `(t + 8) / 2^64` of `1 - 2^(-t/h)`, for every
duration and half-time in milliseconds. -/
theorem uptakeOf_error (t h : ℕ) (hh : 0 < h) :
    uptakeOf t h < 2 ^ 64 ∧
      |(uptakeOf t h : ℝ) / 2 ^ 64 - (1 - Real.exp (-(t / h * Real.log 2)))| ≤
        ((t : ℝ) + 8) / 2 ^ 64 := by
  obtain ⟨hlt, herr⟩ := uptakeFx_error (t * reciprocal h / 2 ^ 64) (t * reciprocal h % 2 ^ 64)
    (Nat.mod_lt _ (Nat.two_pow_pos 64))
  refine ⟨hlt, ?_⟩
  rw [count_split, Nat.cast_mul] at herr
  obtain ⟨hc1, hc2⟩ := reciprocal_count t h hh
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 ≤ 1 := log_two_certified_bounds.2.trans (by norm_num)
  unfold uptakeOf
  set U := (uptakeFx (t * reciprocal h / 2 ^ 64) (t * reciprocal h % 2 ^ 64) : ℝ)
  have hS0 : (0 : ℝ) < 2 ^ 64 := by positivity
  generalize (2 : ℝ) ^ 64 = S at *
  set x' := (t : ℝ) * reciprocal h / S
  set x := (t : ℝ) / h
  have hx'0 : 0 ≤ x' := by positivity
  have hlip := exp_neg_lipschitz (x' * Real.log 2) (x * Real.log 2) (by positivity) (by positivity)
  have hd : |x' * Real.log 2 - x * Real.log 2| ≤ t / S := by
    rw [← sub_mul, abs_mul, abs_of_pos hL0, abs_sub_comm, abs_of_nonneg (by linarith)]
    have : 0 ≤ (t : ℝ) / S := by positivity
    nlinarith
  calc |U / S - (1 - Real.exp (-(x * Real.log 2)))|
      = |(U / S - (1 - Real.exp (-(x' * Real.log 2)))) -
          (Real.exp (-(x' * Real.log 2)) - Real.exp (-(x * Real.log 2)))| := by congr 1; ring
    _ ≤ 8 / S + t / S := (abs_sub _ _).trans (add_le_add herr (hlip.trans hd))
    _ = (t + 8) / S := by ring

end DecoSpec
