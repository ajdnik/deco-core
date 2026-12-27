import DecoModel.Verification.Constructors
import DecoModel.Verification.Gases

/-!
# The gas helpers

`Gas::density`, `Gas::equivalent_narcotic_depth`, `Gas::best_mix` and `gas_used`: each is
the formula written here, with how far rounding can take it from the exact one. A best mix
is within both of its limits.
-/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM

namespace DecoLink

/-! ### The formulas -/

/-- The pressure at a depth under a flat 1 bar surface, held at `i64::MAX`. -/
def flatPressureFx (mpb : ℕ) (depth : ℤ) : ℤ :=
  min (DecoSpec.ambientFx (2 ^ 40) mpb depth) (2 ^ 63 - 1)

/-- The weight of a mix at 1 bar, in tenths of a g/m³ and steps of `2^-31`. -/
def mixWeight (g : deco_core.gas.Gas) : ℕ :=
  g.o2.val * 14102 + nitrogenShare g * 12346 + g.he.val * 1764

/-- `Gas::density`, in g/m³. -/
def densityFx (g : deco_core.gas.Gas) (p : ℤ) : ℕ :=
  ((p.toNat * mixWeight g + 2 ^ 39) / 2 ^ 40 + 5 * 2 ^ 31) / 2 ^ 31 / 10

/-- The nitrogen in air, 79%. -/
def airNitrogen : ℕ := 2 ^ 31 - 450971566

/-- The pressure of air that is as narcotic as a mix at the pressure `p`. -/
def onAirFx (narcotic : deco_core.gas.Narcotic) (g : deco_core.gas.Gas) (p : ℤ) : ℤ :=
  match narcotic with
  | .Nitrogen =>
    min (DecoSpec.divideByShare (DecoSpec.portionFx p (nitrogenShare g)) airNitrogen : ℤ)
      (2 ^ 63 - 1)
  | .NitrogenAndOxygen => DecoSpec.portionFx p (2 ^ 31 - g.he.val)

/-- `Gas::equivalent_narcotic_depth`. -/
def narcoticDepthFx (narcotic : deco_core.gas.Narcotic) (g : deco_core.gas.Gas) (mpb : ℕ)
    (depth : ℤ) : ℤ :=
  max (waterDepthFx (onAirFx narcotic g (flatPressureFx mpb depth) - 2 ^ 40) mpb) 0

/-- `share_within`: the share of `ambient` that comes to `limit`, rounded down. -/
def shareWithinFx (limit ambient : ℤ) : ℕ :=
  if ambient ≤ limit then 2 ^ 31
  else DecoSpec.shareFx limit.toNat ambient.toNat / 2 ^ 33 - 1

/-- The share of a best mix that is not helium: `p` is the pressure at depth, `air` the
one where air is as narcotic as allowed, and `o2` the oxygen the limit allows. -/
def notHeliumFx (narcotic : deco_core.gas.Narcotic) (air p : ℤ) (o2 : ℕ) : ℕ :=
  match narcotic with
  | .Nitrogen => min (o2 + shareWithinFx (DecoSpec.portionFx air airNitrogen) p) (2 ^ 31)
  | .NitrogenAndOxygen => shareWithinFx air p

/-- `Gas::best_mix`: the oxygen and the helium. -/
def bestMixFx (narcotic : deco_core.gas.Narcotic) (limit air p : ℤ) : ℕ × ℕ :=
  let o2 := shareWithinFx limit p
  let rest := notHeliumFx narcotic air p o2
  (min o2 rest, 2 ^ 31 - rest)

/-- What a diver at the pressure `p` breathes in a minute, for `rate` at 1 bar. -/
def perMinuteFx (rate p : ℤ) : ℕ := (rate.toNat * p.toNat + 2 ^ 39) / 2 ^ 40

/-- `gas_used`, in microlitres: `rate` microlitres a minute for `t` milliseconds. -/
def gasUsedFx (rate p : ℤ) (t : ℕ) : ℕ := (perMinuteFx rate p * t + 30000) / 60000

/-! ### How far rounding can take them -/

/-- The density is within half a g/m³ of the exact one, give or take `2^-32`. Both sides
are in steps of `2^-72` g/m³. -/
theorem densityFx_error (g : deco_core.gas.Gas) (p : ℤ) :
    |(densityFx g p : ℤ) * (10 * 2 ^ 71) - (p.toNat * mixWeight g : ℕ)| ≤ 5 * 2 ^ 71 + 2 ^ 39 := by
  unfold densityFx
  generalize p.toNat * mixWeight g = q
  rw [abs_le]
  omega

/-- The volume is within half a microlitre a minute of the exact one, and half more. Both
sides are in steps of `2^-40` microlitres, times 60 000. -/
theorem gasUsedFx_error (rate p : ℤ) (t : ℕ) :
    |(gasUsedFx rate p t : ℤ) * (60000 * 2 ^ 40) - (rate.toNat * p.toNat * t : ℕ)| ≤
      2 ^ 39 * (t : ℤ) + 30000 * 2 ^ 40 := by
  unfold gasUsedFx perMinuteFx
  generalize rate.toNat * p.toNat = q
  have h1 : (q + 2 ^ 39) / 2 ^ 40 * 2 ^ 40 ≤ q + 2 ^ 39 := Nat.div_mul_le_self _ _
  have h2 : q < (q + 2 ^ 39) / 2 ^ 40 * 2 ^ 40 + 2 ^ 39 := by omega
  generalize (q + 2 ^ 39) / 2 ^ 40 = m at h1 h2 ⊢
  have h3 : m * t * 2 ^ 40 ≤ q * t + 2 ^ 39 * t := by nlinarith [Nat.mul_le_mul_right t h1]
  have h4 : q * t ≤ m * t * 2 ^ 40 + 2 ^ 39 * t := by nlinarith [Nat.mul_le_mul_right t h2.le]
  generalize m * t = v at h3 h4 ⊢
  generalize q * t = w at h3 h4 ⊢
  rw [abs_le]
  omega

/-- The pressure on air is within two steps of the exact one. -/
theorem onAirFx_error (narcotic : deco_core.gas.Narcotic) (g : deco_core.gas.Gas)
    (hg : GasValid g) (p : ℤ) (h0 : 0 ≤ p) (h1 : p ≤ 2 ^ 62) :
    |(onAirFx narcotic g p : ℝ) - (match narcotic with
      | .Nitrogen => (p : ℝ) * nitrogenShare g / airNitrogen
      | .NitrogenAndOxygen => (p : ℝ) * ((2 ^ 31 - g.he.val : ℕ) : ℝ) / 2 ^ 31)| ≤ 2 := by
  unfold GasValid at hg
  cases narcotic with
  | NitrogenAndOxygen =>
    have h := DecoSpec.portionFx_error p (2 ^ 31 - g.he.val)
    simp only [onAirFx]
    rw [mul_div_assoc]
    linarith
  | Nitrogen =>
    have hs : nitrogenShare g ≤ 2 ^ 31 := by unfold nitrogenShare; omega
    have h := abs_le.mp (DecoSpec.portionFx_error p (nitrogenShare g))
    obtain ⟨r0, r1⟩ := portionFx_range p (nitrogenShare g) h0 hs
    have hair : airNitrogen = 1696512082 := by unfold airNitrogen; norm_num
    simp only [onAirFx]
    rw [hair]
    generalize DecoSpec.portionFx p (nitrogenShare g) = v at h r0 r1 ⊢
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le r0
    have hd := DecoSpec.divideByShare_error n 1696512082 (by norm_num) (by omega)
    have hfit : DecoSpec.divideByShare (n : ℤ) 1696512082 < 2 ^ 63 := by
      unfold DecoSpec.divideByShare DecoSpec.divideWide
      split_ifs <;> omega
    rw [min_eq_left (by omega)]
    push_cast at h ⊢
    generalize (DecoSpec.divideByShare (n : ℤ) 1696512082 : ℝ) = d at hd ⊢
    generalize (nitrogenShare g : ℝ) = s at h ⊢
    rw [abs_le]
    constructor <;> [skip; skip] <;> linarith [hd.1, hd.2, h.1, h.2]

/-! ### A best mix is within its limits -/

/-- The quotient behind `share_within`, less a step, is never over and under by less than two. -/
theorem shareFx_steps (part whole : ℕ) (h : part < whole) (hw : whole < 2 ^ 63) :
    (DecoSpec.shareFx part whole / 2 ^ 33 - 1) * whole ≤ part * 2 ^ 31 ∧
      part * 2 ^ 31 < (DecoSpec.shareFx part whole / 2 ^ 33 - 1 + 2) * whole ∧
      DecoSpec.shareFx part whole / 2 ^ 33 - 1 < 2 ^ 31 := by
  have hlt := DecoSpec.shareFx_lt part whole
  suffices hq : DecoSpec.shareFx part whole / 2 ^ 33 * whole < part * 2 ^ 31 + whole ∧
      part * 2 ^ 31 < (DecoSpec.shareFx part whole / 2 ^ 33 + 1) * whole by
    have hq31 : DecoSpec.shareFx part whole / 2 ^ 33 < 2 ^ 31 := by omega
    generalize DecoSpec.shareFx part whole / 2 ^ 33 = q at hq hq31 ⊢
    refine ⟨?_, hq.2.trans_le (Nat.mul_le_mul_right _ (by omega)), by omega⟩
    rw [Nat.sub_mul]; omega
  obtain ⟨-, hbig, -⟩ := DecoSpec.mixedShift_spec whole
  unfold DecoSpec.shareFx at hlt ⊢
  rw [ite_eq_right (by omega)] at hlt ⊢
  unfold DecoSpec.divideMixed DecoSpec.divideWide at hlt ⊢
  generalize DecoSpec.mixedShift whole = s at *
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  -- What is left of the two numbers after the shift.
  have hn1 : part * 2 ^ 64 / 2 ^ s * 2 ^ s ≤ part * 2 ^ 64 := Nat.div_mul_le_self _ _
  have hn2 : part * 2 ^ 64 < (part * 2 ^ 64 / 2 ^ s + 1) * 2 ^ s := 
    (Nat.lt_mul_div_succ _ hp).trans_eq (Nat.mul_comm _ _)
  have hd1 : whole / 2 ^ s * 2 ^ s ≤ whole := Nat.div_mul_le_self _ _
  have hd2 : whole < (whole / 2 ^ s + 1) * 2 ^ s := 
    (Nat.lt_mul_div_succ _ hp).trans_eq (Nat.mul_comm _ _)
  have hs : s = 0 ∨ 2 ^ 31 * 2 ^ s ≤ whole := by
    by_cases h0 : s = 0
    · exact Or.inl h0
    · exact Or.inr (hbig h0)
  have hd0 : 0 < whole / 2 ^ s := by
    rcases hs with rfl | hs
    · simpa using (by omega : 0 < whole)
    · exact Nat.div_pos (by omega) hp
  generalize part * 2 ^ 64 / 2 ^ s = n at *
  generalize whole / 2 ^ s = d at *
  -- The quotient `r` of what is left.
  have key : ∀ r : ℕ, r < 2 ^ 64 → r * d ≤ n → r / 2 ^ 33 * whole < part * 2 ^ 31 + whole := by
    intro r hr hrd
    have e1 : r * d * 2 ^ s ≤ part * 2 ^ 64 := (Nat.mul_le_mul_right _ hrd).trans hn1
    have e2 : r * whole ≤ part * 2 ^ 64 + 2 ^ 33 * whole - 1 := by
      rcases hs with rfl | hs
      · have : d = whole := by simp only [pow_zero, mul_one] at hd1 hd2; omega
        rw [this, pow_zero, mul_one] at e1
        omega
      · have e3 : r * whole ≤ r * ((d + 1) * 2 ^ s) := Nat.mul_le_mul_left _ hd2.le
        have e4 : r * 2 ^ s < 2 ^ 64 * 2 ^ s := Nat.mul_lt_mul_of_pos_right hr hp
        have e5 : r * ((d + 1) * 2 ^ s) = r * d * 2 ^ s + r * 2 ^ s := by ring
        omega
    have e6 : r / 2 ^ 33 * 2 ^ 33 * whole ≤ r * whole :=
      Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have e7 : r / 2 ^ 33 * 2 ^ 33 * whole = r / 2 ^ 33 * whole * 2 ^ 33 := by ring
    omega
  split_ifs at hlt ⊢ with h64
  · refine ⟨key _ (by omega) ?_, ?_⟩
    · have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 64)).mp h64
      have : (2 ^ 64 - 1) * d ≤ 2 ^ 64 * d := Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [show (2 ^ 64 - 1) / 2 ^ 33 + 1 = 2 ^ 31 by norm_num, mul_comm]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos 31)
  · refine ⟨key _ hlt (Nat.div_mul_le_self _ _), ?_⟩
    have e1 : n + 1 ≤ (n / d + 1) * d := 
      (Nat.lt_mul_div_succ _ hd0).trans_eq (Nat.mul_comm _ _)
    have e2 : (n + 1) * 2 ^ s ≤ (n / d + 1) * whole := by
      calc (n + 1) * 2 ^ s ≤ (n / d + 1) * d * 2 ^ s := Nat.mul_le_mul_right _ e1
        _ = (n / d + 1) * (d * 2 ^ s) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hd1
    have e3 : (n / d + 1) * whole ≤ (n / d / 2 ^ 33 + 1) * 2 ^ 33 * whole :=
      Nat.mul_le_mul_right _ (by omega)
    have e4 : (n / d / 2 ^ 33 + 1) * 2 ^ 33 * whole =
      (n / d / 2 ^ 33 + 1) * whole * 2 ^ 33 := by ring
    have e5 := (hn2.trans_le (e2.trans e3)).trans_eq e4
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ 33) (lt_of_eq_of_lt ?_ e5)
    rw [mul_assoc, ← pow_add]

/-- `share_within` is never over the limit, and two steps more always are. -/
theorem shareWithinFx_spec (limit ambient : ℤ) (h0 : 0 ≤ limit) (h1 : ambient < 2 ^ 63) :
    shareWithinFx limit ambient ≤ 2 ^ 31 ∧
      shareWithinFx limit ambient * ambient ≤ limit * 2 ^ 31 ∧
      (shareWithinFx limit ambient < 2 ^ 31 →
        limit * 2 ^ 31 < (shareWithinFx limit ambient + 2) * ambient) := by
  unfold shareWithinFx
  split_ifs with h
  · exact ⟨le_rfl, by push_cast; omega, fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ambient by omega)
    obtain ⟨a1, a2, a3⟩ := shareFx_steps p w (by omega) (by omega)
    simp only [Int.toNat_natCast]
    generalize DecoSpec.shareFx p w / 2 ^ 33 - 1 = s at a1 a2 a3 ⊢
    exact ⟨a3.le, by exact_mod_cast a1, fun _ => by exact_mod_cast a2⟩

/-- A share of at most `limit / p` gives a pressure of at most `limit`. -/
theorem portionFx_within (p limit : ℤ) (s : ℕ) (h : s * p ≤ limit * 2 ^ 31) :
    DecoSpec.portionFx p s ≤ limit := by
  have h1 := (abs_le.mp (DecoSpec.portionFx_error p s)).2
  have h2 : (p : ℝ) * (s / 2 ^ 31) ≤ limit := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : ((s * p : ℤ) : ℝ) ≤ ((limit * 2 ^ 31 : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  have h3 : (DecoSpec.portionFx p s : ℝ) < limit + 1 := by linarith
  exact Int.lt_add_one_iff.mp (by exact_mod_cast h3)

/-- What `Gas::best_mix` promises, for the pressure `p` at depth: the oxygen is within
`limit`, and the narcotic gases are within what air has of them at the pressure `air`. -/
def WithinBoth (narcotic : deco_core.gas.Narcotic) (limit air p : ℤ) (g : deco_core.gas.Gas) :
    Prop :=
  DecoSpec.portionFx p g.o2.val ≤ limit ∧
    match narcotic with
    | .Nitrogen => DecoSpec.portionFx p (nitrogenShare g) ≤ DecoSpec.portionFx air airNitrogen
    | .NitrogenAndOxygen => DecoSpec.portionFx p (2 ^ 31 - g.he.val) ≤ air

/-- Two steps more oxygen, or two steps less helium, are too much for a limit. A step
is `2^-31` of the mix. -/
def NoneBetter (narcotic : deco_core.gas.Narcotic) (limit air p : ℤ) (g : deco_core.gas.Gas) :
    Prop :=
  (g.o2.val + g.he.val < 2 ^ 31 → g.o2.val < 2 ^ 31 → limit * 2 ^ 31 < (g.o2.val + 2) * p) ∧
    (0 < g.he.val → match narcotic with
      | .Nitrogen =>
        DecoSpec.portionFx air airNitrogen * 2 ^ 31 < (nitrogenShare g + 2) * p
      | .NitrogenAndOxygen => air * 2 ^ 31 < ((2 ^ 31 - g.he.val : ℕ) + 2) * p)

theorem bestMixFx_within (narcotic : deco_core.gas.Narcotic) (limit air p : ℤ)
    (g : deco_core.gas.Gas) (hl : 0 ≤ limit) (ha : 0 ≤ air) (h0 : 0 ≤ p) (h1 : p < 2 ^ 63)
    (hg : (g.o2.val, g.he.val) = bestMixFx narcotic limit air p) :
    GasValid g ∧ WithinBoth narcotic limit air p g ∧ NoneBetter narcotic limit air p g := by
  have hair : airNitrogen ≤ 2 ^ 31 := by unfold airNitrogen; omega
  have hn := (portionFx_range air airNitrogen ha hair).1
  obtain ⟨a1, a2, a3⟩ := shareWithinFx_spec limit p hl h1
  obtain ⟨b1, b2, b3⟩ := shareWithinFx_spec (DecoSpec.portionFx air airNitrogen) p hn h1
  obtain ⟨c1, c2, c3⟩ := shareWithinFx_spec air p ha h1
  unfold bestMixFx at hg
  simp only [Prod.mk.injEq] at hg
  obtain ⟨ho, hh⟩ := hg
  unfold WithinBoth NoneBetter GasValid
  generalize shareWithinFx limit p = o at *
  have less : ∀ s t : ℕ, s ≤ t → (s : ℤ) * p ≤ t * p := fun s t h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) h0
  cases narcotic with
  | Nitrogen =>
    simp only [notHeliumFx] at ho hh
    generalize shareWithinFx (DecoSpec.portionFx air airNitrogen) p = n at *
    have hs : nitrogenShare g ≤ n := by unfold nitrogenShare; omega
    refine ⟨by omega, ⟨portionFx_within p limit _ ((less _ _ (by omega)).trans a2),
      portionFx_within p _ _ ((less _ _ hs).trans b2)⟩, fun h2 h3 => ?_, fun h2 => ?_⟩
    · have : g.o2.val = o := by omega
      rw [this]; exact a3 (by omega)
    · have : nitrogenShare g = n := by unfold nitrogenShare; omega
      simp only
      rw [this]; exact b3 (by omega)
  | NitrogenAndOxygen =>
    simp only [notHeliumFx] at ho hh
    generalize shareWithinFx air p = n at *
    have hs : 2 ^ 31 - g.he.val = n := by omega
    refine ⟨by omega, ⟨portionFx_within p limit _ ((less _ _ (by omega)).trans a2), ?_⟩,
      fun h2 h3 => ?_, fun h2 => ?_⟩
    · simp only
      rw [hs]; exact portionFx_within p _ _ c2
    · have : g.o2.val = o := by omega
      rw [this]; exact a3 (by omega)
    · simp only
      rw [hs]; exact c3 (by omega)

/-! ### The code -/

theorem flat_pressure_spec (surface w : deco_core.units.Bar) (d mpb : ℤ)
    (hs : surface.val = 2 ^ 40)
    (hw : w.val = min (DecoSpec.waterPressureFx d mpb.toNat) (2 ^ 63 - 1) ∧ 0 ≤ w.val) :
    deco_core.units.Bar.Insts.CoreOpsArithAddBarBar.add surface w ⦃ r =>
      r.val = flatPressureFx mpb.toNat d ∧ 2 ^ 40 ≤ r.val ⦄ := by
  unfold deco_core.units.Bar.Insts.CoreOpsArithAddBarBar.add flatPressureFx DecoSpec.ambientFx
  step with i64_saturating_add_top_spec surface w hw.2 as ⟨r, hr⟩
  omega

/-- `Gas::density` is `densityFx`. The pressures go to 2^17 bar. -/
theorem density_spec (g : deco_core.gas.Gas) (hg : GasValid g) (p : deco_core.units.Bar)
    (hp : p.val ≤ 2 ^ 57) :
    deco_core.gas.Gas.density g p ⦃ r => r.val = densityFx g p.val ⦄ := by
  have hg' := hg
  unfold GasValid at hg'
  have weigh : ∀ (s : deco_core.units.Fraction) (d : Std.U64), s.val ≤ 2 ^ 31 → d.val < 2 ^ 14 →
      deco_core.gas.Gas.density.closure.Insts.CoreOpsFunctionFnPairFractionU64U64.call ()
        (s, d) ⦃ r => r.val = s.val * d.val ⦄ := by
    intro s d hs hd
    have : s.val * d.val ≤ 2 ^ 31 * 2 ^ 14 := Nat.mul_le_mul hs hd.le
    unfold deco_core.gas.Gas.density.closure.Insts.CoreOpsFunctionFnPairFractionU64U64.call
      deco_core.units.Fraction.to_bits
    step*
  have w1 : deco_core.gas.OXYGEN_DENSITY.val = 14102 := by simp [deco_core.gas.OXYGEN_DENSITY]
  have w2 : deco_core.gas.NITROGEN_DENSITY.val = 12346 := by simp [deco_core.gas.NITROGEN_DENSITY]
  have w3 : deco_core.gas.HELIUM_DENSITY.val = 1764 := by simp [deco_core.gas.HELIUM_DENSITY]
  unfold deco_core.gas.Gas.density densityFx
  step with weigh g.o2 deco_core.gas.OXYGEN_DENSITY (by omega) (by omega) as ⟨o, ho⟩
  step with gas_n2_spec g hg as ⟨n2, hn2⟩
  step with weigh n2 deco_core.gas.NITROGEN_DENSITY (by omega) (by omega) as ⟨n, hn⟩
  rw [w1] at ho
  rw [w2, hn2] at hn
  step with u64_wrapping_add_spec o n (by omega) as ⟨a, ha⟩
  step with weigh g.he deco_core.gas.HELIUM_DENSITY (by omega) (by omega) as ⟨h, hh⟩
  rw [w3] at hh
  step with u64_wrapping_add_spec a h (by omega) as ⟨w, hw⟩
  have hw' : w.val = mixWeight g := by unfold mixWeight nitrogenShare; omega
  have hmax : mixWeight g ≤ 14102 * 2 ^ 31 := by unfold mixWeight nitrogenShare; omega
  step as ⟨top, htop⟩
  have htop' : top.val = 2 ^ 45 := by
    rw [htop, Nat.shiftLeft_eq, u64_size]; norm_num
  have hlt : w < top := by rw [UScalar.lt_equiv]; omega
  simp only [massert, hlt, ite_true]
  refine spec_ok_bind ?_
  step as ⟨m, hm⟩
  step as ⟨size, hsize⟩
  have hsize' : size.val = p.val.toNat := by omega
  have hprod : size.val * w.val ≤ 2 ^ 57 * (14102 * 2 ^ 31) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [show deco_core.units.BITS = 40#u32 by simp [deco_core.units.BITS]]
  step with mul_shift_forty_spec size w (by omega) as ⟨steps, hsteps⟩
  rw [← hsize', ← hw', ← hsteps]
  step as ⟨half, hhalf⟩
  have hhalf' : half.val = 5 * 2 ^ 31 := by
    rw [hhalf, Nat.shiftLeft_eq, u64_size]; norm_num
  step with u64_saturating_add_spec steps half (by omega) as ⟨sum, hsum⟩
  step as ⟨tenths, htenths⟩
  rw [Nat.shiftRight_eq_div_pow, hsum, hhalf'] at htenths
  step as ⟨q, hq⟩
  have hq' : q.val = (steps.val + 5 * 2 ^ 31) / 2 ^ 31 / 10 := by
    rw [hq, htenths]
  step with u32_try_from_u64_spec q (by omega) as ⟨v, x, hv, hx⟩
  subst hv
  simp only [core.result.Result.unwrap_or, WP.spec_ok]
  omega

/-- `Gas::equivalent_narcotic_depth` is `narcoticDepthFx`. -/
theorem equivalent_narcotic_depth_spec (g : deco_core.gas.Gas) (hg : GasValid g)
    (d : deco_core.units.Meters) (narcotic : deco_core.gas.Narcotic)
    (mpb : deco_core.units.Meters) (hd : 0 ≤ d.val) (h0 : 0 < mpb.val) (h1 : mpb.val < 2 ^ 32) :
    deco_core.gas.Gas.equivalent_narcotic_depth g d narcotic mpb ⦃ r =>
      r.val = narcoticDepthFx narcotic g mpb.val.toNat d.val ⦄ := by
  have hg' := hg
  unfold GasValid at hg'
  unfold deco_core.gas.Gas.equivalent_narcotic_depth narcoticDepthFx
  step with water_pressure_spec d mpb hd h0 h1 as ⟨w, hw, hw0⟩
  step with flat_surface_spec as ⟨surface, hs⟩
  step with flat_pressure_spec surface w d.val mpb.val hs ⟨hw, hw0⟩ as ⟨p, hp, hp0⟩
  rw [← hp]
  have hair : (match narcotic with
      | deco_core.gas.Narcotic.Nitrogen => do
        let f ← deco_core.gas.Gas.n2 g
        let i1 ← deco_core.fixed.portion p f
        let g ← deco_core.gas.Gas.AIR
        let f1 ← deco_core.gas.Gas.n2 g
        deco_core.fixed.divide_by_share i1 f1
      | deco_core.gas.Narcotic.NitrogenAndOxygen => do
        let f ← deco_core.units.Fraction.complement g.he
        deco_core.fixed.portion p f) ⦃ r => r.val = onAirFx narcotic g p.val ∧ 0 ≤ r.val ⦄ := by
    cases narcotic with
    | Nitrogen =>
      simp only [onAirFx]
      step with gas_n2_spec g hg as ⟨n2, hn2⟩
      step with portion_spec p n2 (by omega) as ⟨v, hv⟩
      step with air_spec as ⟨air, ha, ha1, ha2⟩
      step with gas_n2_spec air ha as ⟨an, han⟩
      step with divide_by_share_spec v an as ⟨r, hr⟩
      have e1 : an.val = airNitrogen := by unfold airNitrogen; omega
      have e2 : n2.val = nitrogenShare g := by unfold nitrogenShare; exact hn2
      refine ⟨by rw [hr, hv, e1, e2], ?_⟩
      rw [hr]
      omega
    | NitrogenAndOxygen =>
      simp only [onAirFx]
      step with complement_spec g.he (by omega) as ⟨f, hf⟩
      step with portion_spec p f (by omega) as ⟨v, hv⟩
      have e1 : f.val = 2 ^ 31 - g.he.val := hf
      have := portionFx_range p.val f.val (by omega) (by omega)
      exact ⟨by rw [hv, e1], by rw [hv]; exact this.1⟩
  step with hair as ⟨a, ha, ha0⟩
  have ha1 : a.val < 2 ^ 63 := by scalar_tac
  step with bar_sub_spec a surface (by omega) (by omega) as ⟨x, hx⟩
  step with water_depth_spec x mpb h0 h1 as ⟨y, hy⟩
  unfold deco_core.units.Meters.non_negative
  step as ⟨z, hz⟩
  rw [hz, hy, hx, ha, hs]

/-- `share_within` is `shareWithinFx`. -/
theorem share_within_spec (limit ambient : deco_core.units.Bar) (h : 0 ≤ ambient.val) :
    deco_core.gas.share_within limit ambient ⦃ r =>
      r.val = shareWithinFx limit.val ambient.val ∧ r.val ≤ 2 ^ 31 ⦄ := by
  unfold deco_core.gas.share_within shareWithinFx
  step with bar_ge_spec limit ambient as ⟨b, hb⟩
  by_cases hle : ambient.val ≤ limit.val
  · rw [hb]
    simp only [hle, decide_true, ite_true]
    step with fraction_one_spec as ⟨one, hone⟩
    omega
  · rw [hb]
    simp only [hle, decide_false, Bool.false_eq_true, ite_false]
    step as ⟨m1, hm1⟩
    step as ⟨p, hp⟩
    step as ⟨m2, hm2⟩
    step as ⟨w, hw⟩
    step with share_spec p w as ⟨q, hq⟩
    have hp' : p.val = limit.val.toNat := by omega
    have hw' : w.val = ambient.val.toNat := by omega
    rw [hp', hw'] at hq
    rw [← hq]
    have hq64 : q.val < 2 ^ 64 := by scalar_tac
    step as ⟨i, hi⟩
    rw [Nat.shiftRight_eq_div_pow] at hi
    have hi' : i.val = q.val / 2 ^ 33 := by rw [hi]
    step with u32_try_from_u64_spec i (by omega) as ⟨v, x, hv, hx⟩
    subst hv
    simp only [core.result.Result.unwrap_or, bind_ok]
    step with u32_saturating_sub_spec x 1#u32 as ⟨s, hs⟩
    have h1 : (1#u32 : Std.U32).val = 1 := by simp
    step with from_bits_spec s (by omega) as ⟨r, hr⟩
    omega

/-- The inputs `Gas::best_mix` has an answer for. -/
def Sensible (d : deco_core.units.Meters) (limit : deco_core.units.Bar)
    (nd mpb : deco_core.units.Meters) : Prop :=
  0 ≤ d.val ∧ 0 ≤ nd.val ∧ 0 < limit.val ∧ 0 < mpb.val

/-- `Gas::best_mix`: there is a mix exactly when the inputs make sense. It is a valid gas
within both limits, and two steps more of what a limit allows would be over it. -/
theorem best_mix_spec (d : deco_core.units.Meters) (limit : deco_core.units.Bar)
    (nd : deco_core.units.Meters) (narcotic : deco_core.gas.Narcotic)
    (mpb : deco_core.units.Meters) (h1 : mpb.val < 2 ^ 32) :
    deco_core.gas.Gas.best_mix d limit nd narcotic mpb ⦃ r => match r with
      | .None => ¬ Sensible d limit nd mpb
      | .Some g => Sensible d limit nd mpb ∧ GasValid g ∧
        (g.o2.val, g.he.val) = bestMixFx narcotic limit.val
          (flatPressureFx mpb.val.toNat nd.val) (flatPressureFx mpb.val.toNat d.val) ∧
        WithinBoth narcotic limit.val (flatPressureFx mpb.val.toNat nd.val)
          (flatPressureFx mpb.val.toNat d.val) g ∧
        NoneBetter narcotic limit.val (flatPressureFx mpb.val.toNat nd.val)
          (flatPressureFx mpb.val.toNat d.val) g ⦄ := by
  have hz : deco_core.units.Bar.ZERO.val = 0 := bar_zero
  unfold deco_core.gas.Gas.best_mix
  step with meters_min_spec d nd as ⟨least, hleast⟩
  simp only [meters_lt_eq, meters_le_eq, meters_zero, bind_ok]
  by_cases c1 : least.val < 0
  · simp only [c1, decide_true, ite_true, WP.spec_ok]
    unfold Sensible; omega
  simp only [c1, decide_false, Bool.false_eq_true, ite_false]
  step with bar_le_spec limit deco_core.units.Bar.ZERO as ⟨b, hb⟩
  rw [hz] at hb
  by_cases c2 : limit.val ≤ 0
  · simp only [hb, c2, decide_true, ite_true, WP.spec_ok]
    unfold Sensible; omega
  simp only [hb, c2, decide_false, Bool.false_eq_true, ite_false]
  by_cases c3 : mpb.val ≤ 0
  · simp only [c3, decide_true, ite_true, WP.spec_ok]
    unfold Sensible; omega
  simp only [c3, decide_false, Bool.false_eq_true, ite_false]
  step with water_pressure_spec d mpb (by omega) (by omega) h1 as ⟨w, hw, hw0⟩
  step with flat_surface_spec as ⟨surface, hs⟩
  step with flat_pressure_spec surface w d.val mpb.val hs ⟨hw, hw0⟩ as ⟨p, hp, hp0⟩
  step with water_pressure_spec nd mpb (by omega) (by omega) h1 as ⟨w', hw', hw0'⟩
  step with flat_pressure_spec surface w' nd.val mpb.val hs ⟨hw', hw0'⟩ as ⟨a, ha, ha0⟩
  rw [← hp, ← ha]
  step with share_within_spec limit p (by omega) as ⟨o2, ho, ho1⟩
  have hrest : (match narcotic with
      | deco_core.gas.Narcotic.Nitrogen => do
        let g ← deco_core.gas.Gas.AIR
        let f ← deco_core.gas.Gas.n2 g
        let i ← deco_core.fixed.portion a f
        let n2 ← deco_core.gas.share_within i p
        let i1 ← deco_core.units.Fraction.to_bits o2
        let i2 ← deco_core.units.Fraction.to_bits n2
        let i3 ← core.num.U32.saturating_add i1 i2
        deco_core.units.Fraction.from_bits i3
      | deco_core.gas.Narcotic.NitrogenAndOxygen => deco_core.gas.share_within a p) ⦃ r =>
        r.val = notHeliumFx narcotic a.val p.val o2.val ∧ r.val ≤ 2 ^ 31 ⦄ := by
    cases narcotic with
    | Nitrogen =>
      simp only [notHeliumFx, deco_core.units.Fraction.to_bits, bind_ok]
      step with air_spec as ⟨air, hair, ha1, ha2⟩
      step with gas_n2_spec air hair as ⟨an, han⟩
      have e1 : an.val = airNitrogen := by unfold airNitrogen; omega
      step with portion_spec a an (by omega) as ⟨v, hv⟩
      step with share_within_spec v p (by omega) as ⟨n2, hn, hn1⟩
      step with u32_saturating_add_spec o2 n2 as ⟨sum, hsum⟩
      step with from_bits_valid sum as ⟨r, hr, hr1⟩
      rw [← e1, ← hv, ← hn]
      omega
    | NitrogenAndOxygen =>
      simp only [notHeliumFx]
      exact share_within_spec a p (by omega)
  step with hrest as ⟨rest, hr, hr1⟩
  step with fraction_one_spec as ⟨one, hone⟩
  have hle : rest.val ≤ one.val := by omega
  simp only [fraction_le_eq, bind_ok, hle, decide_true, massert, ite_true]
  step with fraction_min_spec o2 rest as ⟨f1, hf1⟩
  step with complement_spec rest hr1 as ⟨f2, hf2⟩
  simp only [deco_core.gas.Gas.new_unchecked, bind_ok, WP.spec_ok]
  have hp1 : p.val < 2 ^ 63 := by scalar_tac
  have hmix : (f1.val, f2.val) = bestMixFx narcotic limit.val a.val p.val := by
    unfold bestMixFx
    simp only
    rw [← ho, ← hr, hf1, hf2]
  obtain ⟨g1, g2, g3⟩ := bestMixFx_within narcotic limit.val a.val p.val ⟨f1, f2⟩ (by omega)
    (by omega) (by omega) hp1 hmix
  exact ⟨by unfold Sensible; omega, g1, hmix, g2, g3⟩

/-- `gas_used` is `gasUsedFx`, up to 3·10^8 litres. -/
theorem gas_used_spec (rate : deco_core.units.Liters) (p : deco_core.units.Bar)
    (t : deco_core.units.Minutes) (h1 : rate.val.toNat * p.val.toNat < 2 ^ 103)
    (h2 : perMinuteFx rate.val p.val * t.val.toNat + 30000 < 2 ^ 64) :
    deco_core.gas.gas_used rate p t ⦃ r => r.val = gasUsedFx rate.val p.val t.val.toNat ⦄ := by
  have size : ∀ x : Std.I64,
      deco_core.gas.gas_used.closure.Insts.CoreOpsFunctionFnTupleI64U64.call () x ⦃ r =>
        r.val = x.val.toNat ⦄ := by
    intro x
    unfold deco_core.gas.gas_used.closure.Insts.CoreOpsFunctionFnTupleI64U64.call
    step as ⟨m, hm⟩
    step as ⟨r, hr⟩
    omega
  unfold deco_core.gas.gas_used gasUsedFx
  step with size rate as ⟨v, hv⟩
  step with size p as ⟨a, ha⟩
  rw [show deco_core.units.BITS = 40#u32 by simp [deco_core.units.BITS]]
  step with mul_shift_forty_spec v a (by rw [hv, ha]; exact h1) as ⟨m, hm⟩
  have hm' : m.val = perMinuteFx rate.val p.val := by rw [hm, hv, ha]; rfl
  step with elapsed_spec t as ⟨e, he⟩
  rw [← hm', ← he] at h2 ⊢
  have hmul : core.num.U64.checked_mul m e ⦃ r => ∃ x, r = .Some x ∧ x.val = m.val * e.val ⦄ := by
    have hx : (Std.UScalar.mk (BitVec.ofNat 64 (m.val * e.val)) : Std.U64).val = m.val * e.val := by
      change (BitVec.ofNat 64 (m.val * e.val)).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hno : ¬ 2 ^ UScalarTy.U64.numBits ≤ m.val * e.val := by
      rw [UScalarTy.U64_numBits_eq]; omega
    have heq : core.num.U64.checked_mul m e =
        ok (.Some (Std.UScalar.mk (BitVec.ofNat 64 (m.val * e.val)))) := by
      unfold core.num.U64.checked_mul core.num.U64.overflowing_mul
        rust_primitives.arithmetic.overflowing_mul_u64 uoverflowing_mul
      rw [decide_eq_false hno]
      simp only [bind_ok]
      rfl
    rw [heq]
    exact (WP.spec_ok _).mpr ⟨_, rfl, hx⟩
  step with hmul as ⟨o, x, ho, hx⟩
  subst ho
  simp only [core.option.Option.map_or,
    deco_core.gas.gas_used.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once]
  have h30 : (30000#u64 : Std.U64).val = 30000 := by simp
  step with u64_saturating_add_spec x 30000#u64 (by omega) as ⟨y, hy⟩
  step as ⟨u, hu⟩
  have hu' : u.val = (m.val * e.val + 30000) / 60000 := by rw [hu, hy, hx]
  step as ⟨r, hr⟩
  rcases hr with ⟨-, z, hz, hz'⟩ | ⟨hbad, -⟩
  · subst hz; simp only [core.result.Result.unwrap_or, bind_ok, WP.spec_ok]; omega
  · omega

end DecoLink
