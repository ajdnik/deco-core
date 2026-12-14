import DecoSpec.EndToEnd

/-! The gradient-factor reference refresh under binary64 rounding.

`refresh_gradient_reference` computes each compartment's GF Low ceiling in
closed form, `(T - low·a) / (1 - low + low/b)`, in f64, takes the deepest, and
deepens or clears the reference as `Reference.lean` models over the reals. The
comparisons it makes are exact; only the closed form rounds.

The rounded ceiling is within `2^-39` bar of the real one, and the allowance
at GF Low rises with pressure at a slope of at most 3.5, so the refreshed
reference covers every compartment up to `2^-37` bar. That is inside the
`2^-31` slack the rounded ceiling search tolerates
(`fpCompartmentCeiling_spec`), so the guarantees hold for the reference the
model actually computes. -/
namespace DecoSpec

/-- One compartment's GF Low ceiling as `refresh_gradient_reference` computes it. -/
noncomputable def fpGfLowCeiling (rnd : ℝ → ℝ) (low tension a b : ℝ) : ℝ :=
  rnd (rnd (tension - rnd (low * a)) / rnd (rnd (1 - low) + rnd (low / b)))

/-- The deepest rounded GF Low ceiling, never shallower than the surface. -/
noncomputable def fpDeepestGfLowCeiling {m : ℕ} (rnd : ℝ → ℝ) (low surface : ℝ)
    (tension a b : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).fold max surface fun i =>
    fpGfLowCeiling rnd low (tension i) (a i) (b i)

/-- `refresh_gradient_reference` in binary64: as `refreshReference`, from the
rounded ceilings. -/
noncomputable def fpRefreshReference {m : ℕ} (rnd : ℝ → ℝ) (low surface : ℝ)
    (tension a b : Fin m → ℝ) (owes : Bool) (previous : Option ℝ) : Option ℝ :=
  let deepest := fpDeepestGfLowCeiling rnd low surface tension a b
  let deepened :=
    if surface < deepest then
      match previous with
      | some existing => if existing < deepest then some deepest else some existing
      | none => some deepest
    else previous
  if owes then deepened else none

/-- At GF Low the allowance is affine in pressure, with the ceiling slope. -/
theorem allowedTension_affine (a b gf p : ℝ) :
    allowedTension a b gf p = p * ceilingSlope b gf + gf * a := by
  unfold allowedTension ceilingSlope; ring

/-- The rounded GF Low ceiling is within `2^-39` bar of the real one. -/
theorem fpGfLowCeiling_error (rnd : ℝ → ℝ) (low tension a b : ℝ)
    (hr : RoundsNearestOn rnd (2 ^ 60)) (hl0 : 0 ≤ low) (hl1 : low ≤ 1)
    (ht0 : 0 ≤ tension) (ht1 : tension ≤ 16) (ha0 : 0 ≤ a) (ha1 : a ≤ 2)
    (hb0 : 2 / 5 ≤ b) (hb1 : b ≤ 1) :
    |fpGfLowCeiling rnd low tension a b - constantGfCeiling tension a b low| ≤ 1 / 2 ^ 39 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hbp : 0 < b := by linarith
  have hlb0 : 0 ≤ low / b := div_nonneg hl0 hbp.le
  have hlb1 : low / b ≤ 5 / 2 := by rw [div_le_iff₀ hbp]; nlinarith
  -- The denominator: real in `[1, 7/2]`, rounded within `3·2^-47`.
  have r1 := e (1 - low) (by rw [abs_le]; constructor <;> linarith)
  have r2 := e (low / b) (by rw [abs_le]; constructor <;> linarith)
  have r3 := e (rnd (1 - low) + rnd (low / b)) (by
    have := abs_le.mp r1; have := abs_le.mp r2; rw [abs_le]; constructor <;> linarith)
  set Dc := rnd (rnd (1 - low) + rnd (low / b))
  set D := ceilingSlope b low
  have hD : D = 1 - low + low / b := rfl
  have hD1 : 1 ≤ D := ceilingSlope_ge_one b low hbp hb1 hl0
  have hD2 : D ≤ 7 / 2 := by rw [hD]; linarith
  have hDc : |Dc - D| ≤ 3 / 2 ^ 47 := by
    have hid : Dc - D = (Dc - (rnd (1 - low) + rnd (low / b))) + (rnd (1 - low) - (1 - low)) +
        (rnd (low / b) - low / b) := by rw [hD]; ring
    rw [hid]
    have := abs_add_le ((Dc - (rnd (1 - low) + rnd (low / b))) + (rnd (1 - low) - (1 - low)))
      (rnd (low / b) - low / b)
    have := abs_add_le (Dc - (rnd (1 - low) + rnd (low / b))) (rnd (1 - low) - (1 - low))
    linarith
  have hDc1 : 1 / 2 ≤ Dc := by
    have := (abs_le.mp hDc).1; have : (3 : ℝ) / 2 ^ 47 ≤ 1 / 2 := by norm_num
    linarith
  -- The numerator: real in `[-2, 16]`, rounded within `2·2^-47`.
  have r4 := e (low * a) (by rw [abs_le]; constructor <;> nlinarith)
  have r5 := e (tension - rnd (low * a)) (by
    have := abs_le.mp r4; rw [abs_le]; constructor <;> nlinarith)
  set Nc := rnd (tension - rnd (low * a))
  set N := tension - low * a
  have hN : |N| ≤ 16 := by rw [abs_le]; constructor <;> nlinarith
  have hNc : |Nc - N| ≤ 2 / 2 ^ 47 := by
    have hid : Nc - N = (Nc - (tension - rnd (low * a))) - (rnd (low * a) - low * a) := by ring
    rw [hid]
    have := abs_sub (Nc - (tension - rnd (low * a))) (rnd (low * a) - low * a)
    linarith
  have hDpos : 0 < D := by linarith
  have hDcpos : 0 < Dc := by linarith
  -- The quotient before its own rounding.
  have hq : |Nc / Dc - N / D| ≤ 1 / 2 ^ 40 := by
    rw [div_sub_div _ _ (ne_of_gt hDcpos) (ne_of_gt hDpos), abs_div,
      abs_of_pos (mul_pos hDcpos hDpos), div_le_iff₀ (mul_pos hDcpos hDpos)]
    rw [show Nc * D - Dc * N = (Nc - N) * D - (Dc - D) * N by ring]
    have h1 : |(Nc - N) * D| ≤ 2 / 2 ^ 47 * (7 / 2) := by
      rw [abs_mul, abs_of_pos hDpos]; exact mul_le_mul hNc hD2 hDpos.le (by positivity)
    have h2 : |(Dc - D) * N| ≤ 3 / 2 ^ 47 * 16 := by
      rw [abs_mul]; exact mul_le_mul hDc hN (abs_nonneg _) (by positivity)
    have h3 := (abs_sub _ _).trans (add_le_add h1 h2)
    have hprod : 1 / 2 ≤ Dc * D := by nlinarith
    have : (2 : ℝ) / 2 ^ 47 * (7 / 2) + 3 / 2 ^ 47 * 16 ≤ 1 / 2 ^ 40 * (1 / 2) := by norm_num
    nlinarith
  have hqb : |Nc / Dc| ≤ 64 := by
    have : |N / D| ≤ 16 := by
      rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]; nlinarith [abs_nonneg N]
    have := abs_sub_abs_le_abs_sub (Nc / Dc) (N / D)
    have : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
    linarith
  have r6 := e (Nc / Dc) hqb
  have hreal : constantGfCeiling tension a b low = N / D := rfl
  unfold fpGfLowCeiling
  rw [hreal]
  have := abs_sub_le (rnd (Nc / Dc)) (Nc / Dc) (N / D)
  have : (1 : ℝ) / 2 ^ 47 + 1 / 2 ^ 40 ≤ 1 / 2 ^ 39 := by norm_num
  linarith

/-- After a rounded refresh, a reference deeper than the surface covers every
compartment up to `2^-37` bar, which is inside the slack the rounded ceiling
search tolerates. -/
theorem fpRefreshReference_covers {m : ℕ} (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (low surface : ℝ) (tension a b : Fin m → ℝ) (owes : Bool) (previous : Option ℝ)
    (hl0 : 0 ≤ low) (hl1 : low ≤ 1)
    (ht : ∀ i, 0 ≤ tension i ∧ tension i ≤ 16) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2)
    (hb : ∀ i, 2 / 5 ≤ b i ∧ b i ≤ 1)
    (r : ℝ) (hr' : fpRefreshReference rnd low surface tension a b owes previous = some r)
    (hs : surface < r) (i : Fin m) :
    tension i - 1 / 2 ^ 31 ≤ allowedTension (a i) (b i) low r := by
  set d := fpDeepestGfLowCeiling rnd low surface tension a b
  have hi : fpGfLowCeiling rnd low (tension i) (a i) (b i) ≤ d :=
    (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  have hsd : surface ≤ d := (Finset.le_fold_max _).mpr (Or.inl le_rfl)
  -- The reference is at least the deepest rounded ceiling.
  have hdr : d ≤ r := by
    unfold fpRefreshReference at hr'
    cases owes with
    | false => simp at hr'
    | true =>
      simp only [ite_true] at hr'
      split_ifs at hr' with h1
      · cases previous with
        | none => simp only [Option.some.injEq] at hr'; linarith
        | some e =>
          simp only at hr'
          split_ifs at hr' with h2
          · simp only [Option.some.injEq] at hr'; linarith
          · simp only [Option.some.injEq] at hr'; linarith
      · linarith [not_lt.mp h1]
  have hbp : 0 < b i := by linarith [(hb i).1]
  have herr := fpGfLowCeiling_error rnd low (tension i) (a i) (b i) hr hl0 hl1 (ht i).1 (ht i).2
    (ha i).1 (ha i).2 (hb i).1 (hb i).2
  set pc := fpGfLowCeiling rnd low (tension i) (a i) (b i)
  set pr := constantGfCeiling (tension i) (a i) (b i) low
  -- At the real ceiling the allowance is exactly the tension.
  have hD1 : 1 ≤ ceilingSlope (b i) low := ceilingSlope_ge_one (b i) low hbp (hb i).2 hl0
  have hD2 : ceilingSlope (b i) low ≤ 7 / 2 := by
    unfold ceilingSlope
    have : low / b i ≤ 5 / 2 := by rw [div_le_iff₀ hbp]; nlinarith [(hb i).1]
    linarith
  have hexact : allowedTension (a i) (b i) low pr = tension i := by
    rw [allowedTension_affine]
    unfold pr constantGfCeiling
    field_simp
    ring
  -- Moving from the real ceiling to `r ≥ pc ≥ pr - 2^-39` loses at most 3.5·2^-39.
  have hmono := allowedTension_pressure_monotone (a i) (b i) low pc r hbp hl0 hl1 (hi.trans hdr)
  have hslope : allowedTension (a i) (b i) low pr - allowedTension (a i) (b i) low pc =
      (pr - pc) * ceilingSlope (b i) low := by
    rw [allowedTension_affine, allowedTension_affine]; ring
  have hgap : (pr - pc) * ceilingSlope (b i) low ≤ 1 / 2 ^ 39 * (7 / 2) := by
    have := (abs_le.mp herr).1
    exact mul_le_mul (by linarith) hD2 (by linarith) (by positivity)
  have : (1 : ℝ) / 2 ^ 39 * (7 / 2) ≤ 1 / 2 ^ 31 := by norm_num
  linarith

end DecoSpec
