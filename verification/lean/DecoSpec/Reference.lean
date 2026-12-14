import DecoSpec.StopCeiling

/-! The gradient-factor reference, as `refresh_gradient_reference` in
`src/model.rs` maintains it.

GF Low is pinned to a reference pressure: the deepest GF Low ceiling any
compartment has demanded while the diver owes decompression. After every
update the model computes each compartment's GF Low ceiling in closed form,
deepens the reference to the deepest of them if that is past both the surface
and the current reference, and clears it once the diver could surface.

The ceiling-search theorems need the reference to sit at or below every
compartment's GF Low ceiling (`slidingAllowed_upward_closed`). This file proves
every refresh leaves it there, whatever it was before, so the guarantees of
`compartmentCeiling_spec` hold for the ceiling the model computes after any
update. A reference restored from a snapshot is taken as given until the next
update refreshes it. -/
namespace DecoSpec

/-- The deepest GF Low ceiling over the compartments, and never shallower than
the surface: `deepest` in `refresh_gradient_reference`. -/
noncomputable def deepestGfLowCeiling {m : ℕ} (low surface : ℝ) (tension a b : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).fold max surface fun i =>
    constantGfCeiling (tension i) (a i) (b i) low

/-- One refresh. `owes` is whether some compartment exceeds GF High at the
surface (`owes_at_surface`); `none` is no reference. -/
noncomputable def refreshReference {m : ℕ} (low surface : ℝ) (tension a b : Fin m → ℝ)
    (owes : Bool) (previous : Option ℝ) : Option ℝ :=
  let deepest := deepestGfLowCeiling low surface tension a b
  let deepened :=
    if surface < deepest then
      match previous with
      | some existing => if existing < deepest then some deepest else some existing
      | none => some deepest
    else previous
  if owes then deepened else none

/-- The pressure GF Low is pinned to: the reference, or the surface without one
(`effective_reference`). -/
def effectiveReference (surface : ℝ) (reference : Option ℝ) : ℝ := reference.getD surface

theorem deepestGfLowCeiling_ge {m : ℕ} (low surface : ℝ) (tension a b : Fin m → ℝ) (i : Fin m) :
    constantGfCeiling (tension i) (a i) (b i) low ≤ deepestGfLowCeiling low surface tension a b :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

theorem surface_le_deepestGfLowCeiling {m : ℕ} (low surface : ℝ) (tension a b : Fin m → ℝ) :
    surface ≤ deepestGfLowCeiling low surface tension a b :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

/-- A refresh only deepens the reference or clears it. -/
theorem refreshReference_deepens {m : ℕ} (low surface : ℝ) (tension a b : Fin m → ℝ)
    (owes : Bool) (existing : ℝ) :
    refreshReference low surface tension a b owes (some existing) = none ∨
      ∃ r, refreshReference low surface tension a b owes (some existing) = some r ∧
        existing ≤ r := by
  unfold refreshReference
  cases owes with
  | false => exact Or.inl rfl
  | true =>
    right
    simp only [ite_true]
    split_ifs with h1 h2
    · exact ⟨_, rfl, h2.le⟩
    · exact ⟨_, rfl, le_rfl⟩
    · exact ⟨_, rfl, le_rfl⟩

/-- After any refresh, a reference deeper than the surface is at or below every
compartment's GF Low ceiling, so every compartment is within its GF Low
allowance there. This holds whatever the reference was before. -/
theorem refreshReference_covers {m : ℕ} (low surface : ℝ) (tension a b : Fin m → ℝ)
    (owes : Bool) (previous : Option ℝ) (hb : ∀ i, 0 < b i) (hlow0 : 0 ≤ low) (hlow1 : low ≤ 1)
    (r : ℝ) (hr : refreshReference low surface tension a b owes previous = some r)
    (hs : surface < r) (i : Fin m) :
    tension i ≤ allowedTension (a i) (b i) low r := by
  apply reference_covers _ _ _ _ _ (hb i) hlow0 hlow1
  have hi := deepestGfLowCeiling_ge low surface tension a b i
  have hsd := surface_le_deepestGfLowCeiling low surface tension a b
  set d := deepestGfLowCeiling low surface tension a b
  -- The reference is at least the deepest ceiling, or the deepest ceiling is
  -- at the surface and the reference is deeper still.
  suffices d ≤ r by linarith
  unfold refreshReference at hr
  cases owes with
  | false => simp at hr
  | true =>
    simp only [ite_true] at hr
    split_ifs at hr with h1
    · cases previous with
      | none => simp only [Option.some.injEq] at hr; linarith
      | some e =>
        simp only at hr
        split_ifs at hr with h2
        · simp only [Option.some.injEq] at hr; linarith
        · simp only [Option.some.injEq] at hr; linarith
    · linarith [not_lt.mp h1]

/-- The guarantees of `compartmentCeiling_spec` hold for every compartment's
ceiling the model computes after a refresh: it is safe, everything deeper is
safe, and it is within `tension / 2^30` of the true ceiling. -/
theorem refreshed_compartmentCeiling_spec {m : ℕ} (low high surface : ℝ)
    (tension a b : Fin m → ℝ) (owes : Bool) (previous : Option ℝ) (i : Fin m)
    (hlow : 0 ≤ low) (hlh : low ≤ high) (hhigh : high ≤ 1) (ha : 0 ≤ a i)
    (hb0 : ∀ j, 0 < b j) (hb1 : b i ≤ 1) (ht : 0 ≤ tension i) :
    let first := effectiveReference surface (refreshReference low surface tension a b owes previous)
    let c := compartmentCeiling low high first surface (a i) (b i) (tension i)
    tension i ≤ slidingAllowed low high first surface (a i) (b i) c ∧
      (∀ p, c ≤ p → tension i ≤ slidingAllowed low high first surface (a i) (b i) p) ∧
      (∀ p, 0 ≤ p → tension i ≤ slidingAllowed low high first surface (a i) (b i) p →
        c - tension i / 2 ^ 30 ≤ p) := by
  intro first c
  apply compartmentCeiling_spec low high first surface (a i) (b i) (tension i) hlow hlh hhigh
    ha (hb0 i) hb1 ht
  intro hs
  cases hr : refreshReference low surface tension a b owes previous with
  | none =>
    simp only [first, effectiveReference, hr, Option.getD_none] at hs
    exact absurd hs (lt_irrefl _)
  | some r =>
    simp only [first, effectiveReference, hr, Option.getD_some] at hs ⊢
    exact refreshReference_covers low surface tension a b owes previous hb0 hlow
      (hlh.trans hhigh) r hr hs i

end DecoSpec
