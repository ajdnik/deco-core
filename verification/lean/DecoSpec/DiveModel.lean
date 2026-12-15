import DecoSpec.LoopRamp

/-! A dive as a list of segments, run under binary64 rounding.

`fpDive_ceiling_steps` bounds the reported ceiling for any dive whose steps
satisfy a per-step inequality. This file states the dive the way the library's
API takes it: a list of segments, each a stay at a depth or a move between two
depths, on a gas, for a duration. Both the real model and the model as Rust
computes it are folds over that list, path for path:

* a stay runs the Haldane kernel at the ambient pressure of its depth;
* a move runs the Schreiner kernel from its start to its end pressure, and
  falls back to the stay path when the two computed ambient pressures are
  equal, as `transit_unchecked` does;
* a segment of no duration changes nothing;
* a hold on a rebreather loop runs the Haldane kernel on the loop's
  equivalent gas: oxygen, the plain diluent, or the diluent's inert gas at the
  ambient pressure less the setpoint (`hold_loop_unchecked`), within `2^-37`
  bar of the real inspired pressure (`loop_inspired_close`) at any depth: next
  to a boundary where the loop changes character rounding can pick the other
  side, but the regimes meet continuously there (`loop_regime_gap`);
* a depth change on the loop runs as `ramp_loop_unchecked` does: cut at each
  computed boundary strictly inside the leg, each piece a transit on the
  equivalent gas at its rounded midpoint, for a duration rounded through the
  leg's pace. A leg that stays in one regime, `2^-30` bar clear of both
  boundaries, is a single piece within its budget of the real Schreiner update
  (`loopRamp_close`). A leg across a boundary is outside the domain.

libm's exp2 is a function `exp2c` that satisfies the certificate
(`Exp2Output`) and Kani's upper bound of one at every finite, nonpositive
binary64 argument.

The theorems derive, rather than assume, that every computed tension is a
binary64 value, that the real tensions stay in range, and that the computed
ones stay within range above. What remains assumed about the computed run is
that every update was accepted: the model's validation rejects any update that
would leave a negative tension, so a run the model completed has none. -/
namespace DecoSpec

/-- One segment of a dive: a stay at a depth, or a move between two depths, on
a gas with the given oxygen and helium fractions, for a duration in minutes. -/
inductive Segment
  | stay (depth o2 he t : ℝ)
  | move (depth₁ depth₂ o2 he t : ℝ)
  /-- A hold on a rebreather loop at setpoint `sp`, diluent `o2`/`he`. -/
  | loopStay (depth sp o2 he t : ℝ)
  /-- A depth change on a rebreather loop. -/
  | loopMove (depth₁ depth₂ sp o2 he t : ℝ)

/-- One inert gas's fraction of a mix, `helium` selecting which. -/
noncomputable def realFraction (helium : Bool) (o2 he : ℝ) : ℝ :=
  if helium then he else 1 - o2 - he

/-- The same fraction as Rust computes it: `Gas::he` is stored, `Gas::n2` is
`1 - (o2 + he)`. -/
noncomputable def fpFraction (rnd : ℝ → ℝ) (helium : Bool) (o2 he : ℝ) : ℝ :=
  if helium then he else fpNitrogenFraction rnd o2 he

noncomputable def realAmbient (surface mpb depth : ℝ) : ℝ := surface + depth / mpb

noncomputable def realInspired (surface mpb : ℝ) (helium : Bool) (o2 he depth : ℝ) : ℝ :=
  realFraction helium o2 he * (realAmbient surface mpb depth - 627 / 10000)

/-- The inert pressure of one gas a rebreather loop delivers at a depth, with
setpoint `sp` and a diluent of oxygen fraction `o2` and helium fraction `he`:
none below `sp + 0.0627`, the plain diluent at or above `sp/o2 + 0.0627`, and
in between the diluent's inert gas in its own proportions, breathed at the
ambient pressure less the setpoint (`loopInert`). -/
noncomputable def realLoopInspired (surface mpb sp : ℝ) (helium : Bool) (o2 he depth : ℝ) : ℝ :=
  if realAmbient surface mpb depth ≤ sp + 627 / 10000 then 0
  else if 0 < o2 ∧ sp / o2 + 627 / 10000 ≤ realAmbient surface mpb depth then
    realInspired surface mpb helium o2 he depth
  else (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) *
    (realAmbient surface mpb depth - sp - 627 / 10000)

/-- One segment of the real model, for one inert gas in a compartment of
half-time `h`. -/
noncomputable def realStep (surface mpb h : ℝ) (helium : Bool) : Segment → ℝ → ℝ
  | .stay d o2 he t, T => haldane T (realInspired surface mpb helium o2 he d) (decayRate h) t
  | .move d₁ d₂ o2 he t, T =>
    schreiner T (realInspired surface mpb helium o2 he d₁)
      (realFraction helium o2 he * (realAmbient surface mpb d₂ - realAmbient surface mpb d₁) / t)
      (decayRate h) t
  | .loopStay d sp o2 he t, T => haldane T (realLoopInspired surface mpb sp helium o2 he d) (decayRate h) t
  | .loopMove d₁ d₂ sp o2 he t, T =>
    schreiner T (realLoopInspired surface mpb sp helium o2 he d₁)
      ((realLoopInspired surface mpb sp helium o2 he d₂ -
        realLoopInspired surface mpb sp helium o2 he d₁) / t) (decayRate h) t

/-- `constant_depth_unchecked` for one gas, at a computed ambient pressure. -/
noncomputable def fpStay (rnd exp2c : ℝ → ℝ) (vapour h : ℝ) (helium : Bool) (o2 he a t T : ℝ) :
    ℝ :=
  if 0 < t then
    binary64Interpolation rnd T (fpInspired rnd vapour (fpFraction rnd helium o2 he) a)
      (exp2c (rnd (-t / h)))
  else T

/-- `transit_unchecked` for one gas, from computed ambient pressures `a₁` to
`a₂` over a duration `t`: the stay path when the two are equal, else the
Schreiner kernel. -/
noncomputable def fpTransitAt (rnd exp2c : ℝ → ℝ) (vapour h : ℝ) (helium : Bool)
    (o2 he a₁ a₂ t T : ℝ) : ℝ :=
  if 0 < t then
    if a₁ = a₂ then fpStay rnd exp2c vapour h helium o2 he a₁ t T
    else
      fpSchreiner rnd exp2P1 T (fpInspired rnd vapour (fpFraction rnd helium o2 he) a₁)
        (rnd (rnd (fpFraction rnd helium o2 he * rnd (rnd (a₂ - vapour) - rnd (a₁ - vapour))) / t))
        t h (exp2c (rnd (-t / h)))
  else T

/-- `Rebreather::drive_at` at a computed ambient pressure `x`: the pressure to
take off and the gas to breathe at what is left, as `(shift, o2, he)`. -/
noncomputable def fpLoopDrive (rnd : ℝ → ℝ) (vapour sp o2 he x : ℝ) : ℝ × ℝ × ℝ :=
  if rnd (fpNitrogenFraction rnd o2 he + he) ≤ 0 ∨ x ≤ rnd (sp + vapour) then (0, 1, 0)
  else if 0 < o2 ∧ rnd (rnd (sp / o2) + vapour) ≤ x then (0, o2, he)
  else (sp, 0, rnd (he / rnd (fpNitrogenFraction rnd o2 he + he)))

/-- The real inspired pressure of one gas on the loop at ambient pressure `X`. -/
noncomputable def realLoopAt (sp o2 he : ℝ) (helium : Bool) (X : ℝ) : ℝ :=
  if X ≤ sp + 627 / 10000 then 0
  else if 0 < o2 ∧ sp / o2 + 627 / 10000 ≤ X then realFraction helium o2 he * (X - 627 / 10000)
  else (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) * (X - sp - 627 / 10000)

theorem realLoopInspired_eq (surface mpb sp : ℝ) (helium : Bool) (o2 he d : ℝ) :
    realLoopInspired surface mpb sp helium o2 he d =
      realLoopAt sp o2 he helium (realAmbient surface mpb d) := by
  simp only [realLoopInspired, realLoopAt, realInspired]

/-- A hold on the loop as Rust computes it (`hold_loop_unchecked` and
`Rebreather::drive_at`), at a computed ambient pressure `a`: oxygen, the plain
diluent, or an equivalent gas of no oxygen and the diluent's helium share,
breathed at the ambient pressure less the setpoint. -/
noncomputable def fpLoopHoldAt (rnd exp2c : ℝ → ℝ) (vapour h : ℝ) (helium : Bool)
    (sp o2 he a t T : ℝ) : ℝ :=
  if rnd (fpNitrogenFraction rnd o2 he + he) ≤ 0 ∨ a ≤ rnd (sp + vapour)
  then fpStay rnd exp2c vapour h helium 1 0 a t T
  else if 0 < o2 ∧ rnd (rnd (sp / o2) + vapour) ≤ a then
    fpStay rnd exp2c vapour h helium o2 he a t T
  else fpStay rnd exp2c vapour h helium 0 (rnd (he / rnd (fpNitrogenFraction rnd o2 he + he)))
    (rnd (a - sp)) t T

/-- A hold on the loop at a depth. -/
noncomputable def fpLoopStay (rnd exp2c : ℝ → ℝ) (vapour surface mpb h : ℝ) (helium : Bool)
    (sp o2 he d t T : ℝ) : ℝ :=
  fpLoopHoldAt rnd exp2c vapour h helium sp o2 he (fpAmbient rnd surface d mpb) t T

/-- One piece of a loop depth change (`loop_piece_unchecked`), from computed
ambient pressure `p₁` to `p₂` at `pace` minutes per bar: the regime is taken at
the rounded midpoint, and the piece runs as a transit on the equivalent gas at
ambient pressures shifted by it. -/
noncomputable def fpLoopPiece (rnd exp2c : ℝ → ℝ) (vapour h : ℝ) (helium : Bool)
    (sp o2 he pace p₁ p₂ T : ℝ) : ℝ :=
  let g := fpLoopDrive rnd vapour sp o2 he (rnd (rnd (p₁ / 2) + rnd (p₂ / 2)))
  fpTransitAt rnd exp2c vapour h helium g.2.1 g.2.2 (rnd (p₁ - g.1)) (rnd (p₂ - g.1))
    (rnd (|rnd (p₂ - p₁)| * pace)) T

/-- Whether a boundary `cut` lies strictly between `p` and `a₂`. -/
abbrev CutAhead (cut p a₂ : ℝ) : Prop := (p < cut ∧ cut < a₂) ∨ (cut < p ∧ a₂ < cut)

/-- The boundaries a loop leg meets, in the order the diver meets them: where the
loop becomes pure oxygen, and (for a diluent with oxygen) where it becomes plain
diluent. Rust's infinite boundary for an oxygen-free diluent is never ahead, so
it is left out. -/
noncomputable def fpLoopCuts (rnd : ℝ → ℝ) (vapour sp o2 a₁ a₂ : ℝ) : List ℝ :=
  let deep : List ℝ := if 0 < o2 then [rnd (rnd (sp / o2) + vapour)] else []
  if a₁ < a₂ then rnd (sp + vapour) :: deep else deep ++ [rnd (sp + vapour)]

/-- A depth change on the loop as Rust computes it (`ramp_loop_unchecked`), from
computed ambient pressure `a₁` to `a₂` over `dur` minutes: a hold when the
computed span is zero; otherwise the leg is cut at each boundary strictly ahead
and each piece runs at the leg's pace. -/
noncomputable def fpLoopRamp (rnd exp2c : ℝ → ℝ) (vapour h : ℝ) (helium : Bool)
    (sp o2 he a₁ a₂ dur T : ℝ) : ℝ :=
  if 0 < |rnd (a₂ - a₁)| then
    let pace := rnd (dur / |rnd (a₂ - a₁)|)
    let st := (fpLoopCuts rnd vapour sp o2 a₁ a₂).foldl
      (fun (st : ℝ × ℝ) cut => if CutAhead cut st.1 a₂ then
        (cut, fpLoopPiece rnd exp2c vapour h helium sp o2 he pace st.1 cut st.2) else st) (a₁, T)
    fpLoopPiece rnd exp2c vapour h helium sp o2 he pace st.1 a₂ st.2
  else fpLoopHoldAt rnd exp2c vapour h helium sp o2 he a₁ dur T

/-- One segment as Rust computes it, for one inert gas. -/
noncomputable def fpStep (rnd exp2c : ℝ → ℝ) (vapour surface mpb h : ℝ) (helium : Bool) :
    Segment → ℝ → ℝ
  | .stay d o2 he t, T => fpStay rnd exp2c vapour h helium o2 he (fpAmbient rnd surface d mpb) t T
  | .move d₁ d₂ o2 he t, T =>
    if 0 < t then
      if fpAmbient rnd surface d₁ mpb = fpAmbient rnd surface d₂ mpb then
        fpStay rnd exp2c vapour h helium o2 he (fpAmbient rnd surface d₁ mpb) t T
      else
        fpSchreiner rnd exp2P1 T
          (fpInspired rnd vapour (fpFraction rnd helium o2 he) (fpAmbient rnd surface d₁ mpb))
          (rnd (rnd (fpFraction rnd helium o2 he *
            rnd (rnd (fpAmbient rnd surface d₂ mpb - vapour) -
              rnd (fpAmbient rnd surface d₁ mpb - vapour))) / t))
          t h (exp2c (rnd (-t / h)))
    else T
  | .loopStay d sp o2 he t, T => fpLoopStay rnd exp2c vapour surface mpb h helium sp o2 he d t T
  | .loopMove d₁ d₂ sp o2 he t, T =>
    fpLoopRamp rnd exp2c vapour h helium sp o2 he (fpAmbient rnd surface d₁ mpb)
      (fpAmbient rnd surface d₂ mpb) t T

/-- Run a list of segments from a starting tension. -/
def runDive (step : Segment → ℝ → ℝ) : List Segment → ℝ → ℝ
  | [], T => T
  | s :: rest, T => runDive step rest (step s T)

/-- Every update of the run left a nonnegative tension: the model accepted it. -/
def AcceptedRun (step : Segment → ℝ → ℝ) : List Segment → ℝ → Prop
  | [], T => 0 ≤ T
  | s :: rest, T => 0 ≤ T ∧ AcceptedRun step rest (step s T)

/-- How much one segment can add to the difference between computed and real
tensions. `W0` bounds every move's steepness. -/
noncomputable def segmentBudget (W0 : ℝ) : Segment → ℝ
  | .stay .. => 1 / (4 * 10 ^ 12)
  | .move .. => (W0 + 656) / 2 ^ 44 + 1 / 2 ^ 40
  | .loopStay .. => 1 / (4 * 10 ^ 12) + 1 / 2 ^ 37
  | .loopMove .. => (W0 + 5138) / 2 ^ 44 + 2 / 2 ^ 37

/-- The domain of a loop hold: a depth within 14 bar of the surface, a setpoint in
`[1/10, 3]` bar, and a diluent of at most half oxygen and either at least 5%
oxygen or none. -/
def LoopHoldOK (_surface mpb sp o2 he d : ℝ) : Prop :=
  0 ≤ d / mpb ∧ d / mpb ≤ 14 ∧ 1 / 10 ≤ sp ∧ sp ≤ 3 ∧ 0 ≤ he ∧ Binary64Value he ∧ o2 + he ≤ 1 ∧
    (o2 = 0 ∨ (1 / 20 ≤ o2 ∧ o2 ≤ 1 / 2))

/-- A depth at least `2^-30` bar from either boundary where the loop changes
character. -/
def LoopClear (surface mpb sp o2 d : ℝ) : Prop :=
  1 / 2 ^ 30 ≤ |realAmbient surface mpb d - (sp + 627 / 10000)| ∧
    (0 < o2 → 1 / 2 ^ 30 ≤ |realAmbient surface mpb d - (sp / o2 + 627 / 10000)|)

/-- The domain a segment must lie in: depths within 14 bar of the surface, a
valid gas, a duration up to `2^40` minutes (a move at least `2^-40`), real
inspired pressures up to 7.4 bar per gas, and a move no steeper than `W0`. -/
def SegmentOK (surface mpb W0 : ℝ) : Segment → Prop
  | .stay d o2 he t =>
    0 ≤ d / mpb ∧ d / mpb ≤ 14 ∧ 0 ≤ o2 ∧ 0 ≤ he ∧ o2 + he ≤ 1 ∧ 0 ≤ t ∧ t ≤ 2 ^ 40 ∧
      ∀ helium, realInspired surface mpb helium o2 he d ≤ 37 / 5
  | .move d₁ d₂ o2 he t =>
    0 ≤ d₁ / mpb ∧ d₁ / mpb ≤ 14 ∧ 0 ≤ d₂ / mpb ∧ d₂ / mpb ≤ 14 ∧ 0 ≤ o2 ∧ 0 ≤ he ∧
      o2 + he ≤ 1 ∧ 1 / 2 ^ 40 ≤ t ∧ t ≤ 2 ^ 40 ∧
      (∀ helium, realInspired surface mpb helium o2 he d₁ ≤ 37 / 5 ∧
        realInspired surface mpb helium o2 he d₂ ≤ 37 / 5) ∧
      |realAmbient surface mpb d₂ - realAmbient surface mpb d₁| * 640 ≤ W0 * t
  | .loopStay d sp o2 he t =>
    LoopHoldOK surface mpb sp o2 he d ∧ 0 ≤ t ∧ t ≤ 2 ^ 40 ∧
      ∀ helium, realLoopInspired surface mpb sp helium o2 he d ≤ 37 / 5
  | .loopMove d₁ d₂ sp o2 he t =>
    LoopHoldOK surface mpb sp o2 he d₁ ∧ LoopHoldOK surface mpb sp o2 he d₂ ∧
      LoopClear surface mpb sp o2 d₁ ∧ LoopClear surface mpb sp o2 d₂ ∧
      (realAmbient surface mpb d₁ ≤ sp + 627 / 10000 ↔
        realAmbient surface mpb d₂ ≤ sp + 627 / 10000) ∧
      (0 < o2 → (realAmbient surface mpb d₁ ≤ sp / o2 + 627 / 10000 ↔
        realAmbient surface mpb d₂ ≤ sp / o2 + 627 / 10000)) ∧
      1 / 2 ^ 16 ≤ |realAmbient surface mpb d₂ - realAmbient surface mpb d₁| ∧
      1 / 2 ^ 39 ≤ t ∧ t ≤ 2 ^ 39 ∧
      |realAmbient surface mpb d₂ - realAmbient surface mpb d₁| * 640 ≤ W0 * t ∧
      ∀ helium, realLoopInspired surface mpb sp helium o2 he d₁ ≤ 37 / 5 ∧
        realLoopInspired surface mpb sp helium o2 he d₂ ≤ 37 / 5

theorem segmentBudget_nonneg (W0 : ℝ) (hW0 : 0 ≤ W0) (s : Segment) : 0 ≤ segmentBudget W0 s := by
  cases s <;> simp only [segmentBudget] <;> positivity

/-- libm's exp2 as a function, meeting the certificate and Kani's upper bound. -/
def Exp2Certified (rnd exp2c : ℝ → ℝ) : Prop :=
  ∀ x, Binary64Value x → x ≤ 0 → Exp2Output rnd x (exp2c x) ∧ exp2c x ≤ 1

/-- The decay a segment uses: the rounded `-t/h` and exp2 of it. -/
theorem segment_decay (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (t h : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 2 ^ 40) (hh : 1 ≤ h) :
    Binary64Nearest (-t / h) (rnd (-t / h)) ∧ Exp2Output rnd (rnd (-t / h)) (exp2c (rnd (-t / h))) ∧
      exp2c (rnd (-t / h)) ≤ 1 := by
  have hq : |(-t / h)| ≤ 2 ^ 60 := by
    rw [abs_div, abs_neg, abs_of_nonneg ht0, abs_of_pos (by linarith)]
    calc t / h ≤ t := div_le_self ht0 hh
      _ ≤ 2 ^ 60 := ht1.trans (by norm_num)
  have hn := hr _ hq
  have hx := binary64_nearest_nonpositive _ _ (haldane_argument_nonpos t h ht0 (by linarith)) hn
  exact ⟨hn, hexp2 _ hn.1 hx⟩

/-- The rounded inspired pressure at a depth, against the real one. -/
theorem segment_inspired (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour surface mpb : ℝ) (helium : Bool) (o2 he d : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2)
    (hd0 : 0 ≤ d / mpb) (hd1 : d / mpb ≤ 14) (ho : 0 ≤ o2) (hh : 0 ≤ he) (hsum : o2 + he ≤ 1) :
    0 ≤ realFraction helium o2 he ∧ realFraction helium o2 he ≤ 1 ∧
      0 ≤ fpFraction rnd helium o2 he ∧
      |fpFraction rnd helium o2 he - realFraction helium o2 he| ≤ 2 / 2 ^ 47 ∧
      |fpAmbient rnd surface d mpb - realAmbient surface mpb d| ≤ 2 / 2 ^ 47 ∧
      0 ≤ realInspired surface mpb helium o2 he d ∧
      0 ≤ fpInspired rnd vapour (fpFraction rnd helium o2 he) (fpAmbient rnd surface d mpb) ∧
      |fpInspired rnd vapour (fpFraction rnd helium o2 he) (fpAmbient rnd surface d mpb) -
        realInspired surface mpb helium o2 he d| ≤ 1 / 2 ^ 41 := by
  have hamb := fpAmbient_error rnd hr surface d mpb hs0 hs1 hd0 hd1
  have hfr : 0 ≤ realFraction helium o2 he ∧ realFraction helium o2 he ≤ 1 ∧
      0 ≤ fpFraction rnd helium o2 he ∧
      |fpFraction rnd helium o2 he - realFraction helium o2 he| ≤ 2 / 2 ^ 47 := by
    cases helium with
    | true =>
      simp only [realFraction, fpFraction, ite_true, sub_self, abs_zero]
      exact ⟨hh, by linarith, hh, by positivity⟩
    | false =>
      simp only [realFraction, fpFraction, Bool.false_eq_true, ite_false]
      obtain ⟨hf0, hf⟩ := fpNitrogenFraction_error rnd hr o2 he ho hh hsum
      exact ⟨by linarith, by linarith, hf0, hf⟩
  obtain ⟨hr0, hr1, hc0, hcf⟩ := hfr
  have hins := fpInspired_error rnd hr vapour _ _ _ (realAmbient surface mpb d) hvap hc0 hcf hr1
    hamb (by unfold realAmbient; linarith) (by unfold realAmbient; linarith)
  refine ⟨hr0, hr1, hc0, hcf, hamb, ?_, hins.1, hins.2⟩
  unfold realInspired realAmbient
  exact mul_nonneg hr0 (by linarith)

-- 2^-1074 and binary64Max are past Lean's default limits on literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
/-- A stay, computed, against the real Haldane update from another state. -/
theorem stay_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour h : ℝ) (helium : Bool) (o2 he a t C R Ac Ar : ℝ)
    (hh : 1 ≤ h) (ht0 : 0 ≤ t) (ht1 : t ≤ 2 ^ 40)
    (hAc : Ac = fpInspired rnd vapour (fpFraction rnd helium o2 he) a)
    (hA0 : 0 ≤ Ac) (hA1 : Ac ≤ 15 / 2) (hC : Binary64Value C) (hC0 : 0 ≤ C) (hC1 : C ≤ 15 / 2) :
    Binary64Value (fpStay rnd exp2c vapour h helium o2 he a t C) ∧
      |fpStay rnd exp2c vapour h helium o2 he a t C - haldane R Ar (decayRate h) t| ≤
        max |C - R| |Ac - Ar| + 1 / (4 * 10 ^ 12) := by
  unfold fpStay
  rw [← hAc]
  split_ifs with htp
  · obtain ⟨hdiv, hexp, hd1⟩ := segment_decay rnd exp2c hr hexp2 t h ht0 ht1 hh
    have htmax : t ≤ binary64Max := by
      refine ht1.trans ?_
      unfold binary64Max
      have h1 : (2 : ℝ) ^ (40 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (40 : ℤ) = 2 ^ 40 := by norm_num
      nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
    obtain ⟨hd, hd'⟩ := exp2Output_decay_bounds rnd hr t h _ _ ht0 hh hdiv hexp
    have habs : ∀ x : ℝ, 0 ≤ x → x ≤ 15 / 2 → |x| ≤ 8 := fun x h0 h1 => by
      rw [abs_of_nonneg h0]; linarith
    exact ⟨binary64Interpolation_value rnd hr C Ac _ (habs C hC0 hC1) (habs Ac hA0 hA1) hd hd',
      constant_step_close rnd hr C R Ac Ar t h _ _ hC0 hC1 hA0 hA1 ht0 htmax hh hdiv hexp hd1⟩
  · have ht : t = 0 := le_antisymm (not_lt.mp htp) ht0
    subst ht
    refine ⟨hC, ?_⟩
    rw [haldane_initial]
    have : |C - R| ≤ max |C - R| |Ac - Ar| := le_max_left _ _
    have : (0 : ℝ) ≤ 1 / (4 * 10 ^ 12) := by positivity
    linarith

/-- `fpInspired_error` with a fraction off by up to `2^-42` and a driving pressure
off by up to `4·2^-47`, as a rebreather loop's equivalent gas has: the result
is within `2^-37` bar. -/
theorem fpInspired_error_loose (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour fc fr ac ar : ℝ) (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56)
    (hfc0 : 0 ≤ fc) (hf : |fc - fr| ≤ 1 / 2 ^ 42) (hfr1 : fr ≤ 1)
    (ha : |ac - ar| ≤ 4 / 2 ^ 47) (har0 : 627 / 10000 + 1 / 2 ^ 30 ≤ ar) (har1 : ar ≤ 16) :
    0 ≤ fpInspired rnd vapour fc ac ∧
      |fpInspired rnd vapour fc ac - fr * (ar - 627 / 10000)| ≤ 1 / 2 ^ 37 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have hva := abs_le.mp hvap
  have haa := abs_le.mp ha
  have hsmall : (4 : ℝ) / 2 ^ 47 + 1 / 2 ^ 56 ≤ 1 / 2 ^ 30 := by norm_num
  have hbd : |ac - vapour| ≤ 64 := by rw [abs_le]; constructor <;> linarith
  have r1 := e (ac - vapour) hbd
  set B := rnd (ac - vapour)
  have hB0 : 0 ≤ B := nearest_ge_of_representable _ _ _ binary64Value_zero (by linarith)
    (hr _ (hdom _ hbd))
  set Br := ar - 627 / 10000
  have hBr0 : 0 ≤ Br := by simp only [Br]; linarith
  have hBr1 : Br ≤ 16 := by simp only [Br]; linarith
  have hB : |B - Br| ≤ 6 / 2 ^ 47 := by
    have hid : B - Br = (B - (ac - vapour)) + (ac - ar) - (vapour - 627 / 10000) := by
      simp only [Br]; ring
    rw [hid]
    have := abs_sub ((B - (ac - vapour)) + (ac - ar)) (vapour - 627 / 10000)
    have := abs_add_le (B - (ac - vapour)) (ac - ar)
    have : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 := by norm_num
    linarith
  have hfc1 : fc ≤ 2 := by linarith [(abs_le.mp hf).2, show (1 : ℝ) / 2 ^ 42 ≤ 1 by norm_num]
  have hBb : B ≤ 17 := by linarith [(abs_le.mp hB).2, show (6 : ℝ) / 2 ^ 47 ≤ 1 by norm_num]
  have hprod : |fc * B| ≤ 64 := by
    rw [abs_of_nonneg (mul_nonneg hfc0 hB0)]; nlinarith
  have r2 := e (fc * B) hprod
  refine ⟨nearest_ge_of_representable _ _ _ binary64Value_zero (mul_nonneg hfc0 hB0)
    (hr _ (hdom _ hprod)), ?_⟩
  unfold fpInspired
  have hid : rnd (fc * B) - fr * Br = (rnd (fc * B) - fc * B) + fc * (B - Br) + (fc - fr) * Br := by
    ring
  rw [hid]
  have h1 : |fc * (B - Br)| ≤ 2 * (6 / 2 ^ 47) := by
    rw [abs_mul, abs_of_nonneg hfc0]; exact mul_le_mul hfc1 hB (abs_nonneg _) (by norm_num)
  have h2 : |(fc - fr) * Br| ≤ 1 / 2 ^ 42 * 16 := by
    rw [abs_mul, abs_of_nonneg hBr0]; exact mul_le_mul hf hBr1 hBr0 (by positivity)
  have := abs_add_le ((rnd (fc * B) - fc * B) + fc * (B - Br)) ((fc - fr) * Br)
  have := abs_add_le (rnd (fc * B) - fc * B) (fc * (B - Br))
  have : (1 : ℝ) / 2 ^ 47 + 2 * (6 / 2 ^ 47) + 1 / 2 ^ 42 * 16 ≤ 1 / 2 ^ 37 := by norm_num
  linarith

/-- `fpInspired_error_loose` without the margin above water vapour: the computed
driving pressure is at least the computed water vapour, and the real one is
at most 16 bar. -/
theorem fpInspired_error_near (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour fc fr ac ar : ℝ) (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56)
    (hfc0 : 0 ≤ fc) (hf : |fc - fr| ≤ 1 / 2 ^ 42) (hfr1 : fr ≤ 1)
    (ha : |ac - ar| ≤ 4 / 2 ^ 47) (hac : vapour ≤ ac) (har1 : ar ≤ 16) :
    0 ≤ fpInspired rnd vapour fc ac ∧
      |fpInspired rnd vapour fc ac - fr * (ar - 627 / 10000)| ≤ 600 / 2 ^ 47 := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have hva := abs_le.mp hvap
  have haa := abs_le.mp ha
  have hbd : |ac - vapour| ≤ 64 := by rw [abs_le]; constructor <;> linarith
  have r1 := e (ac - vapour) hbd
  set B := rnd (ac - vapour)
  have hB0 : 0 ≤ B := nearest_ge_of_representable _ _ _ binary64Value_zero (by linarith)
    (hr _ (hdom _ hbd))
  set Br := ar - 627 / 10000
  have hBr : |Br| ≤ 16 := by simp only [Br]; rw [abs_le]; constructor <;> linarith
  have hB : |B - Br| ≤ 6 / 2 ^ 47 := by
    have hid : B - Br = (B - (ac - vapour)) + (ac - ar) - (vapour - 627 / 10000) := by
      simp only [Br]; ring
    rw [hid]
    have := abs_sub ((B - (ac - vapour)) + (ac - ar)) (vapour - 627 / 10000)
    have := abs_add_le (B - (ac - vapour)) (ac - ar)
    have : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 := by norm_num
    linarith
  have hfc1 : fc ≤ 2 := by linarith [(abs_le.mp hf).2, show (1 : ℝ) / 2 ^ 42 ≤ 1 by norm_num]
  have hBb : B ≤ 17 := by
    linarith [(abs_le.mp hB).2, (abs_le.mp hBr).2, show (6 : ℝ) / 2 ^ 47 ≤ 1 by norm_num]
  have hprod : |fc * B| ≤ 64 := by
    rw [abs_of_nonneg (mul_nonneg hfc0 hB0)]; nlinarith
  have r2 := e (fc * B) hprod
  refine ⟨nearest_ge_of_representable _ _ _ binary64Value_zero (mul_nonneg hfc0 hB0)
    (hr _ (hdom _ hprod)), ?_⟩
  unfold fpInspired
  have hid : rnd (fc * B) - fr * Br = (rnd (fc * B) - fc * B) + fc * (B - Br) + (fc - fr) * Br := by
    ring
  rw [hid]
  have h1 : |fc * (B - Br)| ≤ 2 * (6 / 2 ^ 47) := by
    rw [abs_mul, abs_of_nonneg hfc0]; exact mul_le_mul hfc1 hB (abs_nonneg _) (by norm_num)
  have h2 : |(fc - fr) * Br| ≤ 1 / 2 ^ 42 * 16 := by
    rw [abs_mul]; exact mul_le_mul hf hBr (abs_nonneg _) (by positivity)
  have := abs_add_le ((rnd (fc * B) - fc * B) + fc * (B - Br)) ((fc - fr) * Br)
  have := abs_add_le (rnd (fc * B) - fc * B) (fc * (B - Br))
  have : (1 : ℝ) / 2 ^ 47 + 2 * (6 / 2 ^ 47) + 1 / 2 ^ 42 * 16 ≤ 600 / 2 ^ 47 := by norm_num
  linarith

/-- The loop's real inspired pressure against each regime's formula, near that
regime: the regimes meet continuously at each boundary with slopes at most one,
so taking a regime up to `ε` bar outside its range costs at most `ε` bar. -/
theorem loop_regime_gap (sp o2 he A ε : ℝ) (helium : Bool) (hsp0 : 1 / 10 ≤ sp) (hhe : 0 ≤ he)
    (hsum : o2 + he ≤ 1) (ho0 : 0 ≤ o2) (ho1 : o2 ≤ 1 / 2) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hA : 1 / 2 ≤ A) :
    0 ≤ realLoopAt sp o2 he helium A ∧
    (A ≤ sp + 627 / 10000 + ε → |realLoopAt sp o2 he helium A| ≤ ε) ∧
    (sp + 627 / 10000 - ε ≤ A → (0 < o2 → A ≤ sp / o2 + 627 / 10000 + ε) →
      |realLoopAt sp o2 he helium A -
        (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) * (A - sp - 627 / 10000)| ≤
        ε) ∧
    (0 < o2 → sp / o2 + 627 / 10000 - ε ≤ A →
      |realLoopAt sp o2 he helium A - realFraction helium o2 he * (A - 627 / 10000)| ≤ ε) := by
  set F := realFraction helium o2 he with hFdef
  have hI : 1 / 2 ≤ 1 - o2 := by linarith
  have hF : 0 ≤ F ∧ F ≤ 1 - o2 := by
    cases helium <;> simp only [F, realFraction, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith
  have hq : (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) = F / (1 - o2) := by
    cases helium <;> simp only [F, realFraction, Bool.false_eq_true, ite_false, ite_true]
  have hq0 : 0 ≤ F / (1 - o2) := div_nonneg hF.1 (by linarith)
  have hq1 : F / (1 - o2) ≤ 1 := (div_le_one (by linarith)).mpr hF.2
  have hc2 : 0 < o2 → sp + 627 / 10000 + 1 / 10 ≤ sp / o2 + 627 / 10000 := by
    intro hop
    have : 2 * sp ≤ sp / o2 := by rw [le_div_iff₀ hop]; nlinarith
    linarith
  -- Diluent and equivalent gas, compared: they meet at the deep boundary.
  have hid : 0 < o2 → F * (A - 627 / 10000) - F / (1 - o2) * (A - sp - 627 / 10000) =
      -(F * o2 / (1 - o2)) * (A - (sp / o2 + 627 / 10000)) := by
    intro hop
    have : (1 - o2) ≠ 0 := by intro h; linarith
    field_simp
    ring
  have hco : F * o2 / (1 - o2) ≤ 1 ∧ 0 ≤ F * o2 / (1 - o2) := by
    refine ⟨(div_le_one (by linarith)).mpr ?_, div_nonneg (mul_nonneg hF.1 ho0) (by linarith)⟩
    nlinarith
  have hcomp : 0 < o2 → |F * (A - 627 / 10000) - F / (1 - o2) * (A - sp - 627 / 10000)| =
      F * o2 / (1 - o2) * |A - (sp / o2 + 627 / 10000)| := by
    intro hop
    rw [hid hop, abs_mul, abs_neg, abs_of_nonneg hco.2]
  have hcb : ∀ x : ℝ, |x| ≤ ε → F * o2 / (1 - o2) * |x| ≤ ε := fun x hx => by
    calc F * o2 / (1 - o2) * |x| ≤ 1 * ε := mul_le_mul hco.1 hx (abs_nonneg _) (by norm_num)
      _ = ε := by ring
  unfold realLoopAt
  rw [hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with h1 h2
    · exact le_rfl
    · exact mul_nonneg hF.1 (by linarith)
    · exact mul_nonneg hq0 (by linarith)
  · intro hle
    split_ifs with h1 h2
    · rw [abs_zero]; exact hε0
    · have := hc2 h2.1; linarith [h2.2]
    · rw [abs_of_nonneg (mul_nonneg hq0 (by linarith))]
      calc F / (1 - o2) * (A - sp - 627 / 10000) ≤ 1 * ε :=
            mul_le_mul hq1 (by linarith) (by linarith) (by norm_num)
        _ = ε := by ring
  · intro hlo hhi
    split_ifs with h1 h2
    · rw [zero_sub, abs_neg, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hq0 (by linarith))]
      calc -(F / (1 - o2) * (A - sp - 627 / 10000)) = F / (1 - o2) * (sp + 627 / 10000 - A) := by
            ring
        _ ≤ 1 * ε := mul_le_mul hq1 (by linarith) (by linarith) (by norm_num)
        _ = ε := by ring
    · rw [hcomp h2.1]
      exact hcb _ (by have := hhi h2.1; rw [abs_le]; constructor <;> linarith [h2.2])
    · rw [sub_self, abs_zero]; exact hε0
  · intro hop hlo
    split_ifs with h1 h2
    · have := hc2 hop; linarith
    · rw [sub_self, abs_zero]; exact hε0
    · rw [abs_sub_comm, hcomp hop]
      have : ¬ (sp / o2 + 627 / 10000 ≤ A) := fun h => h2 ⟨hop, h⟩
      push Not at this
      exact hcb _ (by rw [abs_le]; constructor <;> linarith)

-- A long case analysis; it needs more than the default elaboration budget.
set_option maxHeartbeats 4000000 in
/-- On a loop hold at any depth, the computed inspired pressure is within `2^-37`
bar of the real one. Away from a boundary where the loop changes character the
computed regime is the real one; within about `5·2^-47` bar of one it may be
the other, and the regimes meet there continuously. -/
theorem loop_inspired_close (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour surface mpb : ℝ) (helium : Bool) (sp o2 he d : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvapv : Binary64Value vapour)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2)
    (hok : LoopHoldOK surface mpb sp o2 he d) :
    ∃ o2' he' a', (∀ exp2c h t T, fpLoopStay rnd exp2c vapour surface mpb h helium sp o2 he d t T =
        fpStay rnd exp2c vapour h helium o2' he' a' t T) ∧
      0 ≤ fpInspired rnd vapour (fpFraction rnd helium o2' he') a' ∧
      0 ≤ realLoopInspired surface mpb sp helium o2 he d ∧
      |fpInspired rnd vapour (fpFraction rnd helium o2' he') a' -
        realLoopInspired surface mpb sp helium o2 he d| ≤ 1 / 2 ^ 37 := by
  obtain ⟨hd0, hd1, hsp0, hsp1, hhe, hhev, hsum, ho⟩ := hok
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have hva := abs_le.mp hvap
  have ho0 : 0 ≤ o2 := by
    rcases ho with h | h
    · rw [h]
    · linarith [h.1]
  have ho1 : o2 ≤ 1 / 2 := by
    rcases ho with h | h
    · rw [h]; norm_num
    · linarith [h.2]
  set A := realAmbient surface mpb d
  have hA : 1 / 2 ≤ A ∧ A ≤ 16 := by simp only [A, realAmbient]; constructor <;> linarith
  have hAdef : A = surface + d / mpb := rfl
  have hamb := fpAmbient_error rnd hr surface d mpb hs0 hs1 hd0 hd1
  have hav : Binary64Value (fpAmbient rnd surface d mpb) := by
    have := abs_le.mp (e (d / mpb) (by rw [abs_le]; constructor <;> linarith))
    exact (hr _ (hdom _ (by rw [abs_le]; constructor <;> linarith))).1
  set a := fpAmbient rnd surface d mpb
  have haa := abs_le.mp hamb
  have hreal : realLoopInspired surface mpb sp helium o2 he d = realLoopAt sp o2 he helium A :=
    realLoopInspired_eq surface mpb sp helium o2 he d
  rw [hreal]
  obtain ⟨hreal0, hgox, hgeq, hgdil⟩ :=
    loop_regime_gap sp o2 he A (5 / 2 ^ 47) helium hsp0 hhe hsum ho0 ho1 (by positivity)
      (by norm_num) hA.1
  have hbud : (5 : ℝ) / 2 ^ 47 ≤ 1 / 2 ^ 37 := by norm_num
  -- The diluent's inert fraction, computed: within `3·2^-47` of `1 - o2 ≥ 1/2`.
  obtain ⟨hn0, hn⟩ := fpNitrogenFraction_error rnd hr o2 he ho0 hhe hsum
  set n2 := fpNitrogenFraction rnd o2 he
  have hni : |n2 + he| ≤ 64 := by
    have := abs_le.mp hn; rw [abs_le]; constructor <;> linarith
  have ri := e (n2 + he) hni
  set inert := rnd (n2 + he)
  have hinert : |inert - (1 - o2)| ≤ 3 / 2 ^ 47 := by
    have hid : inert - (1 - o2) = (inert - (n2 + he)) + (n2 - (1 - o2 - he)) := by ring
    rw [hid]; have := abs_add_le (inert - (n2 + he)) (n2 - (1 - o2 - he)); linarith
  have hinert0 : ¬ inert ≤ 0 := by
    have := (abs_le.mp hinert).1; have : (3 : ℝ) / 2 ^ 47 ≤ 1 / 4 := by norm_num
    intro h; linarith
  -- The boundaries, computed.
  have hc1' := abs_le.mp (e (sp + vapour) (by rw [abs_le]; constructor <;> linarith))
  have hsm : (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 := by norm_num
  have hdeep : 0 < o2 → |rnd (rnd (sp / o2) + vapour) - (sp / o2 + 627 / 10000)| ≤ 3 / 2 ^ 47 := by
    intro hop
    have ho' : 1 / 20 ≤ o2 := by
      rcases ho with h | h
      · linarith
      · exact h.1
    have hq : sp / o2 ≤ 60 := by rw [div_le_iff₀ hop]; linarith
    have hq0 : 0 ≤ sp / o2 := div_nonneg (by linarith) hop.le
    have rqa := abs_le.mp (e (sp / o2) (by rw [abs_of_nonneg hq0]; linarith))
    have rca := abs_le.mp (e (rnd (sp / o2) + vapour) (by rw [abs_le]; constructor <;> linarith))
    rw [abs_le]; constructor <;> linarith
  have h0 : fpFraction rnd helium 1 0 = 0 := by
    cases helium <;> simp only [fpFraction, fpNitrogenFraction, ite_true, Bool.false_eq_true,
      ite_false, add_zero]
    rw [binary64_nearest_exact _ _ binary64Value_one (hr 1 (by norm_num)), sub_self,
      binary64_nearest_exact _ _ binary64Value_zero (hr 0 (by norm_num))]
  by_cases hox : a ≤ rnd (sp + vapour)
  · -- Computed oxygen: nothing inert is breathed; the real ambient is at most
    -- just past the shallow boundary.
    refine ⟨1, 0, a, fun exp2c h t T => ?_, ?_, hreal0, ?_⟩
    · unfold fpLoopStay fpLoopHoldAt; rw [ite_eq_left (Or.inr hox)]
    · rw [h0, fpInspired, zero_mul, binary64_nearest_exact _ _ binary64Value_zero (hr 0 (by norm_num))]
    · rw [h0, fpInspired, zero_mul, binary64_nearest_exact _ _ binary64Value_zero (hr 0 (by norm_num)),
        zero_sub, abs_neg]
      exact (hgox (by linarith)).trans hbud
  have hcomp : ¬ (inert ≤ 0 ∨ a ≤ rnd (sp + vapour)) := by
    rintro (h | h)
    · exact hinert0 h
    · exact hox h
  push Not at hox
  by_cases hdil : 0 < o2 ∧ rnd (rnd (sp / o2) + vapour) ≤ a
  · -- Computed plain diluent: the real ambient is at least just short of the
    -- deep boundary.
    obtain ⟨-, -, -, -, -, -, hAc0, hAc⟩ :=
      segment_inspired rnd hr vapour surface mpb helium o2 he d hvap hs0 hs1 hd0 hd1 ho0 hhe hsum
    refine ⟨o2, he, a, fun exp2c h t T => ?_, hAc0, hreal0, ?_⟩
    · unfold fpLoopStay fpLoopHoldAt; rw [ite_eq_right hcomp, ite_eq_left hdil]
    · have hg := hgdil hdil.1 (by have := abs_le.mp (hdeep hdil.1); linarith [hdil.2])
      have hri : realInspired surface mpb helium o2 he d =
          realFraction helium o2 he * (A - 627 / 10000) := rfl
      rw [hri] at hAc
      have := abs_sub_le (fpInspired rnd vapour (fpFraction rnd helium o2 he) a)
        (realFraction helium o2 he * (A - 627 / 10000)) (realLoopAt sp o2 he helium A)
      rw [abs_sub_comm (realFraction helium o2 he * (A - 627 / 10000))] at this
      have : (1 : ℝ) / 2 ^ 41 + 5 / 2 ^ 47 ≤ 1 / 2 ^ 37 := by norm_num
      linarith
  -- Computed in between, on the equivalent gas.
  have hcomp2 : ¬ (0 < o2 ∧ rnd (rnd (sp / o2) + vapour) ≤ a) := hdil
  have hin0 : 1 / 4 ≤ inert := by
    have := (abs_le.mp hinert).1; have : (3 : ℝ) / 2 ^ 47 ≤ 1 / 4 := by norm_num
    linarith
  have hheI : he ≤ inert := nearest_ge_of_representable _ _ _ hhev (by linarith)
    (hr _ (hdom _ hni))
  have hq : |he / inert| ≤ 64 := by
    rw [abs_of_nonneg (div_nonneg hhe (by linarith))]
    rw [div_le_iff₀ (by linarith)]; linarith
  have rs := e (he / inert) hq
  set share := rnd (he / inert)
  have hsv : Binary64Value share := (hr _ (hdom _ hq)).1
  have hs0' : 0 ≤ share := nearest_ge_of_representable _ _ _ binary64Value_zero
    (div_nonneg hhe (by linarith)) (hr _ (hdom _ hq))
  have hI : 0 < 1 - o2 := by linarith
  have hshare : |share - he / (1 - o2)| ≤ 16 / 2 ^ 47 := by
    have hdiff : |he / inert - he / (1 - o2)| ≤ 15 / 2 ^ 47 := by
      rw [div_sub_div _ _ (by linarith) (ne_of_gt hI), abs_div,
        abs_of_pos (mul_pos (by linarith) hI), div_le_iff₀ (mul_pos (by linarith) hI)]
      rw [show he * (1 - o2) - inert * he = he * ((1 - o2) - inert) by ring, abs_mul,
        abs_of_nonneg hhe, abs_sub_comm]
      have h1 : he * |inert - (1 - o2)| ≤ 1 * (3 / 2 ^ 47) :=
        mul_le_mul (by linarith) hinert (abs_nonneg _) (by norm_num)
      have hin : 9 / 20 ≤ inert := by
        have := (abs_le.mp hinert).1; have : (3 : ℝ) / 2 ^ 47 ≤ 1 / 20 := by norm_num
        linarith
      have h2 : 1 / 5 ≤ inert * (1 - o2) := by nlinarith
      have h3 : (1 : ℝ) * (3 / 2 ^ 47) ≤ 15 / 2 ^ 47 * (1 / 5) := by norm_num
      have h4 : 15 / 2 ^ 47 * (1 / 5) ≤ 15 / 2 ^ 47 * (inert * (1 - o2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have := abs_sub_le share (he / inert) (he / (1 - o2))
    linarith
  have hshr1 : he / (1 - o2) ≤ 1 := (div_le_one hI).mpr (by linarith)
  -- The driving pressure, ambient less the setpoint: computed, at least the
  -- computed water vapour, since the computed ambient is a binary64 value past
  -- the rounded shallow boundary.
  have hdr := e (a - sp) (by rw [abs_le]; constructor <;> linarith)
  have hdrive : |rnd (a - sp) - (A - sp)| ≤ 4 / 2 ^ 47 := by
    have := abs_sub_le (rnd (a - sp)) (a - sp) (A - sp)
    rw [show a - sp - (A - sp) = a - A by ring] at this
    have : |a - A| ≤ 2 / 2 ^ 47 := by rw [hAdef]; exact hamb
    linarith
  have hpast : sp + vapour ≤ a := by
    by_contra hlt
    push Not at hlt
    have := nearest_ge_of_representable _ _ _ hav hlt.le
      (hr _ (hdom _ (by rw [abs_le]; constructor <;> linarith)))
    linarith
  have hac : vapour ≤ rnd (a - sp) := nearest_ge_of_representable _ _ _ hvapv (by linarith)
    (hr _ (hdom _ (by rw [abs_le]; constructor <;> linarith)))
  -- Per gas: the computed fraction of the equivalent gas.
  have hfrac : 0 ≤ fpFraction rnd helium 0 share ∧
      |fpFraction rnd helium 0 share -
        (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2))| ≤ 1 / 2 ^ 42 ∧
      (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) ≤ 1 := by
    cases helium with
    | true =>
      simp only [fpFraction, ite_true]
      exact ⟨hs0', hshare.trans (by norm_num), hshr1⟩
    | false =>
      have hs1' : share ≤ 1 := nearest_le_of_representable _ _ _ binary64Value_one
        ((div_le_one (by linarith)).mpr hheI) (hr _ (hdom _ hq))
      simp only [fpFraction, fpNitrogenFraction, Bool.false_eq_true, ite_false, zero_add]
      rw [binary64_nearest_exact _ _ hsv (hr _ (hdom _ (by rw [abs_of_nonneg hs0']; linarith)))]
      have hn2r : (1 - o2 - he) / (1 - o2) = 1 - he / (1 - o2) := by field_simp
      rw [hn2r]
      have h1 := e (1 - share) (by rw [abs_le]; constructor <;> linarith)
      refine ⟨nearest_ge_of_representable _ _ _ binary64Value_zero (by linarith)
        (hr _ (hdom _ (by rw [abs_le]; constructor <;> linarith))), ?_, by
          have := div_nonneg hhe hI.le; linarith⟩
      have := abs_sub_le (rnd (1 - share)) (1 - share) (1 - he / (1 - o2))
      rw [show 1 - share - (1 - he / (1 - o2)) = -(share - he / (1 - o2)) by ring, abs_neg] at this
      have : (1 : ℝ) / 2 ^ 47 + 16 / 2 ^ 47 ≤ 1 / 2 ^ 42 := by norm_num
      linarith
  obtain ⟨hfc0, hfc, hfr1⟩ := hfrac
  obtain ⟨hAc0, hAc⟩ := fpInspired_error_near rnd hr vapour _ _ (rnd (a - sp)) (A - sp) hvap
    hfc0 hfc hfr1 hdrive hac (by linarith)
  refine ⟨0, share, rnd (a - sp), fun exp2c h t T => ?_, hAc0, hreal0, ?_⟩
  · unfold fpLoopStay fpLoopHoldAt; rw [ite_eq_right hcomp, ite_eq_right hcomp2]
  · have hg := hgeq (by linarith) (fun hop => by
      have := abs_le.mp (hdeep hop)
      have : a < rnd (rnd (sp / o2) + vapour) := by
        by_contra hh; push Not at hh; exact hdil ⟨hop, hh⟩
      linarith)
    rw [show A - sp - 627 / 10000 = (A - sp) - 627 / 10000 by ring] at hg
    have := abs_sub_le (fpInspired rnd vapour (fpFraction rnd helium 0 share) (rnd (a - sp)))
      ((if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) * ((A - sp) - 627 / 10000))
      (realLoopAt sp o2 he helium A)
    rw [abs_sub_comm ((if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) * _)] at this
    have : (600 : ℝ) / 2 ^ 47 + 5 / 2 ^ 47 ≤ 1 / 2 ^ 37 := by norm_num
    linarith

-- A long case analysis; it needs more than the default elaboration budget.
set_option maxHeartbeats 2000000 in
/-- At a computed ambient pressure within `4·2^-47` of a real one that is at
least `2^-30` bar from either boundary, the computed `drive_at` picks the real
regime: its shift is exact, its gas fraction is within `2^-42` of the real
share, and the real inspired pressure at any ambient on the same side of both
boundaries is that share of the shifted ambient less water vapour. -/
theorem loop_drive_at (rnd : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (vapour : ℝ) (helium : Bool) (sp o2 he x X : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56)
    (hsp0 : 1 / 10 ≤ sp) (hsp1 : sp ≤ 3) (hhe : 0 ≤ he) (hhev : Binary64Value he)
    (hsum : o2 + he ≤ 1) (ho : o2 = 0 ∨ (1 / 20 ≤ o2 ∧ o2 ≤ 1 / 2))
    (hx : |x - X| ≤ 8 / 2 ^ 47)
    (hsep1 : 1 / 2 ^ 30 ≤ |X - (sp + 627 / 10000)|)
    (hsep2 : 0 < o2 → 1 / 2 ^ 30 ≤ |X - (sp / o2 + 627 / 10000)|) :
    ∃ fr, 0 ≤ fr ∧ fr ≤ 1 ∧
      0 ≤ fpFraction rnd helium (fpLoopDrive rnd vapour sp o2 he x).2.1
        (fpLoopDrive rnd vapour sp o2 he x).2.2 ∧
      |fpFraction rnd helium (fpLoopDrive rnd vapour sp o2 he x).2.1
        (fpLoopDrive rnd vapour sp o2 he x).2.2 - fr| ≤ 1 / 2 ^ 42 ∧
      ∀ Y, 1 / 2 ≤ Y → 1 / 2 ^ 30 ≤ |Y - (sp + 627 / 10000)| →
        (Y ≤ sp + 627 / 10000 ↔ X ≤ sp + 627 / 10000) →
        ((0 < o2 ∧ sp / o2 + 627 / 10000 ≤ Y) ↔ (0 < o2 ∧ sp / o2 + 627 / 10000 ≤ X)) →
        627 / 10000 + 1 / 2 ^ 30 ≤ Y - (fpLoopDrive rnd vapour sp o2 he x).1 ∧
        realLoopAt sp o2 he helium Y =
          fr * (Y - (fpLoopDrive rnd vapour sp o2 he x).1 - 627 / 10000) := by
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hdom : ∀ x : ℝ, |x| ≤ 64 → |x| ≤ 2 ^ 60 := fun x hx => hx.trans (by norm_num)
  have hva := abs_le.mp hvap
  have hxa := abs_le.mp hx
  have ho0 : 0 ≤ o2 := by
    rcases ho with h | h
    · rw [h]
    · linarith [h.1]
  have ho1 : o2 ≤ 1 / 2 := by
    rcases ho with h | h
    · rw [h]; norm_num
    · linarith [h.2]
  -- The diluent's inert fraction, computed.
  obtain ⟨hn0, hn⟩ := fpNitrogenFraction_error rnd hr o2 he ho0 hhe hsum
  set n2 := fpNitrogenFraction rnd o2 he
  have hni : |n2 + he| ≤ 64 := by
    have := abs_le.mp hn; rw [abs_le]; constructor <;> linarith
  have ri := e (n2 + he) hni
  set inert := rnd (n2 + he)
  have hinert : |inert - (1 - o2)| ≤ 3 / 2 ^ 47 := by
    have hid : inert - (1 - o2) = (inert - (n2 + he)) + (n2 - (1 - o2 - he)) := by ring
    rw [hid]; have := abs_add_le (inert - (n2 + he)) (n2 - (1 - o2 - he)); linarith
  have hin : 9 / 20 ≤ inert := by
    have := (abs_le.mp hinert).1; have : (3 : ℝ) / 2 ^ 47 ≤ 1 / 20 := by norm_num
    linarith
  have hinert0 : ¬ inert ≤ 0 := by intro h; linarith
  have hc1 := abs_le.mp (e (sp + vapour) (by rw [abs_le]; constructor <;> linarith))
  have hgap : (8 : ℝ) / 2 ^ 47 + 1 / 2 ^ 47 + 1 / 2 ^ 56 < 1 / 2 ^ 30 := by norm_num
  have hreal_oxy : ∀ Y, (Y ≤ sp + 627 / 10000 ↔ X ≤ sp + 627 / 10000) →
      X ≤ sp + 627 / 10000 → realLoopAt sp o2 he helium Y = 0 := by
    intro Y hY hXo; simp only [realLoopAt]; rw [ite_eq_left (hY.mpr hXo)]
  by_cases hox : X ≤ sp + 627 / 10000
  · -- Oxygen.
    have hX' : X ≤ sp + 627 / 10000 - 1 / 2 ^ 30 := by
      rw [abs_of_nonpos (by linarith)] at hsep1; linarith
    have hd : fpLoopDrive rnd vapour sp o2 he x = (0, 1, 0) := by
      unfold fpLoopDrive; rw [ite_eq_left (Or.inr (by linarith))]
    have h0 : fpFraction rnd helium 1 0 = 0 := by
      cases helium <;> simp only [fpFraction, fpNitrogenFraction, ite_true, Bool.false_eq_true,
        ite_false, add_zero]
      rw [binary64_nearest_exact _ _ binary64Value_one (hr 1 (by norm_num)), sub_self,
        binary64_nearest_exact _ _ binary64Value_zero (hr 0 (by norm_num))]
    refine ⟨0, le_rfl, zero_le_one, ?_, ?_, fun Y hY hYs hYo _ => ?_⟩
    · rw [hd]; simp only [h0, le_refl]
    · rw [hd]; simp only [h0, sub_zero, abs_zero]; positivity
    · rw [hd, hreal_oxy Y hYo hox]
      simp only [sub_zero, zero_mul, and_true]
      have : (627 : ℝ) / 10000 + 1 / 2 ^ 30 ≤ 1 / 2 := by norm_num
      linarith
  have hX' : sp + 627 / 10000 + 1 / 2 ^ 30 ≤ X := by
    rw [abs_of_nonneg (by linarith)] at hsep1; linarith
  have hcomp : ¬ (inert ≤ 0 ∨ x ≤ rnd (sp + vapour)) := by
    rintro (h | h)
    · exact hinert0 h
    · linarith
  -- The deep boundary, computed, when the diluent has oxygen.
  have hdeep : 0 < o2 → (sp / o2 + 627 / 10000 ≤ X ↔ rnd (rnd (sp / o2) + vapour) ≤ x) := by
    intro hop
    have ho' : 1 / 20 ≤ o2 := by
      rcases ho with h | h
      · linarith
      · exact h.1
    have hq : sp / o2 ≤ 60 := by rw [div_le_iff₀ hop]; linarith
    have hq0 : 0 ≤ sp / o2 := div_nonneg (by linarith) hop.le
    have rqa := abs_le.mp (e (sp / o2) (by rw [abs_of_nonneg hq0]; linarith))
    have rca := abs_le.mp (e (rnd (sp / o2) + vapour) (by rw [abs_le]; constructor <;> linarith))
    have hs2 := hsep2 hop
    constructor
    · intro h
      rw [abs_of_nonneg (by linarith)] at hs2
      linarith
    · intro h
      by_contra hlt
      push Not at hlt
      rw [abs_of_neg (by linarith)] at hs2
      linarith
  by_cases hdil : 0 < o2 ∧ sp / o2 + 627 / 10000 ≤ X
  · -- Plain diluent.
    have hd : fpLoopDrive rnd vapour sp o2 he x = (0, o2, he) := by
      unfold fpLoopDrive
      rw [ite_eq_right hcomp, ite_eq_left ⟨hdil.1, (hdeep hdil.1).mp hdil.2⟩]
    obtain ⟨hf0, hf1, hfc0, hfc⟩ : 0 ≤ realFraction helium o2 he ∧ realFraction helium o2 he ≤ 1 ∧
        0 ≤ fpFraction rnd helium o2 he ∧
        |fpFraction rnd helium o2 he - realFraction helium o2 he| ≤ 2 / 2 ^ 47 := by
      cases helium with
      | true =>
        simp only [realFraction, fpFraction, ite_true, sub_self, abs_zero]
        exact ⟨hhe, by linarith, hhe, by positivity⟩
      | false =>
        simp only [realFraction, fpFraction, Bool.false_eq_true, ite_false]
        exact ⟨by linarith, by linarith, hn0, hn⟩
    refine ⟨realFraction helium o2 he, hf0, hf1, ?_, ?_, fun Y hY hYs hYo hYd => ?_⟩
    · rw [hd]; exact hfc0
    · rw [hd]; exact hfc.trans (by norm_num)
    · rw [hd]
      simp only [sub_zero]
      have hYn : ¬ Y ≤ sp + 627 / 10000 := fun h => hox (hYo.mp h)
      refine ⟨by have : (627 : ℝ) / 10000 + 1 / 2 ^ 30 ≤ 1 / 2 := by norm_num
                 linarith, ?_⟩
      simp only [realLoopAt]
      rw [ite_eq_right hYn, ite_eq_left (hYd.mpr hdil)]
  · -- In between: the equivalent gas at the ambient less the setpoint.
    have hcomp2 : ¬ (0 < o2 ∧ rnd (rnd (sp / o2) + vapour) ≤ x) := by
      rintro ⟨hop, h⟩; exact hdil ⟨hop, (hdeep hop).mpr h⟩
    have hd : fpLoopDrive rnd vapour sp o2 he x = (sp, 0, rnd (he / inert)) := by
      unfold fpLoopDrive; rw [ite_eq_right hcomp, ite_eq_right hcomp2]
    have hheI : he ≤ inert := nearest_ge_of_representable _ _ _ hhev (by linarith)
      (hr _ (hdom _ hni))
    have hq : |he / inert| ≤ 64 := by
      rw [abs_of_nonneg (div_nonneg hhe (by linarith))]
      rw [div_le_iff₀ (by linarith)]; linarith
    have rs := e (he / inert) hq
    set share := rnd (he / inert)
    have hsv : Binary64Value share := (hr _ (hdom _ hq)).1
    have hs0' : 0 ≤ share := nearest_ge_of_representable _ _ _ binary64Value_zero
      (div_nonneg hhe (by linarith)) (hr _ (hdom _ hq))
    have hs1' : share ≤ 1 := nearest_le_of_representable _ _ _ binary64Value_one
      ((div_le_one (by linarith)).mpr hheI) (hr _ (hdom _ hq))
    have hI : 0 < 1 - o2 := by linarith
    have hshare : |share - he / (1 - o2)| ≤ 16 / 2 ^ 47 := by
      have hdiff : |he / inert - he / (1 - o2)| ≤ 15 / 2 ^ 47 := by
        rw [div_sub_div _ _ (by linarith) (ne_of_gt hI), abs_div,
          abs_of_pos (mul_pos (by linarith) hI), div_le_iff₀ (mul_pos (by linarith) hI)]
        rw [show he * (1 - o2) - inert * he = he * ((1 - o2) - inert) by ring, abs_mul,
          abs_of_nonneg hhe, abs_sub_comm]
        have h1 : he * |inert - (1 - o2)| ≤ 1 * (3 / 2 ^ 47) :=
          mul_le_mul (by linarith) hinert (abs_nonneg _) (by norm_num)
        have h2 : 1 / 5 ≤ inert * (1 - o2) := by nlinarith
        have h3 : (1 : ℝ) * (3 / 2 ^ 47) ≤ 15 / 2 ^ 47 * (1 / 5) := by norm_num
        have h4 : 15 / 2 ^ 47 * (1 / 5) ≤ 15 / 2 ^ 47 * (inert * (1 - o2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      have := abs_sub_le share (he / inert) (he / (1 - o2))
      linarith
    have hshr1 : he / (1 - o2) ≤ 1 := (div_le_one hI).mpr (by linarith)
    have hshr0 : 0 ≤ he / (1 - o2) := div_nonneg hhe hI.le
    obtain ⟨hfc0, hfc, hfr1, hfr0⟩ : 0 ≤ fpFraction rnd helium 0 share ∧
        |fpFraction rnd helium 0 share -
          (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2))| ≤ 1 / 2 ^ 42 ∧
        (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) ≤ 1 ∧
        0 ≤ (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) := by
      cases helium with
      | true =>
        simp only [fpFraction, ite_true]
        exact ⟨hs0', hshare.trans (by norm_num), hshr1, hshr0⟩
      | false =>
        simp only [fpFraction, fpNitrogenFraction, Bool.false_eq_true, ite_false, zero_add]
        rw [binary64_nearest_exact _ _ hsv (hr _ (hdom _ (by rw [abs_of_nonneg hs0']; linarith)))]
        have hn2r : (1 - o2 - he) / (1 - o2) = 1 - he / (1 - o2) := by field_simp
        rw [hn2r]
        have h1 := e (1 - share) (by rw [abs_le]; constructor <;> linarith)
        refine ⟨nearest_ge_of_representable _ _ _ binary64Value_zero (by linarith)
          (hr _ (hdom _ (by rw [abs_le]; constructor <;> linarith))), ?_, by linarith, by linarith⟩
        have := abs_sub_le (rnd (1 - share)) (1 - share) (1 - he / (1 - o2))
        rw [show 1 - share - (1 - he / (1 - o2)) = -(share - he / (1 - o2)) by ring, abs_neg] at this
        have : (1 : ℝ) / 2 ^ 47 + 16 / 2 ^ 47 ≤ 1 / 2 ^ 42 := by norm_num
        linarith
    refine ⟨_, hfr0, hfr1, ?_, ?_, fun Y hY hYs hYo hYd => ?_⟩
    · rw [hd]; exact hfc0
    · rw [hd]; exact hfc
    · rw [hd]
      have hYn : ¬ Y ≤ sp + 627 / 10000 := fun h => hox (hYo.mp h)
      have hYb : sp + 627 / 10000 + 1 / 2 ^ 30 ≤ Y := by
        rw [abs_of_nonneg (by linarith [not_le.mp hYn])] at hYs; linarith
      refine ⟨by simp only; linarith, ?_⟩
      simp only [realLoopAt]
      rw [ite_eq_right hYn, ite_eq_right (fun h => hdil (hYd.mp h))]

-- 2^-1074 and binary64Max are past Lean's default limits on literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- A transit from computed ambient pressures within `4·2^-47` of the real ones,
on a gas whose computed fraction is within `2^-42` of the real one: it returns
a binary64 value, it moves the difference between computed and real tensions by
at most the larger of it and `2^-37` plus `(W0 + 5136)/2^44 + 2^-37`, and the
real tension stays in range. -/
theorem transitAt_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour h W0 : ℝ) (helium : Bool)
    (o2 he a₁ a₂ A₁ A₂ fr t C R : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 5120)
    (ht0 : 1 / 2 ^ 40 ≤ t) (ht1 : t ≤ 2 ^ 40)
    (hfc0 : 0 ≤ fpFraction rnd helium o2 he) (hfc : |fpFraction rnd helium o2 he - fr| ≤ 1 / 2 ^ 42)
    (hfr0 : 0 ≤ fr) (hfr1 : fr ≤ 1)
    (ha₁ : |a₁ - A₁| ≤ 4 / 2 ^ 47) (ha₂ : |a₂ - A₂| ≤ 4 / 2 ^ 47)
    (hA₁ : 627 / 10000 + 1 / 2 ^ 30 ≤ A₁ ∧ A₁ ≤ 16) (hA₂ : 627 / 10000 + 1 / 2 ^ 30 ≤ A₂ ∧ A₂ ≤ 16)
    (hsteep : |A₂ - A₁| * 640 ≤ W0 * t)
    (hin₁ : fr * (A₁ - 627 / 10000) ≤ 37 / 5) (hin₂ : fr * (A₂ - 627 / 10000) ≤ 37 / 5)
    (hC : Binary64Value C) (hC0 : 0 ≤ C) (hC1 : C ≤ 15 / 2) (hR0 : 0 ≤ R) (hR1 : R ≤ 37 / 5) :
    Binary64Value (fpTransitAt rnd exp2c vapour h helium o2 he a₁ a₂ t C) ∧
      |fpTransitAt rnd exp2c vapour h helium o2 he a₁ a₂ t C -
        schreiner R (fr * (A₁ - 627 / 10000)) (fr * (A₂ - A₁) / t) (decayRate h) t| ≤
        max |C - R| (1 / 2 ^ 37) + ((W0 + 5136) / 2 ^ 44 + 1 / 2 ^ 37) ∧
      0 ≤ schreiner R (fr * (A₁ - 627 / 10000)) (fr * (A₂ - A₁) / t) (decayRate h) t ∧
      schreiner R (fr * (A₁ - 627 / 10000)) (fr * (A₂ - A₁) / t) (decayRate h) t ≤ 37 / 5 := by
  have hk : 0 < decayRate h := decayRate_positive h (by linarith)
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
  set fc := fpFraction rnd helium o2 he
  set Ar := fr * (A₁ - 627 / 10000)
  set Rr := fr * (A₂ - A₁) / t
  have hAr0 : 0 ≤ Ar := mul_nonneg hfr0 (by linarith)
  have hAr20 : 0 ≤ fr * (A₂ - 627 / 10000) := mul_nonneg hfr0 (by linarith)
  -- The starting inspired pressure.
  obtain ⟨hAc0, hAc⟩ := fpInspired_error_loose rnd hr vapour fc fr a₁ A₁ hvap hfc0 hfc hfr1 ha₁
    hA₁.1 hA₁.2
  set Ac := fpInspired rnd vapour fc a₁
  have hAc1 : Ac ≤ 15 / 2 := by
    have hin : fr * (A₁ - 627 / 10000) ≤ 37 / 5 := hin₁
    linarith [(abs_le.mp hAc).2, show (1 : ℝ) / 2 ^ 37 ≤ 1 / 10 by norm_num]
  -- The real transit stays in range.
  have hend : Ar + Rr * t = fr * (A₂ - 627 / 10000) := by
    simp only [Ar, Rr]; field_simp; ring
  have hbounds := schreiner_bounds_nonnegative_time R Ar Rr (decayRate h) t 0 (37 / 5) hk htp.le
    hR0 hR1 hAr0 hin₁ (by rw [hend]; exact hAr20) (by rw [hend]; exact hin₂)
  -- The real rate: pressure change and steepness.
  have hΔ : |A₂ - A₁| ≤ 16 - 627 / 10000 := by rw [abs_le]; constructor <;> linarith
  have hRrt : |Rr| * t = fr * |A₂ - A₁| := by
    simp only [Rr]; rw [abs_div, abs_mul, abs_of_nonneg hfr0, abs_of_pos htp]; field_simp
  have hRrt' : |Rr| * t ≤ 16 - 627 / 10000 := by
    rw [hRrt]
    calc fr * |A₂ - A₁| ≤ 1 * (16 - 627 / 10000) := mul_le_mul hfr1 hΔ (abs_nonneg _) (by norm_num)
      _ = 16 - 627 / 10000 := by ring
  have hRrh : |Rr| * h ≤ W0 := by
    have : |Rr| * t * h ≤ |A₂ - A₁| * 640 := by
      rw [hRrt]
      calc fr * |A₂ - A₁| * h ≤ 1 * |A₂ - A₁| * 640 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfr1 (abs_nonneg _)) hh1 (by linarith)
              (by positivity)
        _ = |A₂ - A₁| * 640 := by ring
    have : |Rr| * h * t ≤ W0 * t := by nlinarith
    exact le_of_mul_le_mul_right this htp
  have hmax : max |C - R| |Ac - Ar| ≤ max |C - R| (1 / 2 ^ 37) := max_le_max le_rfl hAc
  refine ⟨?_, ?_, hbounds.1, hbounds.2⟩ <;> simp only [fpTransitAt, htp, ite_true] <;>
    split_ifs with heq
  · exact (stay_close rnd exp2c hr hexp2 vapour h helium o2 he a₁ t C R Ac Ar hh0 htp.le ht1 rfl
      hAc0 hAc1 hC hC0 hC1).1
  · obtain ⟨hdiv, hexp, -⟩ := segment_decay rnd exp2c hr hexp2 t h htp.le ht1 hh0
    have hρ := fpRate_error_loose rnd hr vapour fc fr a₁ A₁ a₂ A₂ t hfc hfr0 hfr1 ha₁ ha₂
      ⟨by linarith, hA₁.2⟩ ⟨by linarith, hA₂.2⟩ hvap' ht0 ht1
    set Rc := rnd (rnd (fc * rnd (rnd (a₂ - vapour) - rnd (a₁ - vapour))) / t)
    have hinvt : 1 / t ≤ 2 ^ 40 := by
      rw [div_le_iff₀ htp]; have := mul_le_mul_of_nonneg_left ht0 (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
      norm_num at this ⊢; linarith
    have hRcd : |Rc - Rr| ≤ 8 := by
      have : |Rc - Rr| = t * |Rc - Rr| * (1 / t) := by field_simp
      rw [this]
      calc t * |Rc - Rr| * (1 / t) ≤ 1 / 2 ^ 37 * 2 ^ 40 :=
            mul_le_mul hρ hinvt (by positivity) (by positivity)
        _ = 8 := by norm_num
    have hRct : |Rc| * t ≤ 16 := by
      have : |Rc| ≤ |Rr| + |Rc - Rr| := by have := abs_sub_abs_le_abs_sub Rc Rr; linarith
      have : |Rc| * t ≤ |Rr| * t + t * |Rc - Rr| := by nlinarith
      have : (1 : ℝ) / 2 ^ 37 ≤ 627 / 10000 := by norm_num
      linarith
    have hRch : |Rc| * h ≤ W0 + 5120 := by
      have : |Rc| ≤ |Rr| + |Rc - Rr| := by have := abs_sub_abs_le_abs_sub Rc Rr; linarith
      have : |Rc - Rr| * h ≤ 8 * 640 := mul_le_mul hRcd hh1 (by linarith) (by norm_num)
      nlinarith
    have htmax : t ≤ binary64Max := by
      refine ht1.trans ?_
      unfold binary64Max
      have h1 : (2 : ℝ) ^ (40 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (40 : ℤ) = 2 ^ 40 := by norm_num
      nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
    have hd := binary64_decay_error rnd hr t h _ _ htp.le htmax hh0 hdiv hexp
    exact (fpSchreiner_error_and_value rnd hr exp2P1 C Ac Rc t h _ (W0 + 5120) (1 / 2 ^ 46)
      exp2P1_near_log_two hC0 (by linarith) hAc0 (by linarith) hh0 hh1 htp.le ht1 hRct hRch
      (by linarith) hd (by norm_num)).1
  · -- Equal computed ends: the stay path, against the real ramp.
    have hstay := (stay_close rnd exp2c hr hexp2 vapour h helium o2 he a₁ t C C Ac Ac hh0 htp.le
      ht1 rfl hAc0 hAc1 hC hC0 hC1).2
    simp only [sub_self, abs_zero, max_self, zero_add] at hstay
    have hclose := schreiner_close C R Ac Ar 0 Rr (decayRate h) t hk htp.le
    rw [schreiner_stationary] at hclose
    have hRr : t * |0 - Rr| ≤ 8 / 2 ^ 47 := by
      rw [zero_sub, abs_neg, mul_comm, hRrt]
      have : |A₂ - A₁| ≤ 8 / 2 ^ 47 := by
        have hid : A₂ - A₁ = (A₂ - a₂) + (a₁ - A₁) := by rw [heq]; ring
        rw [hid]
        have := abs_add_le (A₂ - a₂) (a₁ - A₁)
        rw [abs_sub_comm] at ha₂
        linarith
      calc fr * |A₂ - A₁| ≤ 1 * (8 / 2 ^ 47) := mul_le_mul hfr1 this (abs_nonneg _) (by norm_num)
        _ = 8 / 2 ^ 47 := by ring
    have := abs_sub_le (fpStay rnd exp2c vapour h helium o2 he a₁ t C)
      (haldane C Ac (decayRate h) t) (schreiner R Ar Rr (decayRate h) t)
    have : (1 : ℝ) / (4 * 10 ^ 12) + 8 / 2 ^ 47 ≤ (W0 + 5136) / 2 ^ 44 + 1 / 2 ^ 37 := by
      have : (0 : ℝ) ≤ (W0 + 5136) / 2 ^ 44 := by positivity
      have : (1 : ℝ) / (4 * 10 ^ 12) + 8 / 2 ^ 47 ≤ 1 / 2 ^ 37 := by norm_num
      linarith
    linarith
  · obtain ⟨hdiv, hexp, -⟩ := segment_decay rnd exp2c hr hexp2 t h htp.le ht1 hh0
    have hρ := fpRate_error_loose rnd hr vapour fc fr a₁ A₁ a₂ A₂ t hfc hfr0 hfr1 ha₁ ha₂
      ⟨by linarith, hA₁.2⟩ ⟨by linarith, hA₂.2⟩ hvap' ht0 ht1
    set Rc := rnd (rnd (fc * rnd (rnd (a₂ - vapour) - rnd (a₁ - vapour))) / t)
    have hinvt : 1 / t ≤ 2 ^ 40 := by
      rw [div_le_iff₀ htp]; have := mul_le_mul_of_nonneg_left ht0 (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
      norm_num at this ⊢; linarith
    have hRcd : |Rc - Rr| ≤ 8 := by
      have : |Rc - Rr| = t * |Rc - Rr| * (1 / t) := by field_simp
      rw [this]
      calc t * |Rc - Rr| * (1 / t) ≤ 1 / 2 ^ 37 * 2 ^ 40 :=
            mul_le_mul hρ hinvt (by positivity) (by positivity)
        _ = 8 := by norm_num
    have hRct : |Rc| * t ≤ 16 := by
      have : |Rc| ≤ |Rr| + |Rc - Rr| := by have := abs_sub_abs_le_abs_sub Rc Rr; linarith
      have : |Rc| * t ≤ |Rr| * t + t * |Rc - Rr| := by nlinarith
      have : (1 : ℝ) / 2 ^ 37 ≤ 627 / 10000 := by norm_num
      linarith
    have hRch : |Rc| * h ≤ W0 + 5120 := by
      have : |Rc| ≤ |Rr| + |Rc - Rr| := by have := abs_sub_abs_le_abs_sub Rc Rr; linarith
      have : |Rc - Rr| * h ≤ 8 * 640 := mul_le_mul hRcd hh1 (by linarith) (by norm_num)
      nlinarith
    have hstep := transit_step_close rnd hr C R Ac Ar Rc Rr t h _ _ (W0 + 5120) (1 / 2 ^ 37) hC0
      (by linarith) hAc0 (by linarith) hh0 hh1 htp.le ht1 hRct hRch (by linarith) hρ hdiv hexp
    have : (W0 + 5120 + 16) / 2 ^ 44 = (W0 + 5136) / 2 ^ 44 := by ring
    linarith

/-- A computed boundary within `3·2^-47` of a real one that both real ends of a
leg clear by `2^-30` on the same side is not strictly between the computed ends. -/
private theorem cut_not_ahead (k c a₁ a₂ A₁ A₂ : ℝ) (hk : |k - c| ≤ 3 / 2 ^ 47)
    (ha₁ : |a₁ - A₁| ≤ 2 / 2 ^ 47) (ha₂ : |a₂ - A₂| ≤ 2 / 2 ^ 47)
    (hside : (A₁ ≤ c - 1 / 2 ^ 30 ∧ A₂ ≤ c - 1 / 2 ^ 30) ∨
      (c + 1 / 2 ^ 30 ≤ A₁ ∧ c + 1 / 2 ^ 30 ≤ A₂)) :
    ¬ CutAhead k a₁ a₂ := by
  have hka := abs_le.mp hk
  have h1 := abs_le.mp ha₁
  have h2 := abs_le.mp ha₂
  have hg : (3 : ℝ) / 2 ^ 47 + 2 / 2 ^ 47 < 1 / 2 ^ 30 := by norm_num
  rintro (⟨l, r⟩ | ⟨l, r⟩) <;> rcases hside with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> linarith

/-- Both ends of a leg clear a boundary by `2^-30` on the same side. -/
private theorem same_side (c A₁ A₂ : ℝ) (h₁ : 1 / 2 ^ 30 ≤ |A₁ - c|) (h₂ : 1 / 2 ^ 30 ≤ |A₂ - c|)
    (hside : A₁ ≤ c ↔ A₂ ≤ c) :
    (A₁ ≤ c - 1 / 2 ^ 30 ∧ A₂ ≤ c - 1 / 2 ^ 30) ∨ (c + 1 / 2 ^ 30 ≤ A₁ ∧ c + 1 / 2 ^ 30 ≤ A₂) := by
  by_cases h : A₁ ≤ c
  · have h' := hside.mp h
    rw [abs_of_nonpos (by linarith)] at h₁ h₂
    exact Or.inl ⟨by linarith, by linarith⟩
  · have h' : ¬ A₂ ≤ c := fun x => h (hside.mpr x)
    push Not at h h'
    rw [abs_of_pos (by linarith)] at h₁ h₂
    exact Or.inr ⟨by linarith, by linarith⟩

-- 2^-1074 and binary64Max are past Lean's default limits on literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- A depth change on the loop whose real ends lie in one regime, each at least
`2^-30` bar from both boundaries, over at least `2^-16` bar: Rust takes it as a
single piece, and the result is a binary64 value within the larger of the
incoming difference and `2^-37`, plus `(W0 + 5138)/2^44 + 2^-37`, of the real
Schreiner update on the loop's inspired pressure; the real tension stays in
range. -/
theorem loopRamp_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour h W0 : ℝ) (helium : Bool)
    (sp o2 he a₁ a₂ A₁ A₂ t C R : ℝ)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hh0 : 1 ≤ h) (hh1 : h ≤ 640) (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192)
    (hsp0 : 1 / 10 ≤ sp) (hsp1 : sp ≤ 3) (hhe : 0 ≤ he) (hhev : Binary64Value he)
    (hsum : o2 + he ≤ 1) (ho : o2 = 0 ∨ (1 / 20 ≤ o2 ∧ o2 ≤ 1 / 2))
    (ha₁ : |a₁ - A₁| ≤ 2 / 2 ^ 47) (ha₂ : |a₂ - A₂| ≤ 2 / 2 ^ 47)
    (hA₁ : 1 / 2 ≤ A₁ ∧ A₁ ≤ 16) (hA₂ : 1 / 2 ≤ A₂ ∧ A₂ ≤ 16)
    (hsep₁ : 1 / 2 ^ 30 ≤ |A₁ - (sp + 627 / 10000)|)
    (hsep₂ : 1 / 2 ^ 30 ≤ |A₂ - (sp + 627 / 10000)|)
    (hsep₁' : 0 < o2 → 1 / 2 ^ 30 ≤ |A₁ - (sp / o2 + 627 / 10000)|)
    (hsep₂' : 0 < o2 → 1 / 2 ^ 30 ≤ |A₂ - (sp / o2 + 627 / 10000)|)
    (hside : A₁ ≤ sp + 627 / 10000 ↔ A₂ ≤ sp + 627 / 10000)
    (hside' : 0 < o2 → (A₁ ≤ sp / o2 + 627 / 10000 ↔ A₂ ≤ sp / o2 + 627 / 10000))
    (hspan : 1 / 2 ^ 16 ≤ |A₂ - A₁|) (ht0 : 1 / 2 ^ 39 ≤ t) (ht1 : t ≤ 2 ^ 39)
    (hsteep : |A₂ - A₁| * 640 ≤ W0 * t)
    (hin₁ : realLoopAt sp o2 he helium A₁ ≤ 37 / 5) (hin₂ : realLoopAt sp o2 he helium A₂ ≤ 37 / 5)
    (hC : Binary64Value C) (hC0 : 0 ≤ C) (hC1 : C ≤ 15 / 2) (hR0 : 0 ≤ R) (hR1 : R ≤ 37 / 5) :
    Binary64Value (fpLoopRamp rnd exp2c vapour h helium sp o2 he a₁ a₂ t C) ∧
      |fpLoopRamp rnd exp2c vapour h helium sp o2 he a₁ a₂ t C -
        schreiner R (realLoopAt sp o2 he helium A₁)
          ((realLoopAt sp o2 he helium A₂ - realLoopAt sp o2 he helium A₁) / t) (decayRate h) t| ≤
        max |C - R| (1 / 2 ^ 37) + ((W0 + 5138) / 2 ^ 44 + 1 / 2 ^ 37) ∧
      0 ≤ schreiner R (realLoopAt sp o2 he helium A₁)
          ((realLoopAt sp o2 he helium A₂ - realLoopAt sp o2 he helium A₁) / t) (decayRate h) t ∧
      schreiner R (realLoopAt sp o2 he helium A₁)
          ((realLoopAt sp o2 he helium A₂ - realLoopAt sp o2 he helium A₁) / t) (decayRate h) t ≤
        37 / 5 := by
  have hk : 0 < decayRate h := decayRate_positive h (by linarith)
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
  have e := fun x hx => rnd_error_64 rnd (2 ^ 60) x hr (by norm_num) hx
  have hva := abs_le.mp hvap
  have h1 := abs_le.mp ha₁
  have h2 := abs_le.mp ha₂
  have ho0 : 0 ≤ o2 := by
    rcases ho with h | h
    · rw [h]
    · linarith [h.1]
  -- The computed span: at least `2^-17`.
  have hda := e (a₂ - a₁) (by rw [abs_le]; constructor <;> linarith)
  have hsc0 : 1 / 2 ^ 17 ≤ |rnd (a₂ - a₁)| := by
    have := abs_sub_abs_le_abs_sub (A₂ - A₁) (rnd (a₂ - a₁))
    have : |(A₂ - A₁) - rnd (a₂ - a₁)| ≤ 5 / 2 ^ 47 := by
      rw [abs_sub_comm]
      have hid : rnd (a₂ - a₁) - (A₂ - A₁) = (rnd (a₂ - a₁) - (a₂ - a₁)) + ((a₂ - A₂) - (a₁ - A₁)) :=
        by ring
      rw [hid]
      have := abs_add_le (rnd (a₂ - a₁) - (a₂ - a₁)) ((a₂ - A₂) - (a₁ - A₁))
      have := abs_sub (a₂ - A₂) (a₁ - A₁)
      linarith
    have : (1 : ℝ) / 2 ^ 17 + 5 / 2 ^ 47 ≤ 1 / 2 ^ 16 := by norm_num
    linarith
  have hsc1 : |rnd (a₂ - a₁)| ≤ 32 := by
    have := abs_le.mp hda
    rw [abs_le]; constructor <;> linarith
  have hpos : 0 < |rnd (a₂ - a₁)| := lt_of_lt_of_le (by positivity) hsc0
  -- The computed boundaries, and the real ends on one side of each.
  have hc1 := abs_le.mp (e (sp + vapour) (by rw [abs_le]; constructor <;> linarith))
  have hk1 : |rnd (sp + vapour) - (sp + 627 / 10000)| ≤ 3 / 2 ^ 47 := by
    rw [abs_le]; constructor <;> linarith [show (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 by norm_num]
  have hS1 := same_side _ _ _ hsep₁ hsep₂ hside
  have hdeep : 0 < o2 →
      |rnd (rnd (sp / o2) + vapour) - (sp / o2 + 627 / 10000)| ≤ 3 / 2 ^ 47 ∧
      ((A₁ ≤ sp / o2 + 627 / 10000 - 1 / 2 ^ 30 ∧ A₂ ≤ sp / o2 + 627 / 10000 - 1 / 2 ^ 30) ∨
        (sp / o2 + 627 / 10000 + 1 / 2 ^ 30 ≤ A₁ ∧ sp / o2 + 627 / 10000 + 1 / 2 ^ 30 ≤ A₂)) := by
    intro hop
    have ho' : 1 / 20 ≤ o2 := by
      rcases ho with h | h
      · linarith
      · exact h.1
    have hq : sp / o2 ≤ 60 := by rw [div_le_iff₀ hop]; linarith
    have hq0 : 0 ≤ sp / o2 := div_nonneg (by linarith) hop.le
    have rqa := abs_le.mp (e (sp / o2) (by rw [abs_of_nonneg hq0]; linarith))
    have rca := abs_le.mp (e (rnd (sp / o2) + vapour) (by rw [abs_le]; constructor <;> linarith))
    refine ⟨?_, same_side _ _ _ (hsep₁' hop) (hsep₂' hop) (hside' hop)⟩
    rw [abs_le]; constructor <;> linarith [show (1 : ℝ) / 2 ^ 56 ≤ 1 / 2 ^ 47 by norm_num]
  -- No computed boundary lies strictly inside the leg: it is a single piece.
  have hskip : ∀ cut ∈ fpLoopCuts rnd vapour sp o2 a₁ a₂, ¬ CutAhead cut a₁ a₂ := by
    intro cut hc
    have hmem : cut = rnd (sp + vapour) ∨ (0 < o2 ∧ cut = rnd (rnd (sp / o2) + vapour)) := by
      simp only [fpLoopCuts] at hc
      by_cases hop : 0 < o2 <;> by_cases hlt : a₁ < a₂ <;>
        simp only [hop, hlt, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false, List.nil_append] at hc <;> tauto
    rcases hmem with rfl | ⟨hop, rfl⟩
    · exact cut_not_ahead _ _ _ _ _ _ hk1 ha₁ ha₂ hS1
    · exact cut_not_ahead _ _ _ _ _ _ (hdeep hop).1 ha₁ ha₂ (hdeep hop).2
  have hfold : ∀ (l : List ℝ) (f : ℝ × ℝ → ℝ → ℝ × ℝ),
      (∀ c ∈ l, f (a₁, C) c = (a₁, C)) → l.foldl f (a₁, C) = (a₁, C) := by
    intro l f hl
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.foldl_cons, hl c List.mem_cons_self]
      exact ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
  set pace := rnd (t / |rnd (a₂ - a₁)|)
  have hone : fpLoopRamp rnd exp2c vapour h helium sp o2 he a₁ a₂ t C =
      fpLoopPiece rnd exp2c vapour h helium sp o2 he pace a₁ a₂ C := by
    unfold fpLoopRamp
    rw [ite_eq_left hpos]
    dsimp only
    rw [hfold]
    intro c hc
    exact ite_eq_right (hskip c hc)
  rw [hone]
  -- The midpoint, and the regime there.
  set M := (A₁ + A₂) / 2 with hMdef
  have r1 := e (a₁ / 2) (by rw [abs_le]; constructor <;> linarith)
  have r2 := e (a₂ / 2) (by rw [abs_le]; constructor <;> linarith)
  have r3 := e (rnd (a₁ / 2) + rnd (a₂ / 2)) (by
    have := abs_le.mp r1; have := abs_le.mp r2; rw [abs_le]; constructor <;> linarith)
  set m := rnd (rnd (a₁ / 2) + rnd (a₂ / 2))
  have hm : |m - M| ≤ 8 / 2 ^ 47 := by
    have := abs_le.mp r1; have := abs_le.mp r2; have := abs_le.mp r3
    rw [abs_le, hMdef]; constructor <;> linarith
  have hMs : 1 / 2 ^ 30 ≤ |M - (sp + 627 / 10000)| := by
    rw [hMdef]
    rcases hS1 with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hMs' : 0 < o2 → 1 / 2 ^ 30 ≤ |M - (sp / o2 + 627 / 10000)| := by
    intro hop
    rw [hMdef]
    rcases (hdeep hop).2 with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨fr, hfr0, hfr1, hfc0, hfc, hY⟩ :=
    loop_drive_at rnd hr vapour helium sp o2 he m M hvap hsp0 hsp1 hhe hhev hsum ho hm hMs hMs'
  -- Each end is in the midpoint's regime.
  have hreg : ∀ Y, (Y = A₁ ∨ Y = A₂) →
      (Y ≤ sp + 627 / 10000 ↔ M ≤ sp + 627 / 10000) ∧
        ((0 < o2 ∧ sp / o2 + 627 / 10000 ≤ Y) ↔ (0 < o2 ∧ sp / o2 + 627 / 10000 ≤ M)) := by
    intro Y hY
    rw [hMdef]
    constructor
    · rcases hS1 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases hY with rfl | rfl <;>
        constructor <;> intro <;> linarith
    · by_cases hop : 0 < o2
      · rcases (hdeep hop).2 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases hY with rfl | rfl <;>
          constructor <;> rintro ⟨-, h⟩ <;> exact ⟨hop, by linarith⟩
      · constructor <;> rintro ⟨h, -⟩ <;> exact absurd h hop
  obtain ⟨hA1s, hR1eq⟩ := hY A₁ hA₁.1 hsep₁ (hreg A₁ (Or.inl rfl)).1 (hreg A₁ (Or.inl rfl)).2
  obtain ⟨hA2s, hR2eq⟩ := hY A₂ hA₂.1 hsep₂ (hreg A₂ (Or.inr rfl)).1 (hreg A₂ (Or.inr rfl)).2
  set g := fpLoopDrive rnd vapour sp o2 he m
  have hs : 0 ≤ g.1 ∧ g.1 ≤ 3 := by
    simp only [g, fpLoopDrive]
    split_ifs <;> constructor <;> linarith
  -- The shifted ends, computed.
  have hb1 : |rnd (a₁ - g.1) - (A₁ - g.1)| ≤ 4 / 2 ^ 47 := by
    have := e (a₁ - g.1) (by rw [abs_le]; constructor <;> linarith)
    have := abs_sub_le (rnd (a₁ - g.1)) (a₁ - g.1) (A₁ - g.1)
    rw [show a₁ - g.1 - (A₁ - g.1) = a₁ - A₁ by ring] at this
    linarith
  have hb2 : |rnd (a₂ - g.1) - (A₂ - g.1)| ≤ 4 / 2 ^ 47 := by
    have := e (a₂ - g.1) (by rw [abs_le]; constructor <;> linarith)
    have := abs_sub_le (rnd (a₂ - g.1)) (a₂ - g.1) (A₂ - g.1)
    rw [show a₂ - g.1 - (A₂ - g.1) = a₂ - A₂ by ring] at this
    linarith
  -- The duration, computed through the pace.
  have hdur := loop_duration_close rnd hr |rnd (a₂ - a₁)| t hsc0 hsc1 ht0 ht1
  set t' := rnd (|rnd (a₂ - a₁)| * pace)
  have hda' := abs_le.mp hdur
  have ht50 : t / 2 ^ 50 ≤ t / 2 := div_le_div_of_nonneg_left htp.le (by norm_num) (by norm_num)
  have ht'0 : 1 / 2 ^ 40 ≤ t' := by linarith
  have ht'1 : t' ≤ 2 ^ 40 := by linarith
  have hsteep' : |A₂ - g.1 - (A₁ - g.1)| * 640 ≤ (W0 + 1) * t' := by
    rw [show A₂ - g.1 - (A₁ - g.1) = A₂ - A₁ by ring]
    have : W0 * (t / 2 ^ 50) ≤ t / 2 := by
      have : W0 * (t / 2 ^ 50) ≤ 2 ^ 20 * (t / 2 ^ 50) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have : (2 : ℝ) ^ 20 * (t / 2 ^ 50) ≤ t / 2 := by
        rw [show (2 : ℝ) ^ 20 * (t / 2 ^ 50) = t / 2 ^ 30 by ring]
        exact div_le_div_of_nonneg_left htp.le (by norm_num) (by norm_num)
      linarith
    have : W0 * t ≤ W0 * t' + W0 * (t / 2 ^ 50) := by
      have := mul_le_mul_of_nonneg_left (show t ≤ t' + t / 2 ^ 50 by linarith) hW0
      linarith
    nlinarith
  have hin₁' : fr * (A₁ - g.1 - 627 / 10000) ≤ 37 / 5 := hR1eq ▸ hin₁
  have hin₂' : fr * (A₂ - g.1 - 627 / 10000) ≤ 37 / 5 := hR2eq ▸ hin₂
  obtain ⟨hv, hb, -, -⟩ := transitAt_close rnd exp2c hr hexp2 vapour h (W0 + 1) helium g.2.1 g.2.2
    (rnd (a₁ - g.1)) (rnd (a₂ - g.1)) (A₁ - g.1) (A₂ - g.1) fr t' C R hvap hvap' hh0 hh1
    (by linarith) (by linarith) ht'0 ht'1 hfc0 hfc hfr0 hfr1 hb1 hb2 ⟨hA1s, by linarith⟩
    ⟨hA2s, by linarith⟩ hsteep' hin₁' hin₂' hC hC0 hC1 hR0 hR1
  -- The real update over the computed duration, against the real duration.
  have hdδ : |t' - t| ≤ 1 / 2 ^ 50 * t := by rw [show 1 / 2 ^ 50 * t = t / 2 ^ 50 by ring]; exact hdur
  have hdc := schreiner_duration_close R (fr * (A₁ - g.1 - 627 / 10000))
    (fr * (A₂ - g.1 - (A₁ - g.1))) (decayRate h) t t' (1 / 2 ^ 50) hk htp (by positivity)
    (by norm_num) hdδ
  have hAr0 : 0 ≤ fr * (A₁ - g.1 - 627 / 10000) := mul_nonneg hfr0 (by linarith)
  have hAr20 : 0 ≤ fr * (A₂ - g.1 - 627 / 10000) := mul_nonneg hfr0 (by linarith)
  have hAR : |fr * (A₁ - g.1 - 627 / 10000) - R| ≤ 37 / 5 := by
    rw [abs_le]; constructor <;> linarith
  have hΔ : |fr * (A₂ - g.1 - (A₁ - g.1))| ≤ 16 := by
    rw [abs_mul, abs_of_nonneg hfr0, show A₂ - g.1 - (A₁ - g.1) = A₂ - A₁ by ring]
    have : |A₂ - A₁| ≤ 16 := by rw [abs_le]; constructor <;> linarith
    calc fr * |A₂ - A₁| ≤ 1 * 16 := mul_le_mul hfr1 this (abs_nonneg _) (by norm_num)
      _ = 16 := by ring
  have hdc' : (2 * |fr * (A₁ - g.1 - 627 / 10000) - R| + 3 * |fr * (A₂ - g.1 - (A₁ - g.1))|) *
      (1 / 2 ^ 50) ≤ 1 / 2 ^ 44 := by
    have : 2 * |fr * (A₁ - g.1 - 627 / 10000) - R| + 3 * |fr * (A₂ - g.1 - (A₁ - g.1))| ≤ 64 := by
      linarith
    calc _ ≤ 64 * (1 / 2 ^ 50) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 / 2 ^ 44 := by norm_num
  -- The real target, in the same terms.
  have hreal : schreiner R (realLoopAt sp o2 he helium A₁)
      ((realLoopAt sp o2 he helium A₂ - realLoopAt sp o2 he helium A₁) / t) (decayRate h) t =
      schreiner R (fr * (A₁ - g.1 - 627 / 10000)) (fr * (A₂ - g.1 - (A₁ - g.1)) / t)
        (decayRate h) t := by
    rw [hR1eq, hR2eq]; congr 2; ring
  rw [hreal]
  have hend : fr * (A₁ - g.1 - 627 / 10000) + fr * (A₂ - g.1 - (A₁ - g.1)) / t * t =
      fr * (A₂ - g.1 - 627 / 10000) := by field_simp; ring
  have hbounds := schreiner_bounds_nonnegative_time R _ _ (decayRate h) t 0 (37 / 5) hk htp.le
    hR0 hR1 hAr0 hin₁' (by rw [hend]; exact hAr20) (by rw [hend]; exact hin₂')
  refine ⟨hv, ?_, hbounds.1, hbounds.2⟩
  have := abs_sub_le (fpTransitAt rnd exp2c vapour h helium g.2.1 g.2.2 (rnd (a₁ - g.1))
    (rnd (a₂ - g.1)) t' C)
    (schreiner R (fr * (A₁ - g.1 - 627 / 10000)) (fr * (A₂ - g.1 - (A₁ - g.1)) / t')
      (decayRate h) t')
    (schreiner R (fr * (A₁ - g.1 - 627 / 10000)) (fr * (A₂ - g.1 - (A₁ - g.1)) / t)
      (decayRate h) t)
  have : (W0 + 1 + 5136) / 2 ^ 44 + 1 / 2 ^ 44 = (W0 + 5138) / 2 ^ 44 := by ring
  show |fpLoopPiece rnd exp2c vapour h helium sp o2 he pace a₁ a₂ C - _| ≤ _
  simp only [fpLoopPiece]
  linarith

-- 2^-1074 and binary64Max are past Lean's default limits on literal powers.
set_option exponentiation.threshold 1100 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- One segment, either kind: the computed result is a binary64 value, it moves
the difference between computed and real tensions by at most the larger of it
and `2^-41` plus the segment's budget, and the real tension stays in range. -/
theorem step_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour surface mpb h W0 : ℝ) (helium : Bool) (s : Segment)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hvapv : Binary64Value vapour)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2) (hh0 : 1 ≤ h) (hh1 : h ≤ 640)
    (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192) (hok : SegmentOK surface mpb W0 s)
    (C R : ℝ) (hC : Binary64Value C) (hC0 : 0 ≤ C) (hC1 : C ≤ 15 / 2)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 37 / 5) :
    Binary64Value (fpStep rnd exp2c vapour surface mpb h helium s C) ∧
      |fpStep rnd exp2c vapour surface mpb h helium s C - realStep surface mpb h helium s R| ≤
        max |C - R| (1 / 2 ^ 41) + segmentBudget W0 s ∧
      0 ≤ realStep surface mpb h helium s R ∧ realStep surface mpb h helium s R ≤ 37 / 5 := by
  have hk : 0 < decayRate h := decayRate_positive h (by linarith)
  have hmax : ∀ x y : ℝ, y ≤ 1 / 2 ^ 41 → max |C - R| y ≤ max |C - R| (1 / 2 ^ 41) :=
    fun x y hy => max_le_max le_rfl hy
  cases s with
  | stay d o2 he t =>
    obtain ⟨hd0, hd1, ho, hhe, hsum, ht0, ht1, hins⟩ := hok
    obtain ⟨-, -, -, -, -, hAr0, hAc0, hAc⟩ :=
      segment_inspired rnd hr vapour surface mpb helium o2 he d hvap hs0 hs1 hd0 hd1 ho hhe hsum
    set Ar := realInspired surface mpb helium o2 he d
    set Ac := fpInspired rnd vapour (fpFraction rnd helium o2 he) (fpAmbient rnd surface d mpb)
    have hAr1 := hins helium
    have hAc1 : Ac ≤ 15 / 2 := by linarith [(abs_le.mp hAc).2, show (1 : ℝ) / 2 ^ 41 ≤ 1 / 10 by norm_num]
    obtain ⟨hv, hb⟩ := stay_close rnd exp2c hr hexp2 vapour h helium o2 he
      (fpAmbient rnd surface d mpb) t C R Ac Ar hh0 ht0 ht1 rfl hAc0 hAc1 hC hC0 hC1
    have hcont := haldane_containment R Ar (decayRate h) t hk.le ht0
    refine ⟨hv, ?_, le_trans (le_min hR0 hAr0) hcont.1, le_trans hcont.2 (max_le hR1 hAr1)⟩
    simp only [segmentBudget]
    have := hmax |C - R| |Ac - Ar| hAc
    exact hb.trans (by linarith)
  | move d₁ d₂ o2 he t =>
    obtain ⟨hd10, hd11, hd20, hd21, ho, hhe, hsum, ht0, ht1, hins, hsteep⟩ := hok
    have htp : 0 < t := lt_of_lt_of_le (by positivity) ht0
    obtain ⟨hfr0, hfr1, hfc0, hfc, ha1, hAr0, hAc0, hAc⟩ :=
      segment_inspired rnd hr vapour surface mpb helium o2 he d₁ hvap hs0 hs1 hd10 hd11 ho hhe hsum
    obtain ⟨-, -, -, -, ha2, hAr20, -, -⟩ :=
      segment_inspired rnd hr vapour surface mpb helium o2 he d₂ hvap hs0 hs1 hd20 hd21 ho hhe hsum
    set Ar := realInspired surface mpb helium o2 he d₁
    set Ac := fpInspired rnd vapour (fpFraction rnd helium o2 he) (fpAmbient rnd surface d₁ mpb)
    set fr := realFraction helium o2 he
    set fc := fpFraction rnd helium o2 he
    set a₁ := fpAmbient rnd surface d₁ mpb
    set a₂ := fpAmbient rnd surface d₂ mpb
    set A₁ := realAmbient surface mpb d₁
    set A₂ := realAmbient surface mpb d₂
    set Rr := fr * (A₂ - A₁) / t
    have hAr1 := (hins helium).1
    have hAr21 := (hins helium).2
    have hAc1 : Ac ≤ 15 / 2 := by linarith [(abs_le.mp hAc).2, show (1 : ℝ) / 2 ^ 41 ≤ 1 / 10 by norm_num]
    -- The real transit ends at the real inspired pressure of the end depth.
    have hend : Ar + Rr * t = realInspired surface mpb helium o2 he d₂ := by
      simp only [Ar, Rr, realInspired, A₁, A₂]; field_simp; ring
    have hbounds := schreiner_bounds_nonnegative_time R Ar Rr (decayRate h) t 0 (37 / 5) hk htp.le
      hR0 hR1 hAr0 hAr1 (by rw [hend]; exact hAr20) (by rw [hend]; exact hAr21)
    have hreal : realStep surface mpb h helium (.move d₁ d₂ o2 he t) R =
        schreiner R Ar Rr (decayRate h) t := rfl
    rw [hreal]
    -- The real rate: its pressure change and steepness.
    have hA1r : 1 / 2 ≤ A₁ ∧ A₁ ≤ 16 := by simp only [A₁, realAmbient]; constructor <;> linarith
    have hA2r : 1 / 2 ≤ A₂ ∧ A₂ ≤ 16 := by simp only [A₂, realAmbient]; constructor <;> linarith
    have hΔ : |A₂ - A₁| ≤ 14 := by
      simp only [A₁, A₂, realAmbient]; rw [abs_le]; constructor <;> linarith
    have hRrt : |Rr| * t = fr * |A₂ - A₁| := by
      simp only [Rr]; rw [abs_div, abs_mul, abs_of_nonneg hfr0, abs_of_pos htp]; field_simp
    have hRrt' : |Rr| * t ≤ 14 := by
      rw [hRrt]; calc fr * |A₂ - A₁| ≤ 1 * 14 := mul_le_mul hfr1 hΔ (abs_nonneg _) (by norm_num)
        _ = 14 := by norm_num
    have hRrh : |Rr| * h ≤ W0 := by
      have : |Rr| * t * h ≤ |A₂ - A₁| * 640 := by
        rw [hRrt]
        calc fr * |A₂ - A₁| * h ≤ 1 * |A₂ - A₁| * 640 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hfr1 (abs_nonneg _)) hh1 (by linarith)
                (by positivity)
          _ = |A₂ - A₁| * 640 := by ring
      have : |Rr| * h * t ≤ W0 * t := by nlinarith
      exact le_of_mul_le_mul_right this htp
    -- The computed rate.
    set Rc := rnd (rnd (fc * rnd (rnd (a₂ - vapour) - rnd (a₁ - vapour))) / t)
    have hρ : t * |Rc - Rr| ≤ 1 / 2 ^ 40 :=
      fpRate_error rnd hr vapour fc fr a₁ A₁ a₂ A₂ t hfc hfr0 hfr1 ha1 ha2 hA1r hA2r hvap' ht0 ht1
    have hinvt : 1 / t ≤ 2 ^ 40 := by
      rw [div_le_iff₀ htp]; have := mul_le_mul_of_nonneg_left ht0 (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
      norm_num at this ⊢; linarith
    have hRcd : |Rc - Rr| ≤ 1 := by
      have : |Rc - Rr| = t * |Rc - Rr| * (1 / t) := by field_simp
      rw [this]
      calc t * |Rc - Rr| * (1 / t) ≤ 1 / 2 ^ 40 * 2 ^ 40 :=
            mul_le_mul hρ hinvt (by positivity) (by positivity)
        _ = 1 := by norm_num
    have hRct : |Rc| * t ≤ 16 := by
      have : |Rc| ≤ |Rr| + |Rc - Rr| := by
        have := abs_sub_abs_le_abs_sub Rc Rr; linarith
      have : |Rc| * t ≤ |Rr| * t + t * |Rc - Rr| := by nlinarith
      have : (1 : ℝ) / 2 ^ 40 ≤ 1 := by norm_num
      linarith
    have hRch : |Rc| * h ≤ W0 + 640 := by
      have : |Rc| ≤ |Rr| + |Rc - Rr| := by
        have := abs_sub_abs_le_abs_sub Rc Rr; linarith
      have : |Rc - Rr| * h ≤ 1 * 640 := mul_le_mul hRcd hh1 (by linarith) (by norm_num)
      nlinarith
    have hCb : C ≤ 16 := by linarith
    have hAcb : Ac ≤ 16 := by linarith
    refine ⟨?_, ?_, hbounds.1, hbounds.2⟩ <;> simp only [fpStep, htp, ite_true] <;>
      split_ifs with heq
    · -- Equal computed ends: the stay path.
      exact (stay_close rnd exp2c hr hexp2 vapour h helium o2 he a₁ t C R Ac Ar hh0 htp.le ht1 rfl
        hAc0 hAc1 hC hC0 hC1).1
    · obtain ⟨hdiv, hexp, -⟩ := segment_decay rnd exp2c hr hexp2 t h htp.le ht1 hh0
      have htmax : t ≤ binary64Max := by
        refine ht1.trans ?_
        unfold binary64Max
        have h1 : (2 : ℝ) ^ (40 : ℤ) ≤ 2 ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h2 : (2 : ℝ) ^ (40 : ℤ) = 2 ^ 40 := by norm_num
        nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ)]
      have hd := binary64_decay_error rnd hr t h _ _ htp.le htmax hh0 hdiv hexp
      exact (fpSchreiner_error_and_value rnd hr exp2P1 C Ac Rc t h _ (W0 + 640) (1 / 2 ^ 46)
        exp2P1_near_log_two hC0 hCb hAc0 hAcb hh0 hh1 htp.le ht1 hRct hRch (by linarith) hd
        (by norm_num)).1
    · -- Equal computed ends: the stay path, against the real ramp.
      have hstay := (stay_close rnd exp2c hr hexp2 vapour h helium o2 he a₁ t C C Ac Ac hh0 htp.le
        ht1 rfl hAc0 hAc1 hC hC0 hC1).2
      simp only [sub_self, abs_zero, max_self, zero_add] at hstay
      have hclose := schreiner_close C R Ac Ar 0 Rr (decayRate h) t hk htp.le
      rw [schreiner_stationary] at hclose
      -- The real ramp's whole pressure change is within `4·2^-47`.
      have hRr : t * |0 - Rr| ≤ 4 / 2 ^ 47 := by
        rw [zero_sub, abs_neg, mul_comm, hRrt]
        have : |A₂ - A₁| ≤ 4 / 2 ^ 47 := by
          have h12 : a₁ = a₂ := heq
          have hid : A₂ - A₁ = (A₂ - a₂) + (a₁ - A₁) := by rw [h12]; ring
          rw [hid]
          have := abs_add_le (A₂ - a₂) (a₁ - A₁)
          rw [abs_sub_comm] at ha2
          linarith
        calc fr * |A₂ - A₁| ≤ 1 * (4 / 2 ^ 47) := mul_le_mul hfr1 this (abs_nonneg _) (by norm_num)
          _ = 4 / 2 ^ 47 := by ring
      have := abs_sub_le (fpStay rnd exp2c vapour h helium o2 he a₁ t C)
        (haldane C Ac (decayRate h) t) (schreiner R Ar Rr (decayRate h) t)
      have := hmax |C - R| |Ac - Ar| hAc
      simp only [segmentBudget]
      have : (1 : ℝ) / (4 * 10 ^ 12) + 4 / 2 ^ 47 ≤ (W0 + 656) / 2 ^ 44 + 1 / 2 ^ 40 := by
        have : (0 : ℝ) ≤ (W0 + 656) / 2 ^ 44 := by positivity
        have : (1 : ℝ) / (4 * 10 ^ 12) + 4 / 2 ^ 47 ≤ 1 / 2 ^ 40 := by norm_num
        linarith
      linarith
    · obtain ⟨hdiv, hexp, -⟩ := segment_decay rnd exp2c hr hexp2 t h htp.le ht1 hh0
      have hstep := transit_step_close rnd hr C R Ac Ar Rc Rr t h _ _ (W0 + 640) (1 / 2 ^ 40) hC0 hCb
        hAc0 hAcb hh0 hh1 htp.le ht1 hRct hRch (by linarith) hρ hdiv hexp
      have := hmax |C - R| |Ac - Ar| hAc
      simp only [segmentBudget]
      have : (W0 + 640 + 16) / 2 ^ 44 = (W0 + 656) / 2 ^ 44 := by ring
      linarith
  | loopStay d sp o2 he t =>
    obtain ⟨hloop, ht0, ht1, hins⟩ := hok
    obtain ⟨o2', he', a', heq, hAc0, hAr0, hAc⟩ :=
      loop_inspired_close rnd hr vapour surface mpb helium sp o2 he d hvap hvapv hs0 hs1 hloop
    set Ac := fpInspired rnd vapour (fpFraction rnd helium o2' he') a'
    set Ar := realLoopInspired surface mpb sp helium o2 he d
    have hAr1 := hins helium
    have hAc1 : Ac ≤ 15 / 2 := by
      linarith [(abs_le.mp hAc).2, show (1 : ℝ) / 2 ^ 37 ≤ 1 / 10 by norm_num]
    have hfp : fpStep rnd exp2c vapour surface mpb h helium (.loopStay d sp o2 he t) C =
        fpStay rnd exp2c vapour h helium o2' he' a' t C := heq exp2c h t C
    obtain ⟨hv, hb⟩ := stay_close rnd exp2c hr hexp2 vapour h helium o2' he' a' t C R Ac Ar hh0 ht0
      ht1 rfl hAc0 hAc1 hC hC0 hC1
    have hcont := haldane_containment R Ar (decayRate h) t hk.le ht0
    refine ⟨hfp ▸ hv, ?_, le_trans (le_min hR0 hAr0) hcont.1, le_trans hcont.2 (max_le hR1 hAr1)⟩
    rw [hfp]
    simp only [segmentBudget]
    have hm : max |C - R| |Ac - Ar| ≤ max |C - R| (1 / 2 ^ 41) + 1 / 2 ^ 37 := by
      have h1 : |C - R| ≤ max |C - R| (1 / 2 ^ 41) := le_max_left _ _
      have h2 : (0 : ℝ) ≤ max |C - R| (1 / 2 ^ 41) := le_trans (abs_nonneg _) h1
      exact max_le (by linarith) (by linarith)
    exact hb.trans (by linarith)
  | loopMove d₁ d₂ sp o2 he t =>
    obtain ⟨⟨hd10, hd11, hsp0, hsp1, hhe, hhev, hsum, ho⟩, ⟨hd20, hd21, -⟩, ⟨hsep₁, hsep₁'⟩,
      ⟨hsep₂, hsep₂'⟩, hside, hside', hspan, ht0, ht1, hsteep, hins⟩ := hok
    have ha₁ := fpAmbient_error rnd hr surface d₁ mpb hs0 hs1 hd10 hd11
    have ha₂ := fpAmbient_error rnd hr surface d₂ mpb hs0 hs1 hd20 hd21
    have hin₁ := (hins helium).1
    have hin₂ := (hins helium).2
    rw [realLoopInspired_eq] at hin₁ hin₂
    obtain ⟨hv, hb, hR'0, hR'1⟩ := loopRamp_close rnd exp2c hr hexp2 vapour h W0 helium sp o2 he
      (fpAmbient rnd surface d₁ mpb) (fpAmbient rnd surface d₂ mpb) (realAmbient surface mpb d₁)
      (realAmbient surface mpb d₂) t C R hvap hvap' hh0 hh1 hW0 hW1 hsp0 hsp1 hhe hhev hsum ho
      ha₁ ha₂ (by unfold realAmbient; constructor <;> linarith)
      (by unfold realAmbient; constructor <;> linarith) hsep₁ hsep₂ hsep₁' hsep₂' hside hside'
      hspan ht0 ht1 hsteep hin₁ hin₂ hC hC0 hC1 hR0 hR1
    simp only [fpStep, realStep, realLoopInspired_eq, segmentBudget]
    refine ⟨hv, ?_, hR'0, hR'1⟩
    have hm : max |C - R| (1 / 2 ^ 37) ≤ max |C - R| (1 / 2 ^ 41) + 1 / 2 ^ 37 := by
      have h1 : |C - R| ≤ max |C - R| (1 / 2 ^ 41) := le_max_left _ _
      have h2 : (0 : ℝ) ≤ max |C - R| (1 / 2 ^ 41) := le_trans (abs_nonneg _) h1
      exact max_le (by linarith) (by linarith)
    have : (W0 + 5138) / 2 ^ 44 + 2 / 2 ^ 37 = (W0 + 5138) / 2 ^ 44 + 1 / 2 ^ 37 + 1 / 2 ^ 37 := by
      ring
    linarith

/-- A whole run, for one gas: the computed tension is a binary64 value in
`[0, 7.5]` (nonnegative because the model accepted every update), within
`e + Σ budget` of the real one, and the real one stays in `[0, 7.4]`. -/
theorem run_close (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c) (vapour surface mpb h W0 : ℝ) (helium : Bool)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hvapv : Binary64Value vapour)
    (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2) (hh0 : 1 ≤ h) (hh1 : h ≤ 640)
    (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192) :
    ∀ (segs : List Segment) (C R e : ℝ), (∀ s ∈ segs, SegmentOK surface mpb W0 s) →
      Binary64Value C → 0 ≤ R → R ≤ 37 / 5 → |C - R| ≤ e → 1 / 2 ^ 41 ≤ e →
      e + (segs.map (segmentBudget W0)).sum ≤ 1 / 20 →
      AcceptedRun (fpStep rnd exp2c vapour surface mpb h helium) segs C →
      Binary64Value (runDive (fpStep rnd exp2c vapour surface mpb h helium) segs C) ∧
      |runDive (fpStep rnd exp2c vapour surface mpb h helium) segs C -
        runDive (realStep surface mpb h helium) segs R| ≤ e + (segs.map (segmentBudget W0)).sum ∧
      0 ≤ runDive (fpStep rnd exp2c vapour surface mpb h helium) segs C ∧
      runDive (fpStep rnd exp2c vapour surface mpb h helium) segs C ≤ 15 / 2 ∧
      0 ≤ runDive (realStep surface mpb h helium) segs R ∧
      runDive (realStep surface mpb h helium) segs R ≤ 37 / 5 := by
  intro segs
  induction segs with
  | nil =>
    intro C R e _ hC hR0 hR1 hCR _ hsum hacc
    simp only [runDive, List.map_nil, List.sum_nil, add_zero] at hsum ⊢
    have := (abs_le.mp hCR).2
    exact ⟨hC, hCR, hacc, by linarith, hR0, hR1⟩
  | cons s rest ih =>
    intro C R e hok hC hR0 hR1 hCR he hsum hacc
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    obtain ⟨hC0, hacc'⟩ := hacc
    have hrest0 : 0 ≤ (rest.map (segmentBudget W0)).sum :=
      List.sum_nonneg (fun x hx => by
        obtain ⟨s', -, rfl⟩ := List.mem_map.mp hx
        exact segmentBudget_nonneg W0 hW0 s')
    have hb0 := segmentBudget_nonneg W0 hW0 s
    have hC1 : C ≤ 15 / 2 := by have := (abs_le.mp hCR).2; linarith
    obtain ⟨hv, hstep, hR'0, hR'1⟩ := step_close rnd exp2c hr hexp2 vapour surface mpb h W0 helium s
      hvap hvap' hvapv hs0 hs1 hh0 hh1 hW0 hW1 (hok s (List.mem_cons_self ..)) C R hC hC0 hC1 hR0 hR1
    have hmax : max |C - R| (1 / 2 ^ 41) ≤ e := max_le hCR he
    have := ih (fpStep rnd exp2c vapour surface mpb h helium s C)
      (realStep surface mpb h helium s R) (e + segmentBudget W0 s)
      (fun s' hs' => hok s' (List.mem_cons_of_mem _ hs')) hv hR'0 hR'1 (by linarith) (by linarith)
      (by linarith) hacc'
    simp only [runDive]
    refine ⟨this.1, ?_, this.2.2⟩
    linarith [this.2.1]

/-- A dive given as a list of stays and moves, run on both inert gases of one
compartment from its stored tensions, then a ceiling, all in binary64: at the
ceiling the model reports, and at every deeper pressure up to 16 bar, the real
model on the real tensions falls short of its allowance by at most
`2^-30 + 4900 δ` bar, for `δ = 2^-41 + Σ budget`. The GF reference is the one
the model refreshes in f64. -/
theorem fpDive_model_ceiling (rnd exp2c : ℝ → ℝ) (hr : RoundsNearestOn rnd (2 ^ 60))
    (hexp2 : Exp2Certified rnd exp2c)
    (vapour surface mpb low high aN aHe bN bHe hN hHe W0 n0 he0 : ℝ) (segs : List Segment)
    (hvap : |vapour - 627 / 10000| ≤ 1 / 2 ^ 56) (hvap' : 0 ≤ vapour ∧ vapour ≤ 1 / 10)
    (hvapv : Binary64Value vapour)
    (hs : Binary64Value surface) (hs0 : 1 / 2 ≤ surface) (hs1 : surface ≤ 2)
    (hl0 : 0 ≤ low) (hlh : low ≤ high) (hh1 : high ≤ 1)
    (haN : 1 / 5 ≤ aN ∧ aN ≤ 9 / 5) (haHe : 1 / 5 ≤ aHe ∧ aHe ≤ 9 / 5)
    (hbN : 21 / 50 ≤ bN ∧ bN ≤ 49 / 50) (hbHe : 21 / 50 ≤ bHe ∧ bHe ≤ 49 / 50)
    (hhN : 1 ≤ hN ∧ hN ≤ 640) (hhHe : 1 ≤ hHe ∧ hHe ≤ 640)
    (hW0 : 0 ≤ W0) (hW1 : W0 ≤ 2 ^ 20 - 8192)
    -- The dive: every segment in the domain, with budgets summing to at most `2^-20 - 2^-41`.
    (hok : ∀ s ∈ segs, SegmentOK surface mpb W0 s)
    (hbudget : 1 / 2 ^ 41 + (segs.map (segmentBudget W0)).sum ≤ 1 / 2 ^ 20)
    -- The stored state: binary64 tensions in range, and the model accepted every update.
    (hn0 : Binary64Value n0) (hn0' : 0 ≤ n0 ∧ n0 ≤ 37 / 5)
    (hh0 : Binary64Value he0) (hh0' : 0 ≤ he0 ∧ he0 ≤ 37 / 5)
    (haccN : AcceptedRun (fpStep rnd exp2c vapour surface mpb hN false) segs n0)
    (haccH : AcceptedRun (fpStep rnd exp2c vapour surface mpb hHe true) segs he0)
    -- The compartment has breathed air: its real total is at least a quarter bar.
    (hτ : 1 / 4 ≤ runDive (realStep surface mpb hN false) segs n0 +
      runDive (realStep surface mpb hHe true) segs he0)
    -- The reference, refreshed in f64 from the computed state of all compartments.
    {m : ℕ} (i : Fin m) (Tm am bm : Fin m → ℝ) (owes : Bool) (previous : Option ℝ)
    (hTi : Tm i = rnd (runDive (fpStep rnd exp2c vapour surface mpb hN false) segs n0 +
      runDive (fpStep rnd exp2c vapour surface mpb hHe true) segs he0))
    (hai : am i = fpBlend rnd (runDive (fpStep rnd exp2c vapour surface mpb hN false) segs n0)
      (runDive (fpStep rnd exp2c vapour surface mpb hHe true) segs he0) aN aHe)
    (hbi : bm i = fpBlend rnd (runDive (fpStep rnd exp2c vapour surface mpb hN false) segs n0)
      (runDive (fpStep rnd exp2c vapour surface mpb hHe true) segs he0) bN bHe)
    (hTm : ∀ j, 0 ≤ Tm j ∧ Tm j ≤ 16) (ham : ∀ j, 0 ≤ am j ∧ am j ≤ 2)
    (hbm : ∀ j, 2 / 5 ≤ bm j ∧ bm j ≤ 1)
    (hfirst : Binary64Value (effectiveReference surface
        (fpRefreshReference rnd low surface Tm am bm owes previous)) ∧
      0 ≤ effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous) ∧
      effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous) ≤ 16) :
    let nC := runDive (fpStep rnd exp2c vapour surface mpb hN false) segs n0
    let hC := runDive (fpStep rnd exp2c vapour surface mpb hHe true) segs he0
    let nR := runDive (realStep surface mpb hN false) segs n0
    let hR := runDive (realStep surface mpb hHe true) segs he0
    let first := effectiveReference surface (fpRefreshReference rnd low surface Tm am bm owes previous)
    let c := fpCompartmentCeiling rnd low high first surface (fpBlend rnd nC hC aN aHe)
      (fpBlend rnd nC hC bN bHe) (rnd (nC + hC))
    ∀ p, c ≤ p → p ≤ 16 →
      nR + hR - (1 / 2 ^ 30 + 4900 * (1 / 2 ^ 41 + (segs.map (segmentBudget W0)).sum)) ≤
        slidingAllowed low high first surface (blendedCoefficient nR hR aN aHe)
          (blendedCoefficient nR hR bN bHe) p := by
  intro nC hC nR hR first c p hcp hp16
  obtain ⟨hfv, hf0, hf1⟩ := hfirst
  have hsum : 1 / 2 ^ 41 + (segs.map (segmentBudget W0)).sum ≤ 1 / 20 :=
    hbudget.trans (by norm_num)
  obtain ⟨hvN, heN, hCN0, hCN1, hRN0, -⟩ := run_close rnd exp2c hr hexp2 vapour surface mpb hN W0
    false hvap hvap' hvapv hs0 hs1 hhN.1 hhN.2 hW0 hW1 segs n0 n0 (1 / 2 ^ 41) hok hn0 hn0'.1 hn0'.2
    (by simp) le_rfl hsum haccN
  obtain ⟨hvH, heH, hCH0, hCH1, hRH0, -⟩ := run_close rnd exp2c hr hexp2 vapour surface mpb hHe W0
    true hvap hvap' hvapv hs0 hs1 hhHe.1 hhHe.2 hW0 hW1 segs he0 he0 (1 / 2 ^ 41) hok hh0 hh0'.1 hh0'.2
    (by simp) le_rfl hsum haccH
  have href : surface < first → rnd (nC + hC) - 1 / 2 ^ 31 ≤
      allowedTension (fpBlend rnd nC hC aN aHe) (fpBlend rnd nC hC bN bHe) low first := by
    intro hsf
    cases hrr : fpRefreshReference rnd low surface Tm am bm owes previous with
    | none =>
      simp only [first, effectiveReference, hrr, Option.getD_none] at hsf
      exact absurd hsf (lt_irrefl _)
    | some r =>
      simp only [first, effectiveReference, hrr, Option.getD_some] at hsf ⊢
      have := fpRefreshReference_covers rnd hr low surface Tm am bm owes previous hl0
        (hlh.trans hh1) hTm ham hbm r hrr hsf i
      rwa [hTi, hai, hbi] at this
  exact fpCeiling_safe_of_close rnd hr low high first surface aN aHe bN bHe nR hR nC hC _
    hl0 hlh hh1 haN haHe hbN hbHe hfv hs hs0 (by linarith) hf0 hf1 hRN0 hRH0 hτ hvN hvH
    hCN0 (by linarith) hCH0 (by linarith) (by
      have : 0 ≤ (segs.map (segmentBudget W0)).sum :=
        List.sum_nonneg (fun x hx => by
          obtain ⟨s', -, rfl⟩ := List.mem_map.mp hx
          exact segmentBudget_nonneg W0 hW0 s')
      positivity) hbudget heN heH href p hcp hp16

end DecoSpec
