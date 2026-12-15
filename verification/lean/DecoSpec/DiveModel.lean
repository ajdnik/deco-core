import DecoSpec.LoopIntegral

/-! A dive as a list of segments, run under binary64 rounding.

`fpDive_ceiling_steps` bounds the reported ceiling for any dive whose steps
satisfy a per-step inequality. This file states the dive the way the library's
API takes it: a list of segments, each a stay at a depth, a move between two
depths, or a hold or depth change on a rebreather loop, on a gas, for a duration.
The theorems about a whole run are in `DecoSpec/DiveRun.lean`. Both the real model and the model as Rust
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
  leg's pace. The real leg breathes the loop's inspired pressure along the
  linear depth change (`tensionRun`); `DecoSpec/LoopLeg.lean` bounds one
  against the other, across boundaries or not.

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

/-- The real inspired pressure of one gas on the loop at ambient pressure `X`. -/
noncomputable def realLoopAt (sp o2 he : ℝ) (helium : Bool) (X : ℝ) : ℝ :=
  if X ≤ sp + 627 / 10000 then 0
  else if 0 < o2 ∧ sp / o2 + 627 / 10000 ≤ X then realFraction helium o2 he * (X - 627 / 10000)
  else (if helium then he / (1 - o2) else (1 - o2 - he) / (1 - o2)) * (X - sp - 627 / 10000)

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
    tensionRun T (fun s => realLoopAt sp o2 he helium (realAmbient surface mpb d₁ +
      (realAmbient surface mpb d₂ - realAmbient surface mpb d₁) * s / t)) (decayRate h) t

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
  | .loopMove .. => 3 * ((W0 + 5137) / 2 ^ 44 + 1 / 2 ^ 37 + 25 / 2 ^ 47) + 1 / 2 ^ 40 + 1 / 2 ^ 37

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
      1 / 2 ^ 16 ≤ |realAmbient surface mpb d₂ - realAmbient surface mpb d₁| ∧ t ≤ 2 ^ 38 ∧
      |realAmbient surface mpb d₂ - realAmbient surface mpb d₁| ≤ 128 * t ∧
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

end DecoSpec
