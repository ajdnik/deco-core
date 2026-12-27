# The hand-written definitions and the Rust code

The theorems in this package say that the translated Rust code does what some
Lean definitions say. Lean checks the proofs. It cannot check that the
definitions say what they should, so that part needs a reader. This page puts
each definition beside the Rust code it stands for.

`definitions.py` writes this page from the sources. To change it, edit that
script and run `python3 verification/extracted/definitions.py`. CI fails if the
page is out of date.

## How to review a definition

There are three kinds, and each needs a different question.

| Kind | What it is | Ask |
| --- | --- | --- |
| **Calculation** | A formula for what a function returns | Is this the right formula? The theorem already says the code computes it, so compare it with the documentation or the published model, not only with the code. |
| **Condition** | What a theorem assumes, or what a check passes | Is it true of every value a caller can have? One that is too strict makes a theorem say less than it seems to. |
| **Outcome** | What a call may return and leave behind | Does it rule out everything that would be wrong? One that is too loose lets a bug through. |

The conditions and outcomes matter most. A wrong calculation tends to break its
proof, or an error bound in `../lean`. A loose outcome breaks nothing.

## Reading the numbers

Lean works on the stored integers.

| Rust | One step | So |
| --- | --- | --- |
| `Bar` | `2^-40` bar | `2 ^ 44` is 16 bar, `2 ^ 40` is 1 bar |
| `Fraction` | `2^-31` | `2 ^ 31` is the whole |
| `Meters` | 1 micrometre | `1000000` is 1 m |
| `Minutes` | 1 millisecond | `60000` is 1 minute |
| `Scalar` | `2^-40` | `2 ^ 40` is 1 |
| A 64-bit fraction | `2^-64` | `2 ^ 64 - 1` is the largest |

- `x.val` is the number stored in `x`. `ℤ` and `ℕ` are integers and natural
  numbers without a largest value, so nothing in a definition overflows.
- `min … (2 ^ 63 - 1)` is where the code saturates at `i64::MAX`.
- `/` on integers rounds down, and for a negative number away from zero. `tdiv`
  rounds towards zero, as Rust does.
- `m.tissues.n2` and the like are the fields of the translated Rust structs.
- `∃ e, outcome = .Err e` means *some* error. The theorems mostly do not say
  which.

## Contents

- [Valid values](#valid-values): `ShareValid`, `GasValid`, `FactorsValid`, `LoopValid`, `EnvironmentValid`, `Holds`, `ModelBuilt`, `modelOf`
- [Arithmetic](#arithmetic): `mulFraction`, `scaleFx`, `mixedShift`, `shareFx`, `portionFx`, `divideByShare`, `horner`, `lagMillis`, `logSeries`, `powerFx`, `quotientFx`
- [Pressure and depth](#pressure-and-depth): `waterPressureFx`, `waterDepthFx`, `ceilingAtFx`, `nitrogenShare`, `openPpo2Fx`
- [Tissues and ceilings](#tissues-and-ceilings): `fxStep`, `Figures.bFx`, `blendedBFx`, `timesFx`, `ceilingFx`, `ceilingOf`, `referenceFx`, `owesFx`, `refreshFx`
- [Oxygen clocks](#oxygen-clocks): `cnsNodes`, `continuationFx`, `cnsRecoveryFx`, `otuRateFx`, `oxygenFloorFx`, `sliceExposures`
- [The loop](#the-loop): `loopPpo2Fx`, `deepCutFx`, `heliumShare`, `loopGasFx`, `loopPiece`, `cutTime`, `loopLegExposures`
- [Recording a dive](#recording-a-dive): `segmentExposures`, `AfterSegment`, `Accepted`, `Outcome`, `Rested`, `AfterDive`
- [Settings](#settings): `ConfigAccepted`, `ConfigValid`, `setpointsOf`, `rateAt`, `loopAt`
- [Stops and legs](#stops-and-legs): `nextStopFx`, `targetFx`, `nextUpFx`, `timeForFx`, `rateEnd`, `legEndFx`, `loopEndFx`
- [Choosing a gas](#choosing-a-gas): `operatingDepthFx`, `Usable`, `chooseFx`, `breakGasFx`, `LoopBreathable`
- [Holding a stop](#holding-a-stop): `searchOf`, `SearchValid`, `stopSegments`, `BreathValid`, `StopRecorded`, `Settled`, `Tried`
- [The planner](#the-planner): `PlannerValid`, `LegPlanned`, `OnStop`, `Travelled`, `LoopTravelled`, `StepTaken`, `StartValid`, `Started`, `LoopStarted`, `Reported`, `callsNeeded`, `SettledGas`
- [No-stop limits](#no-stop-limits): `SupplyValid`, `supplyPpo2Fx`, `HeldAt`, `SettledAt`, `OwesStop`, `CheckFails`, `NoStopUnder`
- [The wait before an altitude](#the-wait-before-an-altitude): `RestedFor`, `Blocked`, `WaitForAltitude`
- [The gas helpers](#the-gas-helpers): `densityFx`, `flatPressureFx`, `narcoticDepthFx`, `shareWithinFx`, `bestMixFx`, `Sensible`, `NoneBetter`, `gasUsedFx`
- [Planning a whole dive](#planning-a-whole-dive): `DiveAccepted`, `SupplyAllowed`, `travelTime`, `staySegment`, `Moved`, `surfaceBefore`, `bottomTime`, `Surfaces`, `DivePlanned`
- [The gas for a whole dive](#the-gas-for-a-whole-dive): `Costs`, `Charged`, `LevelCost`, `LevelCosts`, `WayBackCost`, `LegCost`, `StopCost`, `AscentCosts`, `GasCounted`
- [Left out](#left-out)

## Valid values

What the constructors make and the other theorems start from. `Constructors.lean` proves that the public API makes nothing else.

### `ShareValid`

**Condition.** A `Fraction` is at most the whole. The code stops there for any input.

Lean, in [`Constructors.lean`](DecoModel/Verification/Constructors.lean):

```lean
/-- A share as the constructors of `Fraction` make it: at most the whole. -/
def ShareValid (f : deco_core.units.Fraction) : Prop := f.val ≤ 2 ^ 31
```

Rust, in [`units.rs`](../../src/units.rs):

```rust
pub const fn from_ppm(ppm: u32) -> Self {
    if ppm >= 1_000_000 {
        return Self::ONE;
    }
    // Below 2^51 before the division, and at most 2^31 after it.
    Self((((ppm as u64) << 31).wrapping_add(500_000) / 1_000_000) as u32)
}

pub const fn from_bits(bits: u32) -> Self {
    if bits > Self::ONE.0 {
        Self::ONE
    } else {
        Self(bits)
    }
}
```

### `GasValid`

**Condition.** Oxygen and helium together are at most the whole. `Gas::new` accepts one step more, from rounding, and takes it off the helium.

Lean, in [`Units.lean`](DecoModel/Verification/Units.lean):

```lean
/-- A mix `Gas::new` accepts: the parts are at most the whole. -/
def GasValid (g : deco_core.gas.Gas) : Prop := g.o2.val + g.he.val ≤ 2 ^ 31
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn new(o2: Fraction, he: Fraction) -> Result<Self, GasError> {
    let room = o2.complement();
    // Two rounded shares that add up to the whole can exceed it by a step.
    if he.to_bits() > room.to_bits().saturating_add(1) {
        return Err(GasError::ImpossibleMix);
    }
    Ok(Gas {
        o2,
        he: he.min(room),
    })
}
```

### `FactorsValid`

**Condition.** Both factors are at most one. Low may be above high, as in the code.

Lean, in [`Constructors.lean`](DecoModel/Verification/Constructors.lean):

```lean
/-- Gradient factors as their constructors make them: shares of the whole. -/
def FactorsValid (g : deco_core.gradient.GradientFactors) : Prop :=
  ShareValid g.low ∧ ShareValid g.high
```

Rust, in [`gradient.rs`](../../src/gradient.rs):

```rust
pub fn from_percent(low: u32, high: u32) -> Result<Self, crate::Error> {
    if low > 100 {
        return Err(crate::Error::InvalidInput(Field::GfLow));
    }
    if high > 100 {
        return Err(crate::Error::InvalidInput(Field::GfHigh));
    }
    Ok(Self::new(
        Fraction::from_percent(low),
        Fraction::from_percent(high),
    ))
}
```

### `LoopValid`

**Condition.** The setpoint limits are those of `error::pressure`.

Lean, in [`Loop.lean`](DecoModel/Verification/Loop.lean):

```lean
/-- What `Rebreather::new` makes sure of: a setpoint above zero and at most 16 bar,
and a diluent that is a gas. -/
structure LoopValid (c : deco_core.ccr.Rebreather) : Prop where
  setpoint_pos : 0 < c.setpoint.val
  setpoint_max : c.setpoint.val ≤ 2 ^ 44
  diluent : GasValid c.diluent
```

Rust, in [`ccr.rs`](../../src/ccr.rs):

```rust
pub fn new(setpoint: Bar, diluent: Gas) -> Result<Self, crate::Error> {
    crate::error::pressure(setpoint, Field::Setpoint)?;
    Ok(Rebreather { setpoint, diluent })
}
```

### `SiteValid`, `EnvironmentValid`

**Condition.** `SiteValid` is what the constructor passes, exactly. `EnvironmentValid` is looser: it is all that the theorems about the model need, and `SiteValid.valid` proves that it follows.

Lean, in [`Constructors.lean`](DecoModel/Verification/Constructors.lean), [`Model.lean`](DecoModel/Verification/Model.lean):

```lean
/-- A site as `Environment::new` makes it: the surface pressure is above water vapour
and at most 16 bar, and there are 1 to 100 metres of water to the bar. -/
structure SiteValid (e : deco_core.environment.Environment) : Prop where
  surface_min : DecoSpec.vapourFx < e.surface_pressure.val
  surface_max : e.surface_pressure.val ≤ 2 ^ 44
  water_min : 1000000 ≤ e.meters_per_bar.val
  water_max : e.meters_per_bar.val ≤ 100000000

/-- What `Environment::new` makes sure of: a surface pressure the model accepts
and one to a hundred metres to the bar, in micrometres. -/
structure EnvironmentValid (e : deco_core.environment.Environment) : Prop where
  surface_pos : 0 ≤ e.surface_pressure.val
  surface_max : e.surface_pressure.val ≤ 2 ^ 44
  water_pos : 0 < e.meters_per_bar.val
  water_max : e.meters_per_bar.val < 2 ^ 32
```

Rust, in [`environment.rs`](../../src/environment.rs):

```rust
pub fn new(surface_pressure: Bar, meters_per_bar: Meters) -> Result<Self, crate::Error> {
    crate::error::pressure(surface_pressure, Field::SurfacePressure)?;
    if surface_pressure <= Bar::WATER_VAPOUR {
        return Err(crate::Error::InvalidInput(Field::SurfacePressure));
    }
    if meters_per_bar < MIN_M_PER_BAR || meters_per_bar > MAX_M_PER_BAR {
        return Err(crate::Error::InvalidInput(Field::MetersPerBar));
    }
    Ok(Environment {
        surface_pressure,
        meters_per_bar,
    })
}
```

### `Holds`

**Condition.** What the model's own check passes: `validate_spec` proves it is exactly this.

Lean, in [`Model.lean`](DecoModel/Verification/Model.lean):

```lean
/-- What `DecoModel::validate` asks of what a model holds: no tension below zero,
no compartment over 16 bar, and no clock below zero. -/
structure Holds (t : deco_core.tissue.Tissues) (o : deco_core.oxygen.OxygenExposure) : Prop where
  tensions : ∀ i, 0 ≤ (entryAt t.n2 i).val ∧ 0 ≤ (entryAt t.he i).val ∧ totalFx t i ≤ 2 ^ 44
  cns : 0 ≤ o.cns_fraction.val
  otu : 0 ≤ o.otu.val
```

Rust, in [`model.rs`](../../src/model.rs), [`tissue.rs`](../../src/tissue.rs), [`oxygen.rs`](../../src/oxygen.rs):

```rust
pub(crate) fn validate(&self) -> Result<(), crate::Error> {
    crate::error::computed(self.tissues.validate())?;
    crate::error::computed(self.oxygen.validate())?;
    // Everything else follows from these: tensions in range have a ceiling
    // in range, since a compartment never needs more pressure than it holds.
    Ok(())
}

fn check_pair(n: Bar, h: Bar) -> Result<(), crate::Error> {
    crate::error::nonnegative(n.0, Field::NitrogenTension)?;
    crate::error::nonnegative(h.0, Field::HeliumTension)?;
    if n + h > Bar::MAX {
        return Err(crate::Error::InvalidInput(Field::TotalTension));
    }
    Ok(())
}

pub(crate) fn validate(&self) -> Result<(), crate::Error> {
    // A clock at the top of its range, eight million percent, is stopped
    // rather than wrong: the exposure is that much or more.
    crate::error::nonnegative(self.cns_fraction.0, Field::CnsExposure)?;
    crate::error::nonnegative(self.otu.0, Field::Otu)
}
```

### `ModelValid`, `ModelBuilt`

**Condition.** `ModelValid` is what the theorems about recording assume. `ModelBuilt` is what the public API makes and keeps, and adds that the gradient reference is no shallower than the surface.

Lean, in [`Model.lean`](DecoModel/Verification/Model.lean), [`Constructors.lean`](DecoModel/Verification/Constructors.lean):

```lean
/-- A model as the public API leaves it. Every call keeps it so. -/
structure ModelValid (m : deco_core.model.DecoModel) : Prop where
  holds : Holds m.tissues m.oxygen
  environment : EnvironmentValid m.environment
  low : m.gradient_factors.low.val ≤ 2 ^ 31
  high : m.gradient_factors.high.val ≤ 2 ^ 31
  reference : ∀ r ∈ referenceValue m.gradient_reference, 0 ≤ r ∧ r ≤ 2 ^ 44

/-- A model as the public API makes and leaves it: valid, at a valid site, and with a
gradient reference no shallower than the surface. -/
structure ModelBuilt (m : deco_core.model.DecoModel) : Prop where
  valid : ModelValid m
  site : SiteValid m.environment
  deep : ∀ r ∈ referenceValue m.gradient_reference, m.environment.surface_pressure.val ≤ r
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub struct DecoModel {
    tissues: Tissues,
    oxygen: OxygenExposure,
    environment: Environment,
    variant: Variant,
    gradient_factors: GradientFactors,
    /// Deepest stop pressure seen this ascent, the reference GF Low is pinned
    /// to. `None` until a decompression obligation appears.
    gradient_reference: Option<Bar>,
}
```

### `modelOf`

**Outcome.** The model with a snapshot's fields. `restore` returns it exactly when it is `ModelBuilt` and the version is 2.

Lean, in [`Constructors.lean`](DecoModel/Verification/Constructors.lean):

```lean
/-- The model a snapshot stands for. -/
def modelOf (s : deco_core.model.ModelSnapshot) : deco_core.model.DecoModel :=
  { tissues := s.tissues, oxygen := s.oxygen, environment := s.environment, variant := s.variant,
    gradient_factors := s.gradient_factors, gradient_reference := s.gradient_reference }
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn snapshot(&self) -> ModelSnapshot {
    ModelSnapshot {
        version: SNAPSHOT_VERSION,
        tissues: self.tissues,
        oxygen: self.oxygen,
        environment: self.environment,
        variant: self.variant,
        gradient_factors: self.gradient_factors,
        gradient_reference: self.gradient_reference,
    }
}

pub fn restore(state: ModelSnapshot) -> Result<Self, crate::Error> {
    if state.version != SNAPSHOT_VERSION {
        return Err(crate::Error::UnsupportedVersion);
    }
    if let Some(p) = state.gradient_reference {
        crate::error::pressure(p, Field::GradientReference)?;
        if p < state.environment.surface_pressure() {
            return Err(crate::Error::InvalidInput(Field::GradientReference));
        }
    }
    let model = Self {
        tissues: state.tissues,
        oxygen: state.oxygen,
        environment: state.environment,
        variant: state.variant,
        gradient_factors: state.gradient_factors,
        gradient_reference: state.gradient_reference,
    };
    debug_assert!(
        model
            .gradient_reference
            .is_none_or(|p| p >= model.environment.surface_pressure()),
        "a restored reference is never shallower than the surface"
    );
    model.validate()?;
    Ok(model)
}
```

## Arithmetic

The kernels in `src/fixed.rs`. Kani and the unit tests check these too.

### `mulFraction`

**Calculation.** The high word of the product: rounds down.

Lean, in [`FixedArithmetic.lean`](../lean/DecoSpec/FixedArithmetic.lean):

```lean
/-- `mul_fraction`: the high word of the product. -/
def mulFraction (a b : ℕ) : ℕ := a * b / 2 ^ 64
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) const fn mul_fraction(a: u64, b: u64) -> u64 {
    mul_wide(a, b).0
}
```

### `scaleFx`

**Calculation.** Rounds to nearest. The code adds the top bit of the low word; Lean adds a half and rounds down, which is the same.

Lean, in [`FixedArithmetic.lean`](../lean/DecoSpec/FixedArithmetic.lean):

```lean
/-- `scale`: a signed value times a fraction, to nearest with ties away from
zero. -/
def scaleFx (value : ℤ) (fraction : ℕ) : ℤ :=
  value.sign * ((value.natAbs * fraction + 2 ^ 63) / 2 ^ 64 : ℕ)
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) const fn scale(value: i64, fraction: u64) -> i64 {
    let (high, low) = mul_wide(value.unsigned_abs(), fraction);
    // At most |value|, so both the sum and the conversion are exact.
    let magnitude = high.wrapping_add(low >> 63) as i64;
    if value < 0 {
        magnitude.wrapping_neg()
    } else {
        magnitude
    }
}
```

### `divideWide`, `divideMixed`, `mixedShift`

**Calculation.** The code divides one digit at a time. Lean states the quotient.

Lean, in [`FixedArithmetic.lean`](../lean/DecoSpec/FixedArithmetic.lean):

```lean
/-- `divide_wide`: a 128-bit number over a 32-bit one, or the largest `u64` when
the quotient does not fit. -/
def divideWide (n d : ℕ) : ℕ := if d ≤ n / 2 ^ 64 then 2 ^ 64 - 1 else n / d

/-- `divide_mixed`: `n / d` for a 128-bit `n`, after dropping the same number of
low bits from both. -/
def divideMixed (n d : ℕ) : ℕ := divideWide (n / 2 ^ mixedShift d) (d / 2 ^ mixedShift d)

/-- How far `divide_mixed` shifts a divisor to bring it under `2^32`. -/
def mixedShift (d : ℕ) : ℕ := Nat.size d - 32
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) fn divide_wide(high: u64, low: u64, divisor: u32) -> u64 {
    let divisor = u64::from(divisor);
    if high >= divisor {
        return u64::MAX;
    }
    // Every remainder is below 2^32, so each step of the long division fits.
    let first = (high << 32) | (low >> 32);
    let rest = first.checked_rem(divisor).unwrap_or(0);
    let second = (rest << 32) | (low & LOW_HALF);
    let upper = first.checked_div(divisor).unwrap_or(0);
    let lower = second.checked_div(divisor).unwrap_or(0);
    debug_assert!(upper <= LOW_HALF && lower <= LOW_HALF, "digits fit");
    (upper << 32) | lower
}

fn divide_mixed(whole: u64, fraction: u64, divisor: u64) -> u64 {
    // Bring the divisor under 2^32.
    let shift = 32_u32.saturating_sub(divisor.leading_zeros());
    let carried = if shift == 0 {
        0
    } else {
        whole.wrapping_shl(u64::BITS.wrapping_sub(shift))
    };
    let (whole, fraction) = (whole >> shift, (fraction >> shift) | carried);
    divide_wide(
        whole,
        fraction,
        u32::try_from(divisor >> shift).unwrap_or(u32::MAX),
    )
}
```

### `shareFx`

**Calculation.** The largest fraction stands for one.

Lean, in [`FixedArithmetic.lean`](../lean/DecoSpec/FixedArithmetic.lean):

```lean
/-- `share`: `part / whole` as a fraction, or the largest one when it is not
below one. -/
def shareFx (part whole : ℕ) : ℕ :=
  if whole ≤ part then 2 ^ 64 - 1 else divideMixed (part * 2 ^ 64) whole
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) fn share(part: u64, whole: u64) -> u64 {
    if part >= whole {
        u64::MAX
    } else {
        divide_mixed(part, 0, whole)
    }
}
```

### `portionFx`

**Calculation.** The whole is a case of its own, so it is exact.

Lean, in [`FixedArithmetic.lean`](../lean/DecoSpec/FixedArithmetic.lean):

```lean
/-- `portion`: a value times a `Fraction`, which has 31 fractional bits; the
whole is exact. -/
def portionFx (value : ℤ) (share : ℕ) : ℤ :=
  if share = 2 ^ 31 then value else scaleFx value (share * 2 ^ 33)
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) fn portion(value: i64, share: Fraction) -> i64 {
    // 2^-31 steps, moved up to a fraction; the whole itself does not fit one.
    if share == Fraction::ONE {
        return value;
    }
    scale(value, u64::from(share.to_bits()) << 33)
}
```

### `toShare`, `divideByShare`

**Calculation.** The code holds the quotient at `i64::MAX`. The definition does not, so the theorem does.

Lean, in [`FixedArithmetic.lean`](../lean/DecoSpec/FixedArithmetic.lean):

```lean
/-- `to_share`: a 64-bit fraction rounded to 31 bits. -/
def toShare (fraction : ℕ) : ℕ := (fraction / 2 ^ 32 + 1) / 2

/-- `divide_by_share`: a nonnegative value over a `Fraction`, rounded down. -/
def divideByShare (value : ℤ) (share : ℕ) : ℕ := divideWide (value.toNat * 2 ^ 31) share
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) fn to_share(fraction: u64) -> Fraction {
    let steps = (fraction >> 32).wrapping_add(1) >> 1;
    Fraction::from_bits(u32::try_from(steps).unwrap_or(u32::MAX))
}

pub(crate) fn divide_by_share(value: i64, share: Fraction) -> i64 {
    let value = value.max(0).unsigned_abs();
    let quotient = divide_wide(value >> 33, value << 31, share.to_bits());
    i64::try_from(quotient).unwrap_or(i64::MAX)
}
```

### `decaySeries`, `uptakeWithin`, `uptakeFx`, `uptakeOf`, `reciprocal`, `horner`

**Calculation.** `1 - 2^(-t / h)`: whole half-times halve what is left, and a series does the rest.

Lean, in [`FixedUptake.lean`](../lean/DecoSpec/FixedUptake.lean):

```lean
/-- `decay_series`: `1 - e^(-y)`. -/
def decaySeries (y : ℕ) : ℕ := y - mulFraction y (horner y (invFactorial.take 7))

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

/-- `HalfTime::uptake`. -/
def uptakeOf (t h : ℕ) : ℕ := uptakeFx (t * reciprocal h / 2 ^ 64) (t * reciprocal h % 2 ^ 64)

/-- The rounded reciprocal in `HalfTime`. -/
def reciprocal (h : ℕ) : ℕ := (2 ^ 64 - 1) / h

/-- The Horner loop of `decay_series` and `ramp_series`, last coefficient first. -/
def horner (y : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => mulFraction y (c - horner y cs)
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
fn decay_series(y: u64) -> u64 {
    // y - y^2/2! + y^3/3! - ..., taking y^8/8! as the last term.
    let mut tail = 0;
    for i in (0..7_usize).rev() {
        let inverse = INV_FACTORIAL.get(i).copied().unwrap_or(0);
        tail = mul_fraction(y, inverse.wrapping_sub(tail));
    }
    y.wrapping_sub(mul_fraction(y, tail))
}

pub(crate) fn uptake(self, duration_ms: u64) -> u64 {
    let (whole, part) = self.count(duration_ms);
    uptake(whole, part)
}

pub(crate) fn uptake(self, duration_ms: u64) -> u64 {
    let (whole, part) = self.count(duration_ms);
    uptake(whole, part)
}
```

### `rampSeries`, `rampOf`, `lagMillis`

**Calculation.** The second factor of Schreiner's equation, `1 - (1 - e^(-y)) / y`.

Lean, in [`FixedRamp.lean`](../lean/DecoSpec/FixedRamp.lean):

```lean
/-- `ramp_series`: `1 - (1 - e^(-y)) / y`. -/
def rampSeries (y : ℕ) : ℕ := horner y invFactorial

/-- `HalfTime::ramp_uptake`. -/
def rampOf (t h : ℕ) : ℕ :=
  if t * reciprocal h < 2 ^ 62 then rampSeries (mulFraction (t * reciprocal h) ln2Fx)
  else (2 ^ 64 - 1) - divideMixed (lagMillis (uptakeOf t h) h) t

/-- The uptake times the half-time over `ln 2`, in milliseconds with 64
fractional bits, as the code assembles it from two words. -/
def lagMillis (uptake h : ℕ) : ℕ := uptake * h + uptake * h * invLn2Fx / 2 ^ 64
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
fn ramp_series(y: u64) -> u64 {
    // y/2! - y^2/3! + y^3/4! - ...
    let mut tail = 0;
    for &inverse in INV_FACTORIAL.iter().rev() {
        tail = mul_fraction(y, inverse.wrapping_sub(tail));
    }
    tail
}

pub(crate) fn ramp_uptake(self, duration_ms: u64) -> u64 {
    let (whole, part) = self.count(duration_ms);
    if whole == 0 && part < 1 << 62 {
        return ramp_series(mul_fraction(part, LN_2));
    }
    // uptake * half-time / ln 2, as whole milliseconds and a fraction.
    let (ms, fraction) = mul_wide(uptake(whole, part), u64::from(self.millis));
    let (extra_ms, extra) = mul_wide(ms, INV_LN_2_FRACTION);
    let (extra, carry_a) = extra.overflowing_add(mul_fraction(fraction, INV_LN_2_FRACTION));
    let (fraction, carry_b) = fraction.overflowing_add(extra);
    // A few times 2^26 at most, so none of these additions wraps.
    let ms = ms
        .wrapping_add(extra_ms)
        .wrapping_add(u64::from(carry_a))
        .wrapping_add(u64::from(carry_b));
    debug_assert!(ms < duration_ms, "uptake is below its initial slope");
    u64::MAX.wrapping_sub(divide_mixed(ms, fraction, duration_ms))
}
```

### `log2Fx`, `logSearch`, `logProbe`, `logSeries`

**Calculation.** Zero gives `None` in the code, and is excluded here.

Lean, in [`FixedLog.lean`](../lean/DecoSpec/FixedLog.lean):

```lean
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

/-- The last node at or below the mantissa, one bit at a time. The code sets a bit
with `|`, which here adds it: the lower bits are still clear. -/
def logSearch (m : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | b + 1, k => logSearch m b (if 2 ^ 63 ≤ logProbe m (k + 2 ^ b) then k + 2 ^ b else k)

/-- The mantissa over node `k`, that is times `2^(-k/32)`. -/
def logProbe (m k : ℕ) : ℕ :=
  if k = 0 then m else mulFraction m (2 ^ 64 - nodeUptake.getD k 0)

/-- `ln (1 + z)` for `z` below `1 / 45`. -/
def logSeries (z : ℕ) : ℕ := z - mulFraction z (horner z invInteger)
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) fn log2(value: u64) -> Option<i64> {
    let zeros = value.leading_zeros();
    let exponent = 31_i64.wrapping_sub(i64::from(zeros));
    // One plus a fraction, with 63 fractional bits.
    let mantissa = value.checked_shl(zeros)?;
    // The last node at or below the mantissa, one bit at a time.
    let (mut node, mut reduced) = (0_usize, mantissa);
    for bit in (0..NODE_BITS).rev() {
        let candidate = node | (1 << bit);
        let up = NODE_UPTAKE.get(candidate).copied().unwrap_or(0);
        let divided = mul_fraction(mantissa, up.wrapping_neg());
        if divided >= 1 << 63 {
            (node, reduced) = (candidate, divided);
        }
    }
    let z = reduced << 1;
    debug_assert!(z < 1 << 59, "the nodes are closer than 1/32 apart");
    // ln(1 + z) = z (1 - z/2 + z^2/3 - ...)
    let mut tail = 0;
    for &inverse in INV_INTEGER.iter().rev() {
        tail = mul_fraction(z, inverse.wrapping_sub(tail));
    }
    let natural = z.wrapping_sub(mul_fraction(z, tail));
    let part = natural.wrapping_add(mul_fraction(natural, INV_LN_2_FRACTION));
    let node_log = i64::try_from(node).ok()? << (LOG_BITS - NODE_BITS);
    let part_log = (part >> (u64::BITS - LOG_BITS)) as i64;
    Some(
        (exponent << LOG_BITS)
            .wrapping_add(node_log)
            .wrapping_add(part_log),
    )
}
```

### `exp2Fx`, `powerFx`

**Calculation.** Saturates at the largest `u64`.

Lean, in [`FixedExp.lean`](../lean/DecoSpec/FixedExp.lean):

```lean
/-- `exp2`, for a `power` that is a count of `2^-56`. -/
def exp2Fx (power : ℤ) : ℕ :=
  let floor := power / 2 ^ 56
  let part := (power % 2 ^ 56).toNat * 2 ^ 8
  let above := if part = 0 then floor else floor + 1
  let below := if part = 0 then 0 else 2 ^ 64 - part
  if above ≤ 31 then powerFx above below
  else if above = 32 ∧ below ≠ 0 then 2 * (2 ^ 63 - uptakeWithin below / 2)
  else 2 ^ 64 - 1

/-- `2^above * 2^(-below)` in steps of `2^-32`, for `above` up to 31: the code's
shift, with its rounding. -/
def powerFx (above : ℤ) (below : ℕ) : ℕ :=
  let scaled := 2 ^ 63 - uptakeWithin below / 2
  if above = 31 then scaled else (scaled / 2 ^ (30 - above).toNat + 1) / 2
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) fn exp2(power: i64) -> u64 {
    // 2^power = 2^above * 2^(-below), with `below` in [0, 1).
    let floor = power >> LOG_BITS;
    let part = (power.wrapping_sub(floor << LOG_BITS) as u64) << (u64::BITS - LOG_BITS);
    let (above, below) = if part == 0 {
        (floor, 0)
    } else {
        (floor.wrapping_add(1), part.wrapping_neg())
    };
    // In (1/2, 1], with 63 fractional bits so that one fits.
    let scaled = (1_u64 << 63).wrapping_sub(uptake(0, below) >> 1);
    let Ok(shift) = u32::try_from(31_i64.wrapping_sub(above)) else {
        // 2^32 itself does not fit; just below it does.
        return if above == 32 && below != 0 {
            scaled << 1
        } else {
            u64::MAX
        };
    };
    if shift == 0 {
        return scaled;
    }
    debug_assert!(scaled <= 1 << 63, "a power of a nonpositive number");
    let half = scaled.checked_shr(shift.wrapping_sub(1)).unwrap_or(0);
    half.wrapping_add(1) >> 1
}
```

### `quotientFx`

**Calculation.** Used to charge the CNS clock: time over limit.

Lean, in [`FixedOxygenClock.lean`](../lean/DecoSpec/FixedOxygenClock.lean):

```lean
/-- `quotient`: whole parts and a fraction of `2^-40`, saturating. -/
def quotientFx (value divisor : ℕ) : ℕ :=
  min (min (value / divisor * 2 ^ 40) (2 ^ 63 - 1) + shareFx (value % divisor) divisor / 2 ^ 24)
    (2 ^ 63 - 1)
```

Rust, in [`fixed.rs`](../../src/fixed.rs):

```rust
pub(crate) fn quotient(value: u64, divisor: u64) -> i64 {
    let (Some(whole), Some(rest)) = (value.checked_div(divisor), value.checked_rem(divisor)) else {
        return i64::MAX;
    };
    let whole = i64::try_from(whole).unwrap_or(i64::MAX);
    let part = (share(rest, divisor) >> 24) as i64;
    whole.saturating_mul(1 << 40).saturating_add(part)
}
```

## Pressure and depth

### `ambientFx`, `waterPressureFx`

**Calculation.** Depth over metres per bar, to the nearest step, on top of the surface pressure.

Lean, in [`FixedPressure.lean`](../lean/DecoSpec/FixedPressure.lean):

```lean
/-- `Environment::ambient_at`. -/
def ambientFx (surface : ℤ) (mpb : ℕ) (depth : ℤ) : ℤ := surface + waterPressureFx depth mpb

/-- `water_pressure`: the quotient with one more bit, then rounded. -/
def waterPressureFx (depth : ℤ) (mpb : ℕ) : ℤ :=
  depth.sign * ((divideWide (depth.natAbs * 2 ^ 41) mpb + 1) / 2 : ℕ)
```

Rust, in [`environment.rs`](../../src/environment.rs):

```rust
pub fn ambient_at(&self, depth: Meters) -> Bar {
    self.surface_pressure + water_pressure(depth, self.meters_per_bar)
}

pub(crate) fn water_pressure(depth: Meters, meters_per_bar: Meters) -> Bar {
    let size = depth.0.unsigned_abs();
    let per_bar = u32::try_from(meters_per_bar.0).unwrap_or(u32::MAX);
    // The quotient with one more bit, to round it.
    let doubled = divide_wide(size >> 23, size << 41, per_bar);
    let bits = i64::try_from((doubled >> 1).saturating_add(doubled & 1)).unwrap_or(i64::MAX);
    Bar(if depth < Meters::ZERO {
        bits.saturating_neg()
    } else {
        bits
    })
}
```

### `waterDepthFx`

**Calculation.** The other way, to the nearest micrometre.

Lean, in [`Gases.lean`](DecoModel/Verification/Gases.lean):

```lean
/-- `water_depth`: the depth whose water weighs `water`, to the nearest micrometre. -/
def waterDepthFx (water : ℤ) (mpb : ℕ) : ℤ :=
  if water < 0 then -(((water.natAbs * mpb + 2 ^ 39) / 2 ^ 40 : ℕ) : ℤ)
  else ((water.natAbs * mpb + 2 ^ 39) / 2 ^ 40 : ℕ)
```

Rust, in [`environment.rs`](../../src/environment.rs):

```rust
pub(crate) fn water_depth(water: Bar, meters_per_bar: Meters, up: bool) -> Meters {
    let size = water.0.unsigned_abs();
    let per_bar = meters_per_bar.0.max(0).unsigned_abs();
    let nearest = i64::try_from(mul_shift(size, per_bar, BITS)).unwrap_or(i64::MAX);
    let depth = Meters(if water < Bar::ZERO {
        nearest.saturating_neg()
    } else {
        nearest
    });
    if up && water_pressure(depth, meters_per_bar) < water {
        return Meters(depth.0.saturating_add(1));
    }
    depth
}
```

### `depthOver`, `ceilingAtFx`

**Calculation.** Rounds to the deeper side, so the pressure at the depth is never less than the ceiling: `ceilingOf_safe`.

Lean, in [`Depth.lean`](DecoModel/Verification/Depth.lean):

```lean
/-- The depth of water whose weight is at least `water`: to the nearest micrometre,
and one more if that weighs less. -/
def depthOver (water : ℤ) (mpb : ℕ) : ℤ :=
  let nearest : ℤ := ((water.toNat * mpb + 2 ^ 39) / 2 ^ 40 : ℕ)
  if DecoSpec.waterPressureFx nearest mpb < water then nearest + 1 else nearest

/-- `Environment::ceiling_at`. -/
def ceilingAtFx (surface : ℤ) (mpb : ℕ) (pressure : ℤ) : ℤ :=
  depthOver (max (pressure - surface) 0) mpb
```

Rust, in [`environment.rs`](../../src/environment.rs):

```rust
pub(crate) fn ceiling_at(&self, pressure: Bar) -> Meters {
    let water = (pressure - self.surface_pressure).non_negative();
    water_depth(water, self.meters_per_bar, true)
}
```

### `vapourFx`, `inspiredFx`, `gasShare`, `nitrogenShare`

**Calculation.** Each inert gas's share of the ambient pressure less water vapour, 0.0627 bar.

Lean, in [`FixedPressure.lean`](../lean/DecoSpec/FixedPressure.lean), [`FixedLoop.lean`](../lean/DecoSpec/FixedLoop.lean), [`Tissue.lean`](DecoModel/Verification/Tissue.lean):

```lean
/-- `Bar::WATER_VAPOUR`: 0.0627 bar to the nearest step. -/
def vapourFx : ℤ := 68939379062

/-- `inspired`, for one gas: its share of the ambient pressure less water vapour. -/
def inspiredFx (ambient : ℤ) (share : ℕ) : ℤ := portionFx (ambient - vapourFx) share

/-- One inert gas's share of a mix, in steps of `2^-31`. -/
def gasShare (helium : Bool) (o2 he : ℕ) : ℕ := if helium then he else 2 ^ 31 - o2 - he

/-- The share of a mix that is nitrogen, in steps of `2^-31`. -/
def nitrogenShare (g : deco_core.gas.Gas) : ℕ := 2 ^ 31 - g.o2.val - g.he.val
```

Rust, in [`tissue.rs`](../../src/tissue.rs):

```rust
fn inspired(ambient: Bar, gas: Gas) -> (Bar, Bar) {
    let breathable = (ambient - Bar::WATER_VAPOUR).0;
    let n2 = Bar(portion(breathable, gas.n2()));
    (n2, Bar(portion(breathable, gas.he())))
}
```

### `openPpo2Fx`

**Calculation.** Without water vapour, as the convention is.

Lean, in [`FixedOxygenDive.lean`](../lean/DecoSpec/FixedOxygenDive.lean):

```lean
/-- `Gas::ppo2`. -/
def openPpo2Fx (o2 : ℕ) (ambient : ℤ) : ℤ := portionFx ambient o2
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn ppo2(self, ambient: Bar) -> Bar {
    Bar(portion(ambient.0, self.o2))
}
```

## Tissues and ceilings

### `fxStep`

**Calculation.** One tension after `t` milliseconds, with the inspired pressure going from `A` to `E`. Both Rust functions are this; for Haldane's, `A = E`.

Lean, in [`FixedTissue.lean`](../lean/DecoSpec/FixedTissue.lean):

```lean
/-- One update: `P` is the tension, `A` and `E` the inspired pressure at the start
and the end, `t` the duration and `h` the half-time in milliseconds. With `A = E`
the second product is zero, which is the constant-depth path. -/
def fxStep (P A E : ℤ) (t h : ℕ) : ℤ :=
  if t = 0 then P
  else P + scaleFx (A - P) (uptakeOf t h) + scaleFx (E - A) (rampOf t h)
```

Rust, in [`tissue.rs`](../../src/tissue.rs):

```rust
pub(crate) fn haldane_tension(
    initial: Bar,
    inspired: Bar,
    duration: Minutes,
    half_time: HalfTime,
) -> Bar {
    let uptake = half_time.uptake(duration.elapsed());
    initial + Bar(scale((inspired - initial).0, uptake))
}

pub(crate) fn schreiner_tension(
    initial: Bar,
    start: Bar,
    end: Bar,
    duration: Minutes,
    half_time: HalfTime,
) -> Bar {
    let ramp = half_time.ramp_uptake(duration.elapsed());
    haldane_tension(initial, start, duration, half_time) + Bar(scale((end - start).0, ramp))
}
```

### `Figures`, `nitrogenC`, `nitrogenB`, `nitrogenA`, `heliumC`, `heliumA`, `nitrogenFigures`, `heliumFigures`, `Figures.millis`, `Figures.aFx`, `Figures.bFx`

**Calculation.** The published coefficients. **Check these against Bühlmann's tables**, not against the code. Half-times are in hundredths of a minute, so times 600 is milliseconds.

Lean, in [`Tables.lean`](DecoModel/Verification/Tables.lean), [`Blend.lean`](DecoModel/Verification/Blend.lean):

```lean
/-- One gas's figures as published: half-times in hundredths of a minute, `a` in
ten-thousandths of a bar and `b` in ten-thousandths. -/
structure Figures where
  halfTimes : List ℕ
  a : List ℕ
  b : List ℕ

/-- ZH-L16C nitrogen as published. -/
def nitrogenC : Figures where
  halfTimes := [500, 800, 1250, 1850, 2700, 3830, 5430, 7700, 10900, 14600, 18700, 23900, 30500,
    39000, 49800, 63500]
  a := [11696, 10000, 8618, 7562, 6200, 5043, 4410, 4000, 3750, 3500, 3295, 3065, 2835, 2610,
    2480, 2327]
  b := [5578, 6514, 7222, 7825, 8126, 8434, 8693, 8910, 9092, 9222, 9319, 9403, 9477, 9544,
    9602, 9653]

/-- ZH-L16B nitrogen as published. -/
def nitrogenB : Figures where
  halfTimes := [500, 800, 1250, 1850, 2700, 3830, 5430, 7700, 10900, 14600, 18700, 23900, 30500,
    39000, 49800, 63500]
  a := [11696, 10000, 8618, 7562, 6667, 5600, 4947, 4500, 4187, 3798, 3497, 3223, 2850, 2737,
    2523, 2327]
  b := [5578, 6514, 7222, 7825, 8126, 8434, 8693, 8910, 9092, 9222, 9319, 9403, 9477, 9544,
    9602, 9653]

/-- ZH-L16A nitrogen as published. -/
def nitrogenA : Figures where
  halfTimes := [400, 800, 1250, 1850, 2700, 3830, 5430, 7700, 10900, 14600, 18700, 23900, 30500,
    39000, 49800, 63500]
  a := [12599, 10000, 8618, 7562, 6667, 5933, 5282, 4701, 4187, 3798, 3497, 3223, 2971, 2737,
    2523, 2327]
  b := [5050, 6514, 7222, 7725, 8125, 8434, 8693, 8910, 9092, 9222, 9319, 9403, 9477, 9544,
    9602, 9653]

/-- ZH-L16B and C helium as published. -/
def heliumC : Figures where
  halfTimes := [188, 302, 472, 699, 1021, 1448, 2053, 2911, 4120, 5519, 7069, 9034, 11529, 14742,
    18824, 24003]
  a := [16189, 13830, 11919, 10458, 9220, 8205, 7305, 6502, 5950, 5545, 5333, 5189, 5181, 5176,
    5172, 5119]
  b := [4770, 5747, 6527, 7223, 7582, 7957, 8279, 8553, 8757, 8903, 8997, 9073, 9122, 9171,
    9217, 9267]

/-- ZH-L16A helium as published. -/
def heliumA : Figures where
  halfTimes := [151, 302, 472, 699, 1021, 1448, 2053, 2911, 4120, 5519, 7069, 9034, 11529, 14742,
    18824, 24003]
  a := [17424, 13830, 11919, 10458, 9220, 8205, 7305, 6502, 5950, 5545, 5333, 5189, 5181, 5176,
    5172, 5119]
  b := [4245, 5747, 6527, 7223, 7582, 7957, 8279, 8553, 8757, 8903, 8997, 9073, 9122, 9171,
    9217, 9267]

/-- The nitrogen figures of a variant. -/
def nitrogenFigures : deco_core.tables.Variant → Figures
  | .A => nitrogenA
  | .B => nitrogenB
  | .C => nitrogenC

/-- The helium figures of a variant. -/
def heliumFigures : deco_core.tables.Variant → Figures
  | .A => heliumA
  | .B => heliumC
  | .C => heliumC

/-- A compartment's half-time in whole milliseconds, from the published figure. -/
def Figures.millis (figures : Figures) (i : Fin 16) : ℕ := figures.halfTimes.getD i 0 * 600

/-- One published `a`, in steps of `2^-40` bar. -/
def Figures.aFx (figures : Figures) (i : Fin 16) : ℤ :=
  (figures.a.getD i 0 * 100 * 2 ^ 40 + 500000) / 1000000

/-- One published `b`, in steps of `2^-31`. -/
def Figures.bFx (figures : Figures) (i : Fin 16) : ℕ :=
  (figures.b.getD i 0 * 100 * 2 ^ 31 + 500000) / 1000000
```

Rust, in [`tables.rs`](../../src/tables.rs):

```rust
pub fn nitrogen(self) -> &'static GasTable {
    match self {
        Variant::A => &ZH_L16A_N2,
        Variant::B => &ZH_L16B_N2,
        Variant::C => &ZH_L16C_N2,
    }
}

pub fn helium(self) -> &'static GasTable {
    match self {
        Variant::A => &ZH_L16A_HE,
        Variant::B | Variant::C => &ZH_L16_HE,
    }
}
```

### `entryAt`, `totalFx`, `blendFx`, `blendedAFx`, `blendedBFx`

**Calculation.** `entryAt a i` is entry `i` of an array of 16. The coefficients are weighed by the two tensions.

Lean, in [`Library.lean`](DecoModel/Verification/Library.lean), [`Reference.lean`](DecoModel/Verification/Reference.lean), [`FixedCeiling.lean`](../lean/DecoSpec/FixedCeiling.lean):

```lean
/-- One compartment's entry of a per-compartment array. -/
def entryAt {α : Type} (a : Array α 16#usize) (i : Fin 16) : α :=
  a.val[i.val]'(by have := a.property; have := i.isLt; simp at *)

/-- The tension a compartment is judged at, both gases together. -/
def totalFx (t : deco_core.tissue.Tissues) (i : Fin 16) : ℤ :=
  (entryAt t.n2 i).val + (entryAt t.he i).val

/-- `blend`, for either coefficient. -/
def blendFx (n he xN xHe : ℤ) : ℤ :=
  if he ≤ 0 then xN
  else if n ≤ 0 then xHe
  else xN + scaleFx (xHe - xN) (shareFx he.natAbs (n + he).natAbs)

/-- The blended `a` of a compartment. -/
def blendedAFx (t : deco_core.tissue.Tissues) (v : deco_core.tables.Variant) (i : Fin 16) : ℤ :=
  DecoSpec.blendFx (entryAt t.n2 i).val (entryAt t.he i).val ((nitrogenFigures v).aFx i)
    ((heliumFigures v).aFx i)

/-- The blended `b` of a compartment. -/
def blendedBFx (t : deco_core.tissue.Tissues) (v : deco_core.tables.Variant) (i : Fin 16) : ℕ :=
  (DecoSpec.blendFx (entryAt t.n2 i).val (entryAt t.he i).val ((nitrogenFigures v).bFx i)
    ((heliumFigures v).bFx i)).toNat
```

Rust, in [`tissue.rs`](../../src/tissue.rs):

```rust
fn blend(&self, i: usize, for_n2: i64, for_he: i64) -> i64 {
    let n2 = entry(&self.n2, i, Bar::ZERO);
    let he = entry(&self.he, i, Bar::ZERO);
    blend(n2, he, for_n2, for_he)
}

pub(crate) fn blended_a_internal(&self, i: usize, variant: Variant) -> Bar {
    // A missing entry reads as the strictest coefficient.
    let a_n2 = entry(&variant.nitrogen().a, i, Bar::ZERO);
    let a_he = entry(&variant.helium().a, i, Bar::ZERO);
    Bar(self.blend(i, a_n2.0, a_he.0))
}

pub(crate) fn blended_b_internal(&self, i: usize, variant: Variant) -> Fraction {
    let b_n2 = entry(&variant.nitrogen().b, i, Fraction::ONE);
    let b_he = entry(&variant.helium().b, i, Fraction::ONE);
    let mixed = self.blend(i, i64::from(b_n2.to_bits()), i64::from(b_he.to_bits()));
    Fraction::from_bits(u32::try_from(mixed).unwrap_or(u32::MAX))
}
```

### `factorFx`, `fineDown`, `fineUp`, `timesFx`

**Calculation.** The gradient factor on the line from GF Low at the reference to GF High at the surface.

Lean, in [`FixedCeiling.lean`](../lean/DecoSpec/FixedCeiling.lean):

```lean
/-- `FactorLine::new` and `FactorLine::at`: the gradient factor at `p` search
steps, with 31 fractional bits. -/
def factorFx (low high : ℕ) (reference surface : ℤ) (p : ℕ) : ℕ :=
  let low := if surface < reference then low else high
  let s := fineDown surface
  let r := fineUp reference
  let span := max (r - s) 1
  let shift := 32 - Nat.size span
  let reciprocal := min (2 ^ 63 / (span * 2 ^ shift)) (2 ^ 32 - 1)
  if p ≤ s then high
  else
    let along := timesFx ((r - p) * 2 ^ shift) reciprocal
    if low ≤ high then low + (high - low) * along / 2 ^ 32
    else low - (low - high) * along / 2 ^ 32

/-- `steps_down` and `steps_up`: a pressure in search steps. -/
def fineDown (x : ℤ) : ℕ := x.toNat / 2 ^ 13
def fineUp (x : ℤ) : ℕ := fineDown (x + (2 ^ 13 - 1))

/-- `times`: a product with a number of 31 fractional bits, rounded down. -/
def timesFx (a b : ℕ) : ℕ := a * b / 2 ^ 31
```

Rust, in [`ceiling.rs`](../../src/ceiling.rs):

```rust
pub(crate) fn new(factors: GradientFactors, reference: Bar, surface: Bar) -> Self {
    let low = if reference > surface {
        factors.low()
    } else {
        factors.high()
    };
    let (surface, reference) = (steps_down(surface), steps_up(reference));
    let span = reference.saturating_sub(surface).max(1);
    let shift = span.leading_zeros();
    let reciprocal = (1_u64 << 63)
        .checked_div(u64::from(span << shift))
        .and_then(|value| u32::try_from(value).ok())
        .unwrap_or(u32::MAX);
    debug_assert!(
        reciprocal >= 1 << 31,
        "the shifted span has its top bit set"
    );
    FactorLine {
        surface,
        reference,
        reciprocal,
        shift,
        low,
        high: factors.high(),
    }
}

pub(crate) fn at(&self, pressure: u32) -> u32 {
    let (low, high) = (self.low.to_bits(), self.high.to_bits());
    if pressure <= self.surface {
        return high;
    }
    let risen = self.reference.saturating_sub(pressure);
    // Below the span, so the shifted value still fits 32 bits.
    let along = times(risen << self.shift, self.reciprocal);
    // `along` has 32 fractional bits.
    let part = |change: u32| (u64::from(change).wrapping_mul(u64::from(along)) >> 32) as u32;
    let factor = if high >= low {
        low.wrapping_add(part(high.wrapping_sub(low)))
    } else {
        low.wrapping_sub(part(low.wrapping_sub(high)))
    };
    debug_assert!(
        factor >= low.min(high) && factor <= low.max(high),
        "the factor lies between the two settings"
    );
    factor
}
```

### `allowedFx`, `halveFx`, `ceilingFx`

**Calculation.** Halving finds the shallowest pressure whose allowance covers the tension, to `2^-27` bar, on the deeper side.

Lean, in [`FixedCeiling.lean`](../lean/DecoSpec/FixedCeiling.lean):

```lean
/-- The allowance as the search computes it, in search steps. The code's `slope`
fits 32 bits for `b` of at least two fifths. -/
def allowedFx (low high : ℕ) (reference surface a : ℤ) (b mid : ℕ) : ℕ :=
  let slope := divideByShare (2 ^ 31) b - 2 ^ 31
  let room := min (fineDown a + timesFx mid slope) (2 ^ 32 - 1)
  min (mid + timesFx room (factorFx low high reference surface mid)) (2 ^ 32 - 1)

/-- `halve`: the half of a bracket the answer is in. -/
def halveFx (tension : ℕ) (allowed : ℕ → ℕ) (bracket : ℕ × ℕ) : ℕ × ℕ :=
  let mid := bracket.1 + (bracket.2 - bracket.1) / 2
  if allowed mid < tension then (mid, bracket.2) else (bracket.1, mid)

/-- `compartment_ceiling`. -/
def ceilingFx (low high : ℕ) (reference surface tension a : ℤ) (b : ℕ) : ℤ :=
  ((halveFx (fineUp tension) (allowedFx low high reference surface a b))^[31]
    (0, fineUp tension)).2 * 2 ^ 13
```

Rust, in [`ceiling.rs`](../../src/ceiling.rs):

```rust
pub(crate) fn compartment_ceiling(line: &FactorLine, tension: Bar, a: Bar, b: Fraction) -> Bar {
    let tension = steps_up(tension);
    let intercept = steps_down(a);
    // The M-value's slope less one. Published `b` is over 0.4, so it is
    // under two and fits.
    let slope = divide_by_share(1 << 31, b).saturating_sub(1 << 31);
    let slope = u32::try_from(slope).unwrap_or(0);
    // A compartment never needs more pressure than the gas it is holding.
    let (mut lo, mut hi) = (0_u32, tension);
    for _ in 0..ITERATIONS {
        let mid = middle(lo, hi);
        let room = intercept.saturating_add(times(mid, slope));
        let allowed = mid.saturating_add(times(room, line.at(mid)));
        (lo, hi) = halve(lo, hi, allowed < tension);
    }
    debug_assert!(lo <= hi && hi <= tension, "the bracket only closes");
    Bar(i64::from(hi) << DROPPED)
}

pub(crate) fn halve(lo: u32, hi: u32, too_shallow: bool) -> (u32, u32) {
    if too_shallow {
        (middle(lo, hi), hi)
    } else {
        (lo, middle(lo, hi))
    }
}
```

### `ceilingPressureFx`, `ceilingPressureOf`, `ceilingOf`

**Calculation.** The deepest of the 16 ceilings, as a pressure and as a depth.

Lean, in [`Reference.lean`](DecoModel/Verification/Reference.lean), [`Depth.lean`](DecoModel/Verification/Depth.lean):

```lean
/-- `ceiling_pressure`: the highest ceiling of the 16 compartments, and no less
than zero. -/
def ceilingPressureFx (low high : ℕ) (reference surface : ℤ) (T a : Fin 16 → ℤ) (b : Fin 16 → ℕ) :
    ℤ :=
  Finset.univ.fold max 0 fun i => DecoSpec.ceilingFx low high reference surface (T i) (a i) (b i)

/-- The model's ceiling as an absolute pressure. -/
def ceilingPressureOf (m : deco_core.model.DecoModel) : ℤ :=
  ceilingPressureFx m.gradient_factors.low.val m.gradient_factors.high.val (referenceFx m)
    m.environment.surface_pressure.val (totalFx m.tissues) (blendedAFx m.tissues m.variant)
    (blendedBFx m.tissues m.variant)

/-- The model's ceiling as a depth, in micrometres. -/
def ceilingOf (m : deco_core.model.DecoModel) : ℤ :=
  ceilingAtFx m.environment.surface_pressure.val m.environment.meters_per_bar.val.toNat
    (ceilingPressureOf m)
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn ceiling_pressure(&self) -> Bar {
    let surface = self.environment.surface_pressure();
    let reference = self.effective_reference();
    let line = FactorLine::new(self.gradient_factors, reference, surface);
    let mut worst = Bar::ZERO;
    for i in 0..COMPARTMENTS {
        worst = worst.max(compartment_ceiling(
            &line,
            self.tissues.tension_internal(i),
            self.tissues.blended_a_internal(i, self.variant),
            self.tissues.blended_b_internal(i, self.variant),
        ));
    }
    worst
}

pub fn ceiling(&self) -> Meters {
    self.environment.ceiling_at(self.ceiling_pressure())
}
```

### `referenceValue`, `referenceFx`

**Calculation.** The surface pressure stands in where there is no reference.

Lean, in [`Reference.lean`](DecoModel/Verification/Reference.lean):

```lean
/-- A stored reference as a number of steps. -/
def referenceValue (r : core.option.Option deco_core.units.Bar) : Option ℤ :=
  _root_.Option.map (fun b : deco_core.units.Bar => b.val) r

/-- `effective_reference`. -/
def referenceFx (m : deco_core.model.DecoModel) : ℤ :=
  (referenceValue m.gradient_reference).getD m.environment.surface_pressure.val
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn effective_reference(&self) -> Bar {
    self.gradient_reference
        .unwrap_or(self.environment.surface_pressure())
}
```

### `surfaceAllowedFx`, `owesFx`

**Calculation.** Whether some compartment holds more than GF High allows at the surface.

Lean, in [`Reference.lean`](DecoModel/Verification/Reference.lean):

```lean
/-- `m_value_internal` at the surface, less the surface, times GF High, back on the
surface: the tension `owes_at_surface` allows. -/
def surfaceAllowedFx (surface : ℤ) (high : ℕ) (a : ℤ) (b : ℕ) : ℤ :=
  surface + DecoSpec.portionFx (a + DecoSpec.divideByShare surface b - surface) high

/-- `owes_at_surface`: some compartment holds more than GF High allows there. -/
def owesFx (surface : ℤ) (high : ℕ) (T a : Fin 16 → ℤ) (b : Fin 16 → ℕ) : Bool :=
  decide (∃ i, surfaceAllowedFx surface high (a i) (b i) < T i)
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn owes_at_surface(&self) -> bool {
    let surface = self.environment.surface_pressure();
    let high = self.gradient_factors.high();
    let mut owes = false;
    for i in 0..COMPARTMENTS {
        let limit = self.tissues.m_value_internal(i, surface, self.variant);
        let allowed = surface + Bar(portion((limit - surface).0, high));
        owes |= self.tissues.tension_internal(i) > allowed;
    }
    owes
}
```

### `gfLowCeilingFx`, `deepestFx`, `refreshFx`

**Calculation.** The reference only gets deeper while decompression is owed, and is dropped once none is.

Lean, in [`FixedCeiling.lean`](../lean/DecoSpec/FixedCeiling.lean):

```lean
/-- One compartment's GF Low ceiling in `refresh_gradient_reference`. -/
def gfLowCeilingFx (low : ℕ) (tension a : ℤ) (b : ℕ) : ℤ :=
  let above := tension - portionFx a low
  let bottom := b + (portionFx ((2 ^ 31 - b : ℕ) : ℤ) low).toNat
  min (divideByShare (portionFx above b) bottom : ℤ) tension

/-- `deepest` in `refresh_gradient_reference`. -/
def deepestFx {m : ℕ} (low : ℕ) (surface : ℤ) (tension a : Fin m → ℤ) (b : Fin m → ℕ) : ℤ :=
  (Finset.univ : Finset (Fin m)).fold max surface fun i =>
    gfLowCeilingFx low (tension i) (a i) (b i)

/-- One refresh. `owes` is `owes_at_surface`. -/
def refreshFx {m : ℕ} (low : ℕ) (surface : ℤ) (tension a : Fin m → ℤ) (b : Fin m → ℕ)
    (owes : Bool) (previous : Option ℤ) : Option ℤ :=
  let deepest := deepestFx low surface tension a b
  let deepened :=
    if surface < deepest then
      match previous with
      | some existing => if existing < deepest then some deepest else some existing
      | none => some deepest
    else previous
  if owes then deepened else none
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn refresh_gradient_reference(&mut self) {
    let gf_low = self.gradient_factors.low();
    let surface = self.environment.surface_pressure();
    let previous = self.gradient_reference;
    let mut deepest = surface;

    for i in 0..COMPARTMENTS {
        let a = self.tissues.blended_a_internal(i, self.variant);
        let b = self.tissues.blended_b_internal(i, self.variant);
        // Solving M_gf(P) = tension for P with a fixed GF Low, which is
        // linear and so has a closed form:
        // (tension - gf a) / (1 - gf + gf / b), top and bottom times b.
        // The bottom is b + gf (1 - b): from b, at least 0.4, up to one.
        let above = self.tissues.tension_internal(i) - Bar(portion(a.0, gf_low));
        let rest = portion(i64::from(b.complement().to_bits()), gf_low);
        let bottom = i64::from(b.to_bits()).saturating_add(rest);
        let bottom = Fraction::from_bits(u32::try_from(bottom).unwrap_or(0));
        let p = Bar(divide_by_share(portion(above.0, b), bottom));
        // Never deeper than the gas held, which is where GF Low 0 puts it.
        deepest = deepest.max(p.min(self.tissues.tension_internal(i)));
    }

    if deepest > surface {
        let deeper_than_existing = match self.gradient_reference {
            Some(existing) => deepest > existing,
            None => true,
        };
        if deeper_than_existing {
            self.gradient_reference = Some(deepest);
        }
    }
    if !self.owes_at_surface() {
        self.gradient_reference = None;
    }
    debug_assert!(
        previous.is_none_or(|old| { self.gradient_reference.is_none_or(|new| new >= old) }),
        "the gradient reference deepens or is cleared"
    );
}
```

## Oxygen clocks

### `limitFx`, `tableFx`, `millibarFx`, `cnsNodes`

**Calculation.** **Check `cnsNodes` against the NOAA table.** The entries are millibar and minutes.

Lean, in [`FixedOxygenLimit.lean`](../lean/DecoSpec/FixedOxygenLimit.lean):

```lean
/-- `interpolate`, for a pressure of at least half a bar. -/
def limitFx : List (ℕ × ℕ) → ℤ → ℤ
  | [], _ => 0
  | a :: rest, p => if p ≤ millibarFx a.1 then 60000 * a.2 else tableFx a rest p

/-- `interpolate` past its first entry `a`, in milliseconds. -/
def tableFx (a : ℕ × ℕ) : List (ℕ × ℕ) → ℤ → ℤ
  | [], _ => 60000 * a.2
  | b :: rest, p =>
    if p ≤ millibarFx b.1 then
      cnsInterpFx (millibarFx a.1) (60000 * a.2) (millibarFx b.1) (60000 * b.2) p
    else tableFx b rest p

/-- `Bar::from_millibar`. -/
def millibarFx (mb : ℕ) : ℤ := ((mb * 2 ^ 40 + 500) / 1000 : ℕ)

/-- `CNS_LIMITS`: millibar and minutes. -/
def cnsNodes : List (ℕ × ℕ) :=
  [(600, 720), (700, 570), (800, 450), (900, 360), (1000, 300), (1100, 240), (1200, 210),
    (1300, 180), (1400, 150), (1500, 120), (1600, 45)]
```

Rust, in [`oxygen.rs`](../../src/oxygen.rs):

```rust
pub fn cns_limit_minutes(ppo2: Bar) -> Option<Minutes> {
    interpolate(&CNS_LIMITS, ppo2)
}

fn interpolate(table: &[(Bar, Minutes)], ppo2: Bar) -> Option<Minutes> {
    if ppo2 < CNS_FLOOR {
        return None;
    }
    let first = *table.first()?;
    if ppo2 <= first.0 {
        return Some(first.1);
    }
    let index = first_at_or_above(table, ppo2);
    let previous = *table.get(index.saturating_sub(1))?;
    match table.get(index) {
        Some(&next) => Some(between_entries(previous, next, ppo2)),
        // Beyond the end of the table.
        None => Some(previous.1),
    }
}
```

### `cnsClockLimitFx`, `continuationFx`

**Calculation.** Past the end of the table, at 1.6 bar, the limit goes on falling, down to one second.

Lean, in [`FixedOxygenClock.lean`](../lean/DecoSpec/FixedOxygenClock.lean):

```lean
/-- `cns_clock_limit_minutes`, in milliseconds, for a pressure of at least half a
bar. -/
def cnsClockLimitFx (p : ℤ) : ℤ :=
  if p ≤ tableEndFx then limitFx cnsNodes p
  else max (continuationFx (min (p - tableEndFx) (2 * 2 ^ 40))) 1000

/-- The continuation past the table, in milliseconds and before the floor, `β`
steps of `2^-40` bar past the end. -/
def continuationFx (β : ℤ) : ℤ :=
  let steps := β * 2 ^ 16
  ((2700000 * exp2Fx (-(steps * 14 + scaleFx steps cnsFallFx)) + 2 ^ 31) / 2 ^ 32 : ℕ)
```

Rust, in [`oxygen.rs`](../../src/oxygen.rs):

```rust
pub fn cns_clock_limit_minutes(ppo2: Bar) -> Option<Minutes> {
    let table = cns_limit_minutes(ppo2)?;
    let &(last_pressure, last_limit) = CNS_LIMITS.last()?;
    if ppo2 <= last_pressure {
        return Some(table);
    }
    // The shortest limit is reached within a bar; past two, stop counting.
    let beyond = (ppo2 - last_pressure).min(Bar::from_millibar(2000));
    // 45 * (45 / 120)^(beyond / 0.1 bar), as a power of two.
    let steps = beyond.0.saturating_mul(1 << 16);
    let halvings = steps
        .saturating_mul(14)
        .saturating_add(scale(steps, CNS_FALL_FRACTION));
    let left = exp2(halvings.saturating_neg());
    let millis = mul_shift(last_limit.elapsed(), left, 32);
    let limit = Minutes(i64::try_from(millis).unwrap_or(0));
    debug_assert!(limit <= last_limit, "past the table the limit only falls");
    Some(limit.max(CNS_SHORTEST_LIMIT))
}
```

### `cnsRecoveryFx`

**Calculation.** A 90 minute half-time.

Lean, in [`FixedOxygen.lean`](../lean/DecoSpec/FixedOxygen.lean):

```lean
/-- `decay_cns_unchecked`, with the 90 minute half-time in milliseconds. -/
def cnsRecoveryFx (current : ℤ) (t : ℕ) : ℤ := current - scaleFx current (uptakeOf t 5400000)
```

Rust, in [`oxygen.rs`](../../src/oxygen.rs):

```rust
pub(crate) fn decay_cns_unchecked(&mut self, elapsed: Minutes) {
    // 5.4 million, well inside `u32`; `try_from` is not const.
    const CLOCK: HalfTime = HalfTime::from_millis(CNS_HALF_TIME.as_millis() as u32);
    let recovered = CLOCK.uptake(elapsed.elapsed());
    self.cns_fraction -= Scalar(scale(self.cns_fraction.0, recovered));
}
```

### `otuDoseFx`, `otuRateFx`

**Calculation.** The usual power law with exponent 0.83.

Lean, in [`FixedOxygenDose.lean`](../lean/DecoSpec/FixedOxygenDose.lean):

```lean
/-- `otu_dose`, for a duration in milliseconds. -/
def otuDoseFx (excess t : ℕ) : ℕ :=
  min (divideWide (t * (otuRateFx excess * 2 ^ 8)) 60000) (2 ^ 63 - 1)

/-- The rate in units a minute, as a count of `2^-32`. The excess pressure is a
count of `2^-40` bar and the kernel reads it as one of `2^-32`; dividing by half a
bar doubles it. Together that takes seven off the logarithm. -/
def otuRateFx (excess : ℕ) : ℕ := exp2Fx (scaleFx (log2Fx excess - 7 * 2 ^ 56) otuExponentFx)
```

Rust, in [`oxygen.rs`](../../src/oxygen.rs):

```rust
fn otu_dose(excess: Bar, duration: Minutes) -> Scalar {
    // The kernel reads its argument with 32 fractional bits and this has 40;
    // dividing by a half bar then doubles it. Together that is 2^-7.
    let Some(log) = log2(excess.0.max(0).unsigned_abs()) else {
        return Scalar::ZERO;
    };
    let rate = exp2(scale(log.saturating_sub(7 << 56), OTU_EXPONENT));
    debug_assert!(rate < 1 << 56, "16 bar of oxygen is 18 units a minute");
    // Milliseconds times 40 fractional bits, over a minute.
    let (high, low) = mul_wide(duration.elapsed(), rate.saturating_mul(1 << 8));
    let dose = fixed::divide_wide(high, low, 60_000);
    Scalar(i64::try_from(dose).unwrap_or(i64::MAX))
}
```

### `cnsStepFx`, `otuStepFx`, `satAdd`, `oxygenFloorFx`

**Calculation.** At or under half a bar the CNS clock recovers and the OTU count stays.

Lean, in [`FixedOxygenRun.lean`](../lean/DecoSpec/FixedOxygenRun.lean):

```lean
/-- What an exposure does to the CNS clock. -/
def cnsStepFx (p : ℤ) (t : ℕ) (clock : ℤ) : ℤ :=
  if p ≤ oxygenFloorFx then cnsRecoveryFx clock t
  else if t = 0 then clock
  else satAdd clock (quotientFx t (cnsClockLimitFx p).toNat)

/-- What an exposure does to the OTU count. -/
def otuStepFx (p : ℤ) (t : ℕ) (clock : ℤ) : ℤ :=
  if t = 0 ∨ p ≤ oxygenFloorFx then clock
  else satAdd clock (otuDoseFx (p - oxygenFloorFx).toNat t)

/-- An addition that stops at the top of an `i64`. -/
def satAdd (a b : ℤ) : ℤ := min (a + b) (2 ^ 63 - 1)

/-- Half a bar, `CNS_FLOOR`. -/
def oxygenFloorFx : ℤ := 2 ^ 39
```

Rust, in [`oxygen.rs`](../../src/oxygen.rs):

```rust
pub(crate) fn expose_unchecked(&mut self, ppo2: Bar, duration: Minutes) {
    self.accumulate_unchecked(ppo2, duration);
    // The clock recovers only while it is not being charged.
    if ppo2 <= CNS_FLOOR {
        self.decay_cns_unchecked(duration);
    }
}
```

### `slicesFx`, `sliceExposures`

**Calculation.** A move is charged in slices of 0.05 bar, each at the oxygen pressure in its middle.

Lean, in [`FixedOxygenDive.lean`](../lean/DecoSpec/FixedOxygenDive.lean):

```lean
/-- `oxygen_slices`, from the oxygen pressures at the two ends: one slice for each
0.05 bar, from 1 to 64. -/
def slicesFx (from_ to_ : ℤ) : ℕ :=
  min (max (((to_ - from_).natAbs + ((millibarFx 50).toNat - 1)) / (millibarFx 50).toNat) 1) 64

/-- `charge_slices`: the exposures of a depth change from the stored pressure `a`
to `b`, over a real one from `x` to `y`. -/
noncomputable def sliceExposures (f : ℤ → ℤ) (F : ℝ → ℝ) (a b : ℤ) (x y : ℝ) (t : ℕ) :
    List Exposure :=
  let n := slicesFx (f a) (f b)
  (List.range n).map fun i : ℕ =>
    { stored := f (a + ((b - a) * (2 * i + 1)).tdiv (2 * n))
      real := F (x + (y - x) * ((2 * i + 1) / (2 * n)))
      t := t * (i + 1) / n - t * i / n }
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub(crate) fn oxygen_slices(from: Bar, to: Bar) -> u32 {
    let range = (to - from).0.saturating_abs();
    let whole = range.saturating_add(OXYGEN_SLICE.0.saturating_sub(1)) / OXYGEN_SLICE.0;
    let slices = u32::try_from(whole)
        .unwrap_or(MAX_OXYGEN_SLICES)
        .clamp(1, MAX_OXYGEN_SLICES);
    debug_assert!(
        (1..=MAX_OXYGEN_SLICES).contains(&slices),
        "a leg is charged in a bounded number of slices"
    );
    slices
}

fn charge_slices(
    oxygen: &mut OxygenExposure,
    (from, to): (Bar, Bar),
    duration: Minutes,
    ppo2: impl Fn(Bar) -> Bar,
) {
    let slices = i64::from(oxygen_slices(ppo2(from), ppo2(to)));
    // The slices share the milliseconds out, so that none is lost.
    let until = |i: i64| {
        duration
            .0
            .saturating_mul(i)
            .checked_div(slices)
            .unwrap_or(0)
    };
    let twice = slices.saturating_mul(2);
    for i in 0..slices {
        let middle = i.saturating_mul(2).saturating_add(1);
        let along = (to - from).0.saturating_mul(middle).checked_div(twice);
        let ambient = from + Bar(along.unwrap_or(0));
        let slice = until(i.saturating_add(1)).saturating_sub(until(i));
        oxygen.expose_unchecked(ppo2(ambient), Minutes(slice));
    }
    debug_assert!(
        until(slices) == duration.0 || duration.0 > i64::MAX / 64,
        "no time is lost"
    );
}
```

## The loop

### `loopPpo2Fx`

**Calculation.** The setpoint, but no more than the ambient pressure and no less than the diluent gives.

Lean, in [`FixedOxygenDive.lean`](../lean/DecoSpec/FixedOxygenDive.lean):

```lean
/-- `Rebreather::loop_ppo2`. -/
def loopPpo2Fx (sp : ℤ) (o2 : ℕ) (ambient : ℤ) : ℤ :=
  if o2 = 2 ^ 31 then ambient else max (min sp ambient) (portionFx ambient o2)
```

Rust, in [`ccr.rs`](../../src/ccr.rs):

```rust
pub(crate) fn loop_ppo2(&self, ambient: Bar) -> Bar {
    if self.diluent.inert() == Fraction::ZERO {
        return ambient;
    }
    self.setpoint.min(ambient).max(self.diluent.ppo2(ambient))
}
```

### `shallowCutFx`, `deepCutFx`

**Calculation.** Where the loop is all oxygen, and where it is plain diluent.

Lean, in [`FixedLoop.lean`](../lean/DecoSpec/FixedLoop.lean):

```lean
/-- `oxygen_only_below`. -/
def shallowCutFx (sp : ℤ) : ℤ := sp + vapourFx

/-- `diluent_only_above`. A quotient past an `i64` is capped, as in the code;
the code's sum is then capped too, which no pressure can tell apart. -/
def deepCutFx (sp : ℤ) (o2 : ℕ) : ℤ := min (divideByShare sp o2 : ℤ) (2 ^ 63 - 1) + vapourFx
```

Rust, in [`ccr.rs`](../../src/ccr.rs):

```rust
pub(crate) fn oxygen_only_below(&self) -> Bar {
    self.setpoint + Bar::WATER_VAPOUR
}

pub(crate) fn diluent_only_above(&self) -> Bar {
    Bar(divide_by_share(self.setpoint.0, self.diluent.o2())) + Bar::WATER_VAPOUR
}
```

### `loopDrive`, `heliumShare`

**Calculation.** The pressure to take off for oxygen, and each inert gas's share of the rest.

Lean, in [`FixedLoop.lean`](../lean/DecoSpec/FixedLoop.lean):

```lean
/-- `Rebreather::drive_at` for one gas: the pressure to take off, and the gas's
share of what is left. -/
def loopDrive (sp : ℤ) (o2 he : ℕ) (helium : Bool) (ambient : ℤ) : ℤ × ℕ :=
  if o2 = 2 ^ 31 ∨ ambient ≤ shallowCutFx sp then (0, 0)
  else if deepCutFx sp o2 ≤ ambient then (0, gasShare helium o2 he)
  else (sp, gasShare helium 0 (heliumShare o2 he))

/-- `Rebreather::helium_share`. -/
def heliumShare (o2 he : ℕ) : ℕ := toShare (shareFx he (2 ^ 31 - o2))
```

Rust, in [`ccr.rs`](../../src/ccr.rs):

```rust
pub(crate) fn drive_at(&self, ambient: Bar) -> (Bar, Gas) {
    if self.diluent.inert() == Fraction::ZERO || ambient <= self.oxygen_only_below() {
        return (Bar::ZERO, Gas::OXYGEN);
    }
    if ambient >= self.diluent_only_above() {
        return (Bar::ZERO, self.diluent);
    }
    let gas = Gas::new_unchecked(Fraction::ZERO, self.helium_share());
    (self.setpoint, gas)
}

fn helium_share(&self) -> Fraction {
    to_share(share(
        u64::from(self.diluent.he().to_bits()),
        u64::from(self.diluent.inert().to_bits()),
    ))
}
```

### `loopGasFx`

**Calculation.** The mix a loop stop reports.

Lean, in [`Stops.lean`](DecoModel/Verification/Stops.lean):

```lean
/-- The oxygen and helium a loop holds at a pressure above zero. -/
def loopGasFx (sp : ℤ) (o2 he : ℕ) (ambient : ℤ) : ℕ × ℕ :=
  if o2 = 2 ^ 31 then (2 ^ 31, 0)
  else
    let oxygen := max (DecoSpec.toShare (DecoSpec.shareFx sp.natAbs ambient.natAbs)) o2
    (oxygen, (DecoSpec.portionFx (2 ^ 31 - oxygen) (DecoSpec.heliumShare o2 he)).toNat)
```

Rust, in [`ccr.rs`](../../src/ccr.rs):

```rust
fn loop_gas_internal(&self, ambient: Bar) -> Gas {
    if ambient <= Bar::ZERO {
        return self.diluent;
    }
    let diluent_o2 = self.diluent.o2();
    let held = share(self.setpoint.0.unsigned_abs(), ambient.0.unsigned_abs());
    let fraction_o2 = to_share(held).max(diluent_o2);
    let diluent_inert = self.diluent.inert();
    if diluent_inert == Fraction::ZERO {
        return Gas::OXYGEN;
    }

    // What the oxygen leaves is split in the diluent's proportions.
    let inert = i64::from(fraction_o2.complement().to_bits());
    let he = crate::fixed::portion(inert, self.helium_share());
    debug_assert!(
        fraction_o2 >= diluent_o2 && he <= inert,
        "loop oxygen stays between the diluent's and pure oxygen"
    );
    Gas::new_unchecked(
        fraction_o2,
        Fraction::from_bits(u32::try_from(he).unwrap_or(0)),
    )
}
```

### `loopHold`, `loopPiece`

**Calculation.** A piece uses one line for its whole length, picked at its middle.

Lean, in [`FixedLegRun.lean`](../lean/DecoSpec/FixedLegRun.lean), [`FixedLeg.lean`](../lean/DecoSpec/FixedLeg.lean):

```lean
/-- `hold_loop_unchecked` for one gas. -/
def loopHold (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (P ambient : ℤ) (t : ℕ) : ℤ :=
  let drive := loopDrive sp o2 he helium ambient
  fxStep P (inspiredFx (ambient - drive.1) drive.2) (inspiredFx (ambient - drive.1) drive.2) t h

/-- `loop_piece_unchecked` for one gas: the line picked at the middle, taken from
one end to the other. -/
def loopPiece (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (P p q : ℤ) (n : ℕ) : ℤ :=
  let drive := loopDrive sp o2 he helium (p + (q - p).tdiv 2)
  fxStep P (inspiredFx (p - drive.1) drive.2) (inspiredFx (q - drive.1) drive.2) n h
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn hold_loop_unchecked(&mut self, ambient: Bar, duration: Minutes, ccr: &Rebreather) {
    let (shift, gas) = ccr.drive_at(ambient);
    let driving = ambient - shift;
    self.tissues
        .constant_depth_unchecked(driving, gas, duration, self.variant);
    self.oxygen
        .expose_unchecked(ccr.loop_ppo2(ambient), duration);
}

fn loop_piece_unchecked(&mut self, from: Bar, to: Bar, duration: Minutes, ccr: &Rebreather) {
    let middle = from + Bar((to - from).0 / 2);
    let (shift, gas) = ccr.drive_at(middle);
    debug_assert!(duration >= Minutes::ZERO, "a piece of a leg takes time");
    self.tissues
        .transit_unchecked(from - shift, to - shift, gas, duration, self.variant);
    let ppo2 = |at| ccr.loop_ppo2(at);
    charge_slices(&mut self.oxygen, (from, to), duration, ppo2);
}
```

### `legPressure`, `cutTime`

**Calculation.** A cut is at the whole millisecond on its deep side.

Lean, in [`FixedLeg.lean`](../lean/DecoSpec/FixedLeg.lean):

```lean
/-- `leg_pressure_at`: the computed ambient pressure `s` milliseconds into a leg of
`t`. -/
def legPressure (a₁ a₂ : ℤ) (t s : ℕ) : ℤ := a₁ + scaleFx (a₂ - a₁) (shareFx s t)

/-- `leg_time_at`, with the caller's `max(since)`: the millisecond the leg is cut at
for a boundary `c`. -/
def cutTime (a₁ a₂ c : ℤ) (t since : ℕ) : ℕ :=
  let near : ℤ := scaleFx t (shareFx (c - a₁).natAbs (a₂ - a₁).natAbs)
  let deep : ℤ := if legPressure a₁ a₂ t near.toNat < c then
    near + (if a₁ < a₂ then 1 else -1) else near
  max (min (max deep 0).toNat t) since
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn leg_pressure_at(from: Bar, to: Bar, duration: Minutes, t: Minutes) -> Bar {
    from + Bar(scale((to - from).0, share(t.elapsed(), duration.elapsed())))
}

fn leg_time_at(from: Bar, to: Bar, duration: Minutes, p: Bar) -> Minutes {
    let passed = share((p - from).0.unsigned_abs(), (to - from).0.unsigned_abs());
    let near = Minutes(scale(duration.0, passed));
    let step = Minutes(if to > from { 1 } else { -1 });
    let deep_side = if leg_pressure_at(from, to, duration, near) < p {
        near + step
    } else {
        near
    };
    deep_side.non_negative().min(duration)
}
```

### `loopCut`, `loopRamp`, `loopCutExposures`, `loopLegExposures`

**Calculation.** The leg is cut at the two boundaries it crosses. The first two are for a tension, the others for the clocks.

Lean, in [`FixedLegRun.lean`](../lean/DecoSpec/FixedLegRun.lean), [`FixedOxygenDive.lean`](../lean/DecoSpec/FixedOxygenDive.lean):

```lean
/-- One turn of the loop over the cuts: the tension, the pressure reached and the
milliseconds gone by. -/
def loopCut (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (a₁ a₂ : ℤ) (t : ℕ) (state : ℤ × ℤ × ℕ)
    (cut : ℤ) : ℤ × ℤ × ℕ :=
  if (state.2.1 < cut ∧ cut < a₂) ∨ (cut < state.2.1 ∧ a₂ < cut) then
    let when_ := cutTime a₁ a₂ cut t state.2.2
    let reached := legPressure a₁ a₂ t when_
    (loopPiece sp o2 he helium h state.1 state.2.1 reached (when_ - state.2.2), reached, when_)
  else state

/-- `ramp_loop_unchecked` for one gas. -/
def loopRamp (sp : ℤ) (o2 he : ℕ) (helium : Bool) (h : ℕ) (P a₁ a₂ : ℤ) (t : ℕ) : ℤ :=
  if a₁ = a₂ then loopHold sp o2 he helium h P a₁ t
  else
    let cuts := if a₁ < a₂ then [shallowCutFx sp, deepCutFx sp o2]
      else [deepCutFx sp o2, shallowCutFx sp]
    let state := cuts.foldl (loopCut sp o2 he helium h a₁ a₂ t) (P, a₁, 0)
    loopPiece sp o2 he helium h state.1 state.2.1 a₂ (t - state.2.2)

/-- One turn of the loop over the cuts, as `loopCut`: the exposures so far, the
pressure reached and the milliseconds gone by. -/
noncomputable def loopCutExposures (f : ℤ → ℤ) (F : ℝ → ℝ) (a₁ a₂ : ℤ) (x y : ℝ) (t : ℕ)
    (state : List Exposure × ℤ × ℕ) (cut : ℤ) : List Exposure × ℤ × ℕ :=
  if (state.2.1 < cut ∧ cut < a₂) ∨ (cut < state.2.1 ∧ a₂ < cut) then
    let when_ := cutTime a₁ a₂ cut t state.2.2
    let reached := legPressure a₁ a₂ t when_
    (state.1 ++ sliceExposures f F state.2.1 reached (realLeg x y t state.2.2)
      (realLeg x y t when_) (when_ - state.2.2), reached, when_)
  else state

/-- `ramp_loop_unchecked`: a depth change on a loop with boundaries at `cs` and `cd`. -/
noncomputable def loopLegExposures (f : ℤ → ℤ) (F : ℝ → ℝ) (cs cd a₁ a₂ : ℤ) (x y : ℝ) (t : ℕ) :
    List Exposure :=
  if a₁ = a₂ then [{ stored := f a₁, real := F x, t := t }]
  else
    let cuts := if a₁ < a₂ then [cs, cd] else [cd, cs]
    let state := cuts.foldl (loopCutExposures f F a₁ a₂ x y t) ([], a₁, 0)
    state.1 ++ sliceExposures f F state.2.1 a₂ (realLeg x y t state.2.2) y (t - state.2.2)
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn ramp_loop_unchecked(&mut self, from: Bar, to: Bar, duration: Minutes, ccr: &Rebreather) {
    if from == to {
        self.hold_loop_unchecked(from, duration, ccr);
        return;
    }
    // The cuts, in the order the diver meets them.
    let (shallow, deep) = (ccr.oxygen_only_below(), ccr.diluent_only_above());
    let cuts = if to > from {
        [shallow, deep]
    } else {
        [deep, shallow]
    };
    let (mut at, mut since) = (from, Minutes::ZERO);
    for cut in cuts {
        let ahead = (cut > at && cut < to) || (cut < at && cut > to);
        if ahead {
            let when = leg_time_at(from, to, duration, cut).max(since);
            let reached = leg_pressure_at(from, to, duration, when);
            self.loop_piece_unchecked(at, reached, when - since, ccr);
            (at, since) = (reached, when);
        }
    }
    debug_assert!(
        at >= from.min(to) && at <= from.max(to),
        "the cuts taken lie on the leg"
    );
    self.loop_piece_unchecked(at, to, duration - since, ccr);
}
```

## Recording a dive

What the calls that change a model do.

### `Segment`, `segmentFx`, `Exposure`, `segmentExposures`

**Calculation.** One stay or move, on a gas or a loop: what it does to a tension, and the oxygen it is charged for. The field `real` is only for the error bounds.

Lean, in [`FixedDive.lean`](../lean/DecoSpec/FixedDive.lean), [`FixedOxygenRun.lean`](../lean/DecoSpec/FixedOxygenRun.lean), [`FixedOxygenDive.lean`](../lean/DecoSpec/FixedOxygenDive.lean):

```lean
/-- One segment of a dive. -/
inductive Segment
  | stay (depth : ℤ) (o2 he t : ℕ)
  | move (depth₁ depth₂ : ℤ) (o2 he t : ℕ)
  /-- A hold on a rebreather loop at setpoint `sp`, diluent `o2`/`he`. -/
  | loopStay (depth sp : ℤ) (o2 he t : ℕ)
  /-- A depth change on a rebreather loop. -/
  | loopMove (depth₁ depth₂ sp : ℤ) (o2 he t : ℕ)

/-- One segment as the code computes it. -/
def segmentFx (surface : ℤ) (mpb h : ℕ) (helium : Bool) : Segment → ℤ → ℤ
  | .stay d o2 he t, P =>
    let inspired := inspiredFx (ambientFx surface mpb d) (gasShare helium o2 he)
    fxStep P inspired inspired t h
  | .move d₁ d₂ o2 he t, P =>
    fxStep P (inspiredFx (ambientFx surface mpb d₁) (gasShare helium o2 he))
      (inspiredFx (ambientFx surface mpb d₂) (gasShare helium o2 he)) t h
  | .loopStay d sp o2 he t, P => loopHold sp o2 he helium h P (ambientFx surface mpb d) t
  | .loopMove d₁ d₂ sp o2 he t, P =>
    loopRamp sp o2 he helium h P (ambientFx surface mpb d₁) (ambientFx surface mpb d₂) t

/-- A stored exposure and the real one it stands for. -/
structure Exposure where
  /-- The stored oxygen pressure. -/
  stored : ℤ
  /-- The real one, in bar. -/
  real : ℝ
  /-- Milliseconds. -/
  t : ℕ

/-- The exposures the model charges for one segment of a dive, each with the real
pressure it stands for. -/
noncomputable def segmentExposures (surface : ℤ) (mpb : ℕ) : Segment → List Exposure
  | .stay d o2 _ t =>
    [{ stored := openPpo2Fx o2 (ambientFx surface mpb d)
       real := openPpo2 ((o2 : ℝ) / 2 ^ 31) (realAmbient surface mpb d), t := t }]
  | .move d₁ d₂ o2 _ t =>
    sliceExposures (openPpo2Fx o2) (openPpo2 ((o2 : ℝ) / 2 ^ 31)) (ambientFx surface mpb d₁)
      (ambientFx surface mpb d₂) (realAmbient surface mpb d₁) (realAmbient surface mpb d₂) t
  | .loopStay d sp o2 _ t =>
    [{ stored := loopPpo2Fx sp o2 (ambientFx surface mpb d)
       real := loopPpo2 ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31) (realAmbient surface mpb d), t := t }]
  | .loopMove d₁ d₂ sp o2 _ t =>
    loopLegExposures (loopPpo2Fx sp o2) (loopPpo2 ((sp : ℝ) / 2 ^ 40) ((o2 : ℝ) / 2 ^ 31))
      (shallowCutFx sp) (deepCutFx sp o2) (ambientFx surface mpb d₁) (ambientFx surface mpb d₂)
      (realAmbient surface mpb d₁) (realAmbient surface mpb d₂) t
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub(crate) fn record_unchecked(&mut self, depth: Meters, duration: Minutes, gas: Gas) {
    self.hold_unchecked(self.environment.ambient_at(depth), duration, gas);
}

pub(crate) fn record_transit_unchecked(
    &mut self,
    from: Meters,
    to: Meters,
    duration: Minutes,
    gas: Gas,
) {
    let from_p = self.environment.ambient_at(from);
    let to_p = self.environment.ambient_at(to);
    self.ramp_unchecked(from_p, to_p, duration, gas);
}
```

### `Stepped`, `AfterSegment`

**Outcome.** Every field of the model after a segment. Nothing is left out: the struct has these six.

Lean, in [`Model.lean`](DecoModel/Verification/Model.lean):

```lean
/-- What one segment leaves behind: `step` for each gas of each compartment, from
its half-time in milliseconds; both clocks over the exposures `l`; and the
reference refreshed from the new tensions. Everything else is as it was. -/
structure Stepped (m r : deco_core.model.DecoModel) (step : ℕ → Bool → ℤ → ℤ)
    (l : List DecoSpec.Exposure) : Prop where
  nitrogen : ∀ i, (entryAt r.tissues.n2 i).val =
    step ((nitrogenFigures m.variant).millis i) false (entryAt m.tissues.n2 i).val
  helium : ∀ i, (entryAt r.tissues.he i).val =
    step ((heliumFigures m.variant).millis i) true (entryAt m.tissues.he i).val
  cns : r.oxygen.cns_fraction.val =
    DecoSpec.runExposures (fun s => DecoSpec.cnsStepFx s.stored s.t) l m.oxygen.cns_fraction.val
  otu : r.oxygen.otu.val =
    DecoSpec.runExposures (fun s => DecoSpec.otuStepFx s.stored s.t) l m.oxygen.otu.val
  reference : referenceValue r.gradient_reference =
    DecoSpec.refreshFx m.gradient_factors.low.val m.environment.surface_pressure.val
      (totalFx r.tissues) (blendedAFx r.tissues m.variant) (blendedBFx r.tissues m.variant)
      (owesFx m.environment.surface_pressure.val m.gradient_factors.high.val (totalFx r.tissues)
        (blendedAFx r.tissues m.variant) (blendedBFx r.tissues m.variant))
      (referenceValue m.gradient_reference)
  environment : r.environment = m.environment
  variant : r.variant = m.variant
  factors : r.gradient_factors = m.gradient_factors

/-- `r` is `m` after one segment of a dive, as `DecoSpec` computes it. -/
def AfterSegment (m r : deco_core.model.DecoModel) (s : DecoSpec.Segment) : Prop :=
  Stepped m r (fun h helium => DecoSpec.segmentFx m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat h helium s)
    (DecoSpec.segmentExposures m.environment.surface_pressure.val
      m.environment.meters_per_bar.val.toNat s)
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn hold_unchecked(&mut self, ambient: Bar, duration: Minutes, gas: Gas) {
    self.tissues
        .constant_depth_unchecked(ambient, gas, duration, self.variant);
    self.oxygen.expose_unchecked(gas.ppo2(ambient), duration);
    self.refresh_gradient_reference();
}

fn ramp_unchecked(&mut self, from: Bar, to: Bar, duration: Minutes, gas: Gas) {
    self.tissues
        .transit_unchecked(from, to, gas, duration, self.variant);
    charge_slices(&mut self.oxygen, (from, to), duration, |at| gas.ppo2(at));
    self.refresh_gradient_reference();
}
```

### `Accepted`

**Condition.** The pressure at the depth is one the model takes.

Lean, in [`Model.lean`](DecoModel/Verification/Model.lean):

```lean
/-- The model accepts a depth: the pressure there is above zero and at most 16 bar. -/
def Accepted (m : deco_core.model.DecoModel) (d : deco_core.units.Meters) : Prop :=
  0 < DecoSpec.ambientFx m.environment.surface_pressure.val m.environment.meters_per_bar.val.toNat
      d.val ∧
    DecoSpec.ambientFx m.environment.surface_pressure.val m.environment.meters_per_bar.val.toNat
      d.val ≤ 2 ^ 44
```

Rust, in [`error.rs`](../../src/error.rs):

```rust
pub(crate) fn pressure(value: Bar, field: Field) -> Result<(), Error> {
    if value > Bar::ZERO && value <= Bar::MAX {
        Ok(())
    } else {
        Err(Error::InvalidInput(field))
    }
}
```

### `Recorded`, `Outcome`

**Outcome.** Either `Ok` and the model after the segment, or an error and the model as it was. `Refused` is given in each theorem, such as `record_spec`: look at it there. An error for any other reason is ruled out, except that the new model fails its own check.

Lean, in [`Model.lean`](DecoModel/Verification/Model.lean), [`Loop.lean`](DecoModel/Verification/Loop.lean):

```lean
/-- What a call that records a segment may do. It returns `Ok`, and the model is the
old one after the segment, or untouched if that took no time; or it returns an
error, and the model is untouched. `Refused` says when it may return an error. -/
def Recorded (m : deco_core.model.DecoModel) (s : DecoSpec.Segment) (Refused : Prop)
    (outcome : core.result.Result Unit deco_core.error.Error) (r : deco_core.model.DecoModel) :
    Prop :=
  (outcome = .Ok () ∧ ¬ Refused ∧ ModelValid r ∧
      ((s.duration = 0 ∧ r = m) ∨ (0 < s.duration ∧ AfterSegment m r s))) ∨
    ((∃ e, outcome = .Err e) ∧ r = m ∧
      (Refused ∨ ∃ next, AfterSegment m next s ∧ ¬ Holds next.tissues next.oxygen))

/-- What a call that records `t` milliseconds may do, when `After` says what a model is
like after them. `Recorded` is this for a segment of a dive. -/
def Outcome (m : deco_core.model.DecoModel) (After : deco_core.model.DecoModel → Prop) (t : ℕ)
    (Refused : Prop) (outcome : core.result.Result Unit deco_core.error.Error)
    (r : deco_core.model.DecoModel) : Prop :=
  (outcome = .Ok () ∧ ¬ Refused ∧ ModelValid r ∧ ((t = 0 ∧ r = m) ∨ (0 < t ∧ After r))) ∨
    ((∃ e, outcome = .Err e) ∧ r = m ∧
      (Refused ∨ ∃ next, After next ∧ ¬ Holds next.tissues next.oxygen))
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn record(
    &mut self,
    depth: Meters,
    duration: Minutes,
    gas: Gas,
) -> Result<(), crate::Error> {
    crate::error::nonnegative(depth.0, Field::Depth)?;
    crate::error::nonnegative(duration.0, Field::Duration)?;
    if duration == Minutes::ZERO {
        return Ok(());
    }
    crate::error::pressure(self.environment.ambient_at(depth), Field::Depth)?;
    debug_assert!(
        duration > Minutes::ZERO,
        "zero-length records returned early"
    );
    let mut next = *self;
    next.record_unchecked(depth, duration, gas);
    next.validate()?;
    *self = next;
    Ok(())
}

pub fn record_transit(
    &mut self,
    from: Meters,
    to: Meters,
    duration: Minutes,
    gas: Gas,
) -> Result<(), crate::Error> {
    crate::error::nonnegative(from.0, Field::FromDepth)?;
    crate::error::nonnegative(to.0, Field::ToDepth)?;
    crate::error::nonnegative(duration.0, Field::Duration)?;
    if duration == Minutes::ZERO {
        return if from == to {
            Ok(())
        } else {
            Err(crate::Error::InvalidInput(Field::Duration))
        };
    }
    crate::error::pressure(self.environment.ambient_at(from), Field::FromDepth)?;
    crate::error::pressure(self.environment.ambient_at(to), Field::ToDepth)?;
    debug_assert!(
        duration > Minutes::ZERO,
        "zero-length transits returned early"
    );
    let mut next = *self;
    next.record_transit_unchecked(from, to, duration, gas);
    next.validate()?;
    *self = next;
    Ok(())
}
```

### `Rested`

**Outcome.** A stay, and then no gradient reference.

Lean, in [`Constructors.lean`](DecoModel/Verification/Constructors.lean):

```lean
/-- `r` is `m` after a surface interval: a step, and then no gradient reference. -/
def Rested (m : deco_core.model.DecoModel) (step : ℕ → Bool → ℤ → ℤ)
    (l : List DecoSpec.Exposure) (r : deco_core.model.DecoModel) : Prop :=
  ∃ n, Stepped m n step l ∧ r = { n with gradient_reference := none }
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn surface_interval_at(
    &mut self,
    ambient: Bar,
    duration: Minutes,
    gas: Gas,
) -> Result<(), crate::Error> {
    crate::error::pressure(ambient, Field::AmbientPressure)?;
    crate::error::nonnegative(duration.0, Field::Duration)?;
    if duration == Minutes::ZERO {
        return Ok(());
    }
    debug_assert!(
        duration > Minutes::ZERO,
        "zero-length intervals returned early"
    );
    let mut next = *self;
    next.hold_unchecked(ambient, duration, gas);
    next.reset_gradient_reference();
    next.validate()?;
    *self = next;
    Ok(())
}
```

### `runDive`, `runExposures`, `AfterDive`

**Outcome.** Several segments, one call at a time.

Lean, in [`FixedDive.lean`](../lean/DecoSpec/FixedDive.lean), [`FixedOxygenRun.lean`](../lean/DecoSpec/FixedOxygenRun.lean), [`Loop.lean`](DecoModel/Verification/Loop.lean):

```lean
/-- Run a list of segments from a starting tension. -/
def runDive {α : Type} (step : Segment → α → α) : List Segment → α → α
  | [], T => T
  | s :: rest, T => runDive step rest (step s T)

/-- Run a list of exposures from a starting clock. -/
def runExposures {α : Type} (step : Exposure → α → α) : List Exposure → α → α
  | [], c => c
  | s :: rest, c => runExposures step rest (step s c)

/-- `r` is `m` after the segments of a dive, one call at a time. -/
inductive AfterDive : deco_core.model.DecoModel → List DecoSpec.Segment →
    deco_core.model.DecoModel → Prop
  | nil (m) : AfterDive m [] m
  | cons {m next r s rest} : AfterSegment m next s → AfterDive next rest r →
      AfterDive m (s :: rest) r
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn record(
    &mut self,
    depth: Meters,
    duration: Minutes,
    gas: Gas,
) -> Result<(), crate::Error> {
    crate::error::nonnegative(depth.0, Field::Depth)?;
    crate::error::nonnegative(duration.0, Field::Duration)?;
    if duration == Minutes::ZERO {
        return Ok(());
    }
    crate::error::pressure(self.environment.ambient_at(depth), Field::Depth)?;
    debug_assert!(
        duration > Minutes::ZERO,
        "zero-length records returned early"
    );
    let mut next = *self;
    next.record_unchecked(depth, duration, gas);
    next.validate()?;
    *self = next;
    Ok(())
}
```

## Settings

### `ConfigAccepted`

**Condition.** `validate_config_spec` proves that `validate` passes exactly these. 8500000000 is `MAX_STOP_DEPTH`, 8.5 km; 20160 is `MAX_STOP_MINUTES`, two weeks.

Lean, in [`Settings.lean`](DecoModel/Verification/Settings.lean):

```lean
/-- What `AscentConfig::validate` accepts. -/
structure ConfigAccepted (c : deco_core.plan.AscentConfig) : Prop where
  interval : 0 < c.stop_interval.val
  interval_max : c.stop_interval.val ≤ 8500000000
  rate : 0 < c.ascent_rate.val
  oxygen_pos : 0 < c.max_ppo2.val
  oxygen_max : c.max_ppo2.val ≤ 2 ^ 44
  last : 0 < c.last_stop.val
  last_max : c.last_stop.val ≤ 8500000000
  tolerance : 0 ≤ c.gas_switch_tolerance.val
  budget_pos : 0 < c.max_iterations.val
  budget : c.max_iterations.val ≤ 100000
  cap_pos : 0 < c.max_stop_minutes.val
  cap : c.max_stop_minutes.val ≤ 20160
  surfacing : ∀ r, c.surfacing_rate = some r → 0 < r.val
  zone_count : c.rate_zone_count.val ≤ 3
  breaks : c.break_on_minutes.val = 0 ↔ c.break_off_minutes.val = 0
  break_above : 0 < c.break_above_ppo2.val
  setpoint_count : c.setpoint_change_count.val ≤ 3
  setpoints : ∀ s ∈ setpointsOf c, 0 < s.depth.val ∧ 0 < s.setpoint.val ∧ s.setpoint.val ≤ 2 ^ 44
  zones : ∀ z ∈ zonesOf c, 0 < z.depth.val ∧ 0 < z.rate.val
  oxygen_min : 0 ≤ c.min_ppo2.val
  oxygen_order : c.min_ppo2.val ≤ c.max_ppo2.val
  switch : c.gas_switch_minutes.val ≤ c.max_stop_minutes.val
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub fn validate(&self) -> Result<(), crate::Error> {
    stop_setting(self.stop_interval, Field::StopInterval)?;
    crate::error::positive(self.ascent_rate.0, Field::AscentRate)?;
    crate::error::pressure(self.max_ppo2, Field::MaxPpo2)?;
    stop_setting(self.last_stop, Field::LastStop)?;
    crate::error::nonnegative(self.gas_switch_tolerance.0, Field::GasSwitchTolerance)?;
    if self.max_iterations == 0 || self.max_iterations > MAX_PLAN_ITERATIONS {
        return Err(crate::Error::InvalidInput(Field::MaxIterations));
    }
    if self.max_stop_minutes == 0 || self.max_stop_minutes > MAX_STOP_MINUTES {
        return Err(crate::Error::InvalidInput(Field::MaxStop));
    }
    if let Some(surfacing) = self.surfacing_rate {
        crate::error::positive(surfacing.0, Field::SurfacingRate)?;
    }
    if usize::from(self.rate_zone_count) > MAX_RATE_ZONES {
        return Err(crate::Error::InvalidInput(Field::AscentRateZone));
    }
    if (self.break_on_minutes == 0) != (self.break_off_minutes == 0) {
        return Err(crate::Error::InvalidInput(Field::OxygenBreak));
    }
    crate::error::positive(self.break_above_ppo2.0, Field::OxygenBreak)?;
    if usize::from(self.setpoint_change_count) > MAX_SETPOINT_CHANGES {
        return Err(crate::Error::InvalidInput(Field::SetpointChange));
    }
    self.check_setpoint_changes()?;
    self.check_rate_zones()?;
    crate::error::nonnegative(self.min_ppo2.0, Field::MinPpo2)?;
    if self.min_ppo2 > self.max_ppo2 {
        return Err(crate::Error::InvalidInput(Field::MinPpo2));
    }
    if self.gas_switch_minutes > self.max_stop_minutes {
        return Err(crate::Error::InvalidInput(Field::GasSwitchStop));
    }
    debug_assert!(
        self.stop_interval > Meters::ZERO
            && self.ascent_rate > Meters::ZERO
            && self.max_iterations > 0,
        "accepted settings can make progress"
    );
    Ok(())
}

fn stop_setting(value: Meters, field: Field) -> Result<(), crate::Error> {
    if value > Meters::ZERO && value <= MAX_STOP_DEPTH {
        Ok(())
    } else {
        Err(crate::Error::InvalidInput(field))
    }
}
```

### `ConfigValid`

**Condition.** What the planner's theorems use. It follows from `ConfigAccepted`.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- What the planner needs of its settings. `AscentConfig::validate` makes sure of all of
it (`ConfigAccepted`). -/
structure ConfigValid (c : deco_core.plan.AscentConfig) : Prop where
  interval : 0 < c.stop_interval.val
  rate : 0 < c.ascent_rate.val
  last : 0 < c.last_stop.val
  tolerance : 0 ≤ c.gas_switch_tolerance.val
  oxygen_min : 0 ≤ c.min_ppo2.val
  oxygen_order : c.min_ppo2.val ≤ c.max_ppo2.val
  oxygen_max : c.max_ppo2.val ≤ 2 ^ 44
  cap_pos : 0 < c.max_stop_minutes.val
  cap : c.max_stop_minutes.val ≤ 20160
  switch : c.gas_switch_minutes.val ≤ c.max_stop_minutes.val
  surfacing : ∀ r, c.surfacing_rate = some r → 0 < r.val
  zones : ∀ z ∈ zonesOf c, 0 < z.rate.val
  setpoints : ∀ s ∈ setpointsOf c, 0 ≤ s.depth.val ∧ 0 < s.setpoint.val ∧ s.setpoint.val ≤ 2 ^ 44
  breaks : c.break_on_minutes.val = 0 ↔ c.break_off_minutes.val = 0
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub fn validate(&self) -> Result<(), crate::Error> {
    stop_setting(self.stop_interval, Field::StopInterval)?;
    crate::error::positive(self.ascent_rate.0, Field::AscentRate)?;
    crate::error::pressure(self.max_ppo2, Field::MaxPpo2)?;
    stop_setting(self.last_stop, Field::LastStop)?;
    crate::error::nonnegative(self.gas_switch_tolerance.0, Field::GasSwitchTolerance)?;
    if self.max_iterations == 0 || self.max_iterations > MAX_PLAN_ITERATIONS {
        return Err(crate::Error::InvalidInput(Field::MaxIterations));
    }
    if self.max_stop_minutes == 0 || self.max_stop_minutes > MAX_STOP_MINUTES {
        return Err(crate::Error::InvalidInput(Field::MaxStop));
    }
    if let Some(surfacing) = self.surfacing_rate {
        crate::error::positive(surfacing.0, Field::SurfacingRate)?;
    }
    if usize::from(self.rate_zone_count) > MAX_RATE_ZONES {
        return Err(crate::Error::InvalidInput(Field::AscentRateZone));
    }
    if (self.break_on_minutes == 0) != (self.break_off_minutes == 0) {
        return Err(crate::Error::InvalidInput(Field::OxygenBreak));
    }
    crate::error::positive(self.break_above_ppo2.0, Field::OxygenBreak)?;
    if usize::from(self.setpoint_change_count) > MAX_SETPOINT_CHANGES {
        return Err(crate::Error::InvalidInput(Field::SetpointChange));
    }
    self.check_setpoint_changes()?;
    self.check_rate_zones()?;
    crate::error::nonnegative(self.min_ppo2.0, Field::MinPpo2)?;
    if self.min_ppo2 > self.max_ppo2 {
        return Err(crate::Error::InvalidInput(Field::MinPpo2));
    }
    if self.gas_switch_minutes > self.max_stop_minutes {
        return Err(crate::Error::InvalidInput(Field::GasSwitchStop));
    }
    debug_assert!(
        self.stop_interval > Meters::ZERO
            && self.ascent_rate > Meters::ZERO
            && self.max_iterations > 0,
        "accepted settings can make progress"
    );
    Ok(())
}
```

### `zonesOf`, `setpointsOf`

**Calculation.** The entries in use, at most three.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- The ascent rate zones in use. -/
def zonesOf (c : deco_core.plan.AscentConfig) : List deco_core.plan.RateZone :=
  c.rate_zones.val.take (min c.rate_zone_count.val 3)

/-- The setpoint changes in use. -/
def setpointsOf (c : deco_core.plan.AscentConfig) : List deco_core.plan.SetpointChange :=
  c.setpoint_changes.val.take (min c.setpoint_change_count.val 3)
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn zones(&self) -> &[RateZone] {
    let count = usize::from(self.rate_zone_count).min(MAX_RATE_ZONES);
    self.rate_zones.get(..count).unwrap_or_default()
}

fn setpoints(&self) -> &[SetpointChange] {
    let count = usize::from(self.setpoint_change_count).min(MAX_SETPOINT_CHANGES);
    self.setpoint_changes.get(..count).unwrap_or_default()
}
```

### `takeOver`, `inForce`, `rateAt`

**Calculation.** The entry that starts the least far below the diver is in force. The first one wins a tie.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- One entry of a list of values, each in force from a depth up: it takes over where it
reaches down to `depth` and starts shallower than the one held so far. -/
def takeOver {α β : Type} (start : α → ℤ) (value : α → β) (depth : ℤ) (held : β × ℤ) (x : α) :
    β × ℤ :=
  if depth ≤ start x ∧ start x < held.2 then (value x, start x) else held

/-- The value in force at `depth`: that of the entry that starts the least far below it,
or `base` where none does. -/
def inForce {α β : Type} (start : α → ℤ) (value : α → β) (depth : ℤ) (l : List α) (base : β) : β :=
  (l.foldl (takeOver start value depth) (base, 2 ^ 63 - 1)).1

/-- `AscentConfig::ascent_rate_at`: the surfacing rate from the last stop up, or else that
of the zone the depth is in. -/
def rateAt (c : deco_core.plan.AscentConfig) (depth : ℤ) : deco_core.units.Meters :=
  match c.surfacing_rate with
  | some r => if depth ≤ c.last_stop.val then r else
      inForce (fun z : deco_core.plan.RateZone => nextStopFx z.depth.val c.stop_interval.val)
        (·.rate) depth (zonesOf c) c.ascent_rate
  | none => inForce (fun z : deco_core.plan.RateZone => nextStopFx z.depth.val c.stop_interval.val)
        (·.rate) depth (zonesOf c) c.ascent_rate
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub fn ascent_rate_at(&self, depth: Meters) -> Meters {
    let mut rate = self.ascent_rate;
    let mut shallowest = Meters(i64::MAX);
    for zone in self.zones() {
        let from = next_stop_depth(zone.depth, self.stop_interval);
        if depth <= from && from < shallowest {
            shallowest = from;
            rate = zone.rate;
        }
    }
    match self.surfacing_rate {
        Some(surfacing) if depth <= self.last_stop => surfacing,
        _ => rate,
    }
}
```

### `changeDepth`, `setpointAt`, `loopAt`

**Calculation.** A change starts at the stop at or above the depth asked for.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- The depth a setpoint change starts at: the stop at or above the one asked for. -/
def changeDepth (c : deco_core.plan.AscentConfig) (s : deco_core.plan.SetpointChange) : ℤ :=
  s.depth.val / c.stop_interval.val * c.stop_interval.val

/-- `AscentConfig::setpoint_at`. -/
def setpointAt (c : deco_core.plan.AscentConfig) (depth : ℤ) (deep : deco_core.units.Bar) :
    deco_core.units.Bar :=
  inForce (changeDepth c) (·.setpoint) depth (setpointsOf c) deep

/-- The loop as it runs at a depth. -/
def loopAt (c : deco_core.plan.AscentConfig) (deep : deco_core.ccr.Rebreather) (depth : ℤ) :
    deco_core.ccr.Rebreather := { deep with setpoint := setpointAt c depth deep.setpoint }
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn setpoint_change_depth(&self, change: &SetpointChange) -> Meters {
    stop_depth_above(change.depth, self.stop_interval)
}

pub fn setpoint_at(&self, depth: Meters, deep: Bar) -> Bar {
    let mut setpoint = deep;
    let mut shallowest = Meters(i64::MAX);
    for change in self.setpoints() {
        let from = self.setpoint_change_depth(change);
        if depth <= from && from < shallowest {
            shallowest = from;
            setpoint = change.setpoint;
        }
    }
    setpoint
}
```

## Stops and legs

### `nextStopFx`

**Calculation.** A ceiling rounds to the deeper stop.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- `next_stop_depth`: the shallowest multiple of the interval at or below a ceiling. -/
def nextStopFx (ceiling interval : ℤ) : ℤ :=
  let c := max ceiling 0
  if c / interval * interval < c then min (c / interval * interval + interval) (2 ^ 63 - 1)
  else c / interval * interval
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub fn next_stop_depth(ceiling: Meters, interval: Meters) -> Meters {
    let ceiling = ceiling.non_negative();
    if interval <= Meters::ZERO {
        return ceiling;
    }
    let above = stop_depth_above(ceiling, interval);
    // Saturates towards the deeper side for an interval no dive could use.
    let depth = if above < ceiling {
        above + interval
    } else {
        above
    };
    debug_assert!(depth >= ceiling, "rounding is towards the deeper stop");
    depth
}

fn stop_depth_above(depth: Meters, interval: Meters) -> Meters {
    let stops = depth.0.checked_div(interval.0).unwrap_or(0);
    Meters(stops.saturating_mul(interval.0))
}
```

### `stopFx`, `targetFx`

**Calculation.** No stop is shallower than the last one, and no leg goes down.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- `stop_at_or_below`: the stop a ceiling asks for, no shallower than the last one. -/
def stopFx (ceiling interval last : ℤ) : ℤ :=
  let stop := nextStopFx ceiling interval
  if 0 < stop ∧ stop < last then last else stop

/-- `next_target`: how far up a diver at `depth` may go. -/
def targetFx (ceiling interval last depth : ℤ) : ℤ := min (stopFx ceiling interval last) depth
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn stop_at_or_below(ceiling: Meters, config: &AscentConfig) -> Meters {
    let mut stop = next_stop_depth(ceiling, config.stop_interval);
    if stop > Meters::ZERO && stop < config.last_stop {
        stop = config.last_stop;
    }
    debug_assert!(stop >= Meters::ZERO, "a stop is never above the surface");
    stop
}

fn next_target(ceiling: Meters, depth: Meters, config: &AscentConfig) -> Meters {
    let target = stop_at_or_below(ceiling, config).min(depth);
    debug_assert!(target <= depth, "target is never deeper than the diver");
    debug_assert!(target >= Meters::ZERO, "target is never above the surface");
    target
}
```

### `nextUpFx`

**Calculation.** From the last stop the next move is the surface. The code's `NoProgress` error is not here: `next_up_spec` proves that it cannot happen from below the surface.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- `next_up`: the next stop above `depth`. -/
def nextUpFx (interval last depth : ℤ) : ℤ := if depth ≤ last then 0 else max (depth - interval) 0
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn next_up(depth: Meters, config: &AscentConfig) -> Result<Meters, PlanError> {
    let next_up = if depth <= config.last_stop {
        Meters::ZERO
    } else {
        (depth - config.stop_interval).non_negative()
    };
    if next_up >= depth {
        return Err(PlanError::NoProgress);
    }
    debug_assert!(
        next_up >= Meters::ZERO,
        "next stop is never above the surface"
    );
    Ok(next_up)
}
```

### `timeForFx`

**Calculation.** To the nearest millisecond, and never none.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- `time_for`: a distance at a rate a minute, in milliseconds, and never none for a
distance above zero. -/
def timeForFx (distance rate : ℤ) : ℤ :=
  if distance ≤ 0 then 0 else max ((distance * 60000 + rate / 2) / rate) 1
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) fn time_for(distance: Meters, rate: Meters) -> Minutes {
    if distance <= Meters::ZERO {
        return Minutes::ZERO;
    }
    let millis = distance
        .0
        .saturating_mul(60_000)
        .saturating_add(rate.0 / 2)
        .checked_div(rate.0)
        .unwrap_or(i64::MAX);
    Minutes(millis.max(1))
}
```

### `lastBefore`, `rateEnd`

**Calculation.** The deepest candidate between the diver and the end of the leg where something changes.

Lean, in [`Route.lean`](DecoModel/Verification/Route.lean):

```lean
/-- The deepest of some depths, among those between `depth` and the end of the leg where
something changes. -/
noncomputable def lastBefore (changes : ℤ → Prop) (depth : ℤ) (l : List ℤ) (finish : ℤ) : ℤ :=
  open Classical in l.foldl (fun e b => if e < b ∧ b < depth ∧ changes b then b else e) finish

/-- `rate_change_between`: the leg ends where the ascent rate changes. -/
noncomputable def rateEnd (c : deco_core.plan.AscentConfig) (depth finish : ℤ) : ℤ :=
  lastBefore (fun b => rateAt c b ≠ rateAt c depth) depth
    ((zonesOf c).map (fun z => nextStopFx z.depth.val c.stop_interval.val) ++ [c.last_stop.val])
    finish
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn rate_change_between(depth: Meters, end: Meters, config: &AscentConfig) -> Meters {
    let mut end = end;
    for zone in config.zones() {
        let boundary = next_stop_depth(zone.depth, config.stop_interval);
        end = rate_change_at(boundary, depth, end, config);
    }
    end = rate_change_at(config.last_stop, depth, end, config);
    debug_assert!(end <= depth, "a leg does not end below the diver");
    end
}

fn rate_change_at(boundary: Meters, depth: Meters, end: Meters, config: &AscentConfig) -> Meters {
    let between = boundary > end && boundary < depth;
    if between && config.ascent_rate_at(boundary) != config.ascent_rate_at(depth) {
        boundary
    } else {
        end
    }
}
```

### `switchFx`, `hypoxicFx`, `changeDepths`, `GasChanges`, `legEndFx`

**Calculation.** Where some gas comes within its limit or stops being breathable, and the choice does change.

Lean, in [`Gases.lean`](DecoModel/Verification/Gases.lean):

```lean
/-- `switch_depth` of a gas with oxygen in it: the deepest stop it may be breathed at. -/
def switchFx (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (g : deco_core.gas.Gas) : ℤ :=
  min (operatingDepthFx c.max_ppo2.val e.meters_per_bar.val.toNat g.o2.val +
    c.gas_switch_tolerance.val) (2 ^ 63 - 1) / c.stop_interval.val * c.stop_interval.val

/-- `hypoxic_depth` of a gas with oxygen in it: the shallowest stop it may be breathed at. -/
def hypoxicFx (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (g : deco_core.gas.Gas) : ℤ :=
  nextStopFx (waterDepthFx (min (DecoSpec.divideByShare c.min_ppo2.val g.o2.val : ℤ) (2 ^ 63 - 1) -
    e.surface_pressure.val) e.meters_per_bar.val.toNat) c.stop_interval.val

/-- The depths where the gas may change: where some gas comes within its limit or stops
being breathable. -/
def changeDepths (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) : List ℤ :=
  gases.flatMap fun g => if g.o2.val = 0 then [] else [switchFx c e g, hypoxicFx c e g]

/-- At this depth the gas for the leg up is no longer `g`. -/
def GasChanges (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) (g : deco_core.gas.Gas) (d : ℤ) : Prop :=
  chooseFx c e gases d (nextUpFx c.stop_interval.val c.last_stop.val d) ≠ .Ok g

/-- `leg_end`: how far up a leg from `depth` on `g` towards `target` goes before the gas
or the ascent rate changes. -/
noncomputable def legEndFx (c : deco_core.plan.AscentConfig)
    (e : deco_core.environment.Environment) (gases : List deco_core.gas.Gas)
    (g : deco_core.gas.Gas) (depth target : ℤ) : ℤ :=
  rateEnd c depth (lastBefore (GasChanges c e gases g) depth
    (changeDepths c e gases ++ [c.last_stop.val]) target)
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn leg_end(
    gases: &[Gas],
    gas: Gas,
    depth: Meters,
    target: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Meters {
    let mut end = target;
    for candidate in gases {
        let reach = switch_depth(*candidate, config, env).unwrap_or(end);
        end = gas_change_at(gases, gas, reach, depth, end, config, env);
        let limit = hypoxic_depth(*candidate, config, env).unwrap_or(end);
        end = gas_change_at(gases, gas, limit, depth, end, config, env);
    }
    end = gas_change_at(gases, gas, config.last_stop, depth, end, config, env);
    end = rate_change_between(depth, end, config);
    debug_assert!(
        end >= target && end <= depth,
        "a leg ends between its target and the diver"
    );
    end
}

fn gas_change_at(
    gases: &[Gas],
    gas: Gas,
    change: Meters,
    depth: Meters,
    end: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Meters {
    debug_assert!(end <= depth, "a leg does not end below the diver");
    let between = change > end && change < depth;
    if between && travel_gas(gases, change, config, env) != Ok(gas) {
        change
    } else {
        end
    }
}

fn switch_depth(gas: Gas, config: &AscentConfig, env: &Environment) -> Option<Meters> {
    let limit = gas.max_operating_depth(config.max_ppo2, env.meters_per_bar())?;
    let reach = limit + config.gas_switch_tolerance;
    Some(stop_depth_above(reach, config.stop_interval))
}

fn hypoxic_depth(gas: Gas, config: &AscentConfig, env: &Environment) -> Option<Meters> {
    if gas.o2() == Fraction::ZERO {
        return None;
    }
    let ambient = Bar(crate::fixed::divide_by_share(config.min_ppo2.0, gas.o2()));
    Some(next_stop_depth(env.depth_at(ambient), config.stop_interval))
}
```

### `loopEndFx`

**Calculation.** The same for a change of setpoint.

Lean, in [`Travel.lean`](DecoModel/Verification/Travel.lean):

```lean
/-- How far up a leg on the loop goes before the ascent rate or the setpoint changes. -/
noncomputable def loopEndFx (c : deco_core.plan.AscentConfig) (deep : deco_core.ccr.Rebreather)
    (depth target : ℤ) : ℤ :=
  lastBefore (fun b => setpointAt c b deep.setpoint ≠ setpointAt c depth deep.setpoint) depth
    ((setpointsOf c).map (changeDepth c)) (rateEnd c depth target)
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn travel_loop(&mut self, deep: Rebreather) -> Result<AscentStep, PlanError> {
    let (from, config) = (self.depth, self.config);
    // The loop as it runs on this leg, and where the leg has to end for
    // the setpoint to change.
    let ccr = deep.at_setpoint(config.setpoint_at(from, deep.setpoint()));
    let mut to = next_target(self.probe.ceiling(), from, &config);
    to = rate_change_between(from, to, &config);
    for change in config.setpoints() {
        let at = config.setpoint_change_depth(change);
        let differs = config.setpoint_at(at, deep.setpoint()) != ccr.setpoint();
        if at > to && at < from && differs {
            to = at;
        }
    }
    let (to, duration) = settle_loop_leg(&self.probe, from, to, &ccr, &config)?;
    debug_assert!(to <= from, "legs only go up");
    let mut probe = self.probe;
    probe.record_loop_transit(from, to, duration, &ccr)?;
    let travel_time = self.travel_time + duration;
    if to <= Meters::ZERO {
        let above = self.started_above_ceiling;
        let totals = totals(&probe, self.stop_time, travel_time, above)?;
        self.arrive(probe, to, travel_time, Phase::Surfaced(totals));
        return Ok(AscentStep::Surfaced(totals));
    }
    let next_up = next_up(to, &config)?;
    // A stop is held at the setpoint in force at its depth.
    let held = deep.at_setpoint(config.setpoint_at(to, deep.setpoint()));
    let phase = if probe.ceiling() > next_up {
        Phase::Hold {
            gas: Breath::Loop(held),
            next_up,
            floor: 0,
            search: HoldSearch::new(),
        }
    } else {
        check_progress(from, to)?;
        Phase::Travel
    };
    self.arrive(probe, to, travel_time, phase);
    Ok(AscentStep::Working)
}
```

## Choosing a gas

### `operatingDepthFx`

**Calculation.** Against a surface of 1 bar, whatever the site, as the convention is.

Lean, in [`Gases.lean`](DecoModel/Verification/Gases.lean):

```lean
/-- `Gas::max_operating_depth` of a gas with oxygen in it: where its oxygen reaches the
limit. -/
def operatingDepthFx (limit : ℤ) (mpb o2 : ℕ) : ℤ :=
  max (waterDepthFx (min (DecoSpec.divideByShare limit o2 : ℤ) (2 ^ 63 - 1) - 2 ^ 40) mpb) 0
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn max_operating_depth(self, max_ppo2: Bar, meters_per_bar: Meters) -> Option<Meters> {
    if self.o2 == Fraction::ZERO {
        return None;
    }
    let ambient = Bar(divide_by_share(max_ppo2.0, self.o2));
    Some(water_depth(ambient - FLAT_SURFACE, meters_per_bar, false).non_negative())
}
```

### `WithinLimit`, `Breathable`, `Usable`

**Condition.** `2 ^ 12` is `PRESSURE_SLACK`. The limit is judged at the deep end and the least oxygen at the shallow end.

Lean, in [`Gases.lean`](DecoModel/Verification/Gases.lean):

```lean
/-- Within its operating depth, give or take what the settings tolerate. -/
def WithinLimit (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep : ℤ) (g : deco_core.gas.Gas) : Prop :=
  g.o2.val = 0 ∨ deep ≤ operatingDepthFx c.max_ppo2.val e.meters_per_bar.val.toNat g.o2.val +
    c.gas_switch_tolerance.val

/-- Enough oxygen to breathe, give or take the rounding of the mix. -/
def Breathable (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (shallow : ℤ) (g : deco_core.gas.Gas) : Prop :=
  c.min_ppo2.val ≤ DecoSpec.openPpo2Fx g.o2.val (min (DecoSpec.ambientFx e.surface_pressure.val
    e.meters_per_bar.val.toNat shallow) (2 ^ 63 - 1)) + 2 ^ 12

/-- A gas that may be breathed from `deep` up to `shallow`. -/
def Usable (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep shallow : ℤ) (g : deco_core.gas.Gas) : Prop :=
  WithinLimit c e deep g ∧ Breathable c e shallow g
```

Rust, in [`gas.rs`](../../src/gas.rs), [`plan.rs`](../../src/plan.rs):

```rust
pub fn is_within_mod(
    self,
    depth: Meters,
    max_ppo2: Bar,
    meters_per_bar: Meters,
    tolerance: Meters,
) -> bool {
    match self.max_operating_depth(max_ppo2, meters_per_bar) {
        Some(mod_depth) => depth <= mod_depth + tolerance,
        // No oxygen at all, so no oxygen toxicity limit. Such a mix is
        // hypoxic and unbreathable for other reasons this crate does not
        // model.
        None => true,
    }
}

pub(crate) fn usable_gas(
    gases: &[Gas],
    deep: Meters,
    shallow: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Gas, PlanError> {
    let mut within_limit = false;
    let mut best: Option<Gas> = None;
    for &gas in gases {
        let tolerance = config.gas_switch_tolerance;
        if !gas.is_within_mod(deep, config.max_ppo2, env.meters_per_bar(), tolerance) {
            continue;
        }
        within_limit = true;
        if gas.ppo2(env.ambient_at(shallow)) + PRESSURE_SLACK < config.min_ppo2 {
            continue;
        }
        match best {
            Some(current) if current.o2() >= gas.o2() => {}
            _ => best = Some(gas),
        }
    }
    debug_assert!(
        best.is_none_or(|choice| gases.contains(&choice)),
        "the choice comes from the caller's list"
    );
    best.ok_or(if within_limit {
        PlanError::NoBreathableGas
    } else {
        PlanError::NoGasWithinMod
    })
}
```

### `richer`, `bestGas`, `chooseFx`

**Calculation.** The most oxygen, and the first in the list on a tie.

Lean, in [`Gases.lean`](DecoModel/Verification/Gases.lean):

```lean
/-- The richer of two usable gases, the first where they are as rich. -/
def richer (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep shallow : ℤ) (best : Option deco_core.gas.Gas) (g : deco_core.gas.Gas) :
    Option deco_core.gas.Gas :=
  if Usable c e deep shallow g then
    match best with
    | none => some g
    | some b => if g.o2.val ≤ b.o2.val then some b else some g
  else best

/-- The richest gas that may be breathed from `deep` up to `shallow`. -/
def bestGas (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) (deep shallow : ℤ) : Option deco_core.gas.Gas :=
  gases.foldl (richer c e deep shallow) none

/-- `usable_gas`: the richest usable gas, or why there is none. -/
def chooseFx (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) (deep shallow : ℤ) :
    core.result.Result deco_core.gas.Gas deco_core.error.PlanError :=
  match bestGas c e gases deep shallow with
  | some g => .Ok g
  | none => .Err (if ∃ g ∈ gases, WithinLimit c e deep g then .NoBreathableGas else .NoGasWithinMod)
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) fn usable_gas(
    gases: &[Gas],
    deep: Meters,
    shallow: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Gas, PlanError> {
    let mut within_limit = false;
    let mut best: Option<Gas> = None;
    for &gas in gases {
        let tolerance = config.gas_switch_tolerance;
        if !gas.is_within_mod(deep, config.max_ppo2, env.meters_per_bar(), tolerance) {
            continue;
        }
        within_limit = true;
        if gas.ppo2(env.ambient_at(shallow)) + PRESSURE_SLACK < config.min_ppo2 {
            continue;
        }
        match best {
            Some(current) if current.o2() >= gas.o2() => {}
            _ => best = Some(gas),
        }
    }
    debug_assert!(
        best.is_none_or(|choice| gases.contains(&choice)),
        "the choice comes from the caller's list"
    );
    best.ok_or(if within_limit {
        PlanError::NoBreathableGas
    } else {
        PlanError::NoGasWithinMod
    })
}

fn travel_gas(
    gases: &[Gas],
    depth: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Gas, PlanError> {
    let up = next_up(depth, config)?;
    usable_gas(gases, depth, up, config, env)
}
```

### `leaner`, `breakGasFx`

**Calculation.** The least oxygen, among gases leaner than the stop's.

Lean, in [`Gases.lean`](DecoModel/Verification/Gases.lean):

```lean
/-- The leaner of two gases a break could be on, the first where they are as lean. -/
def leaner (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (depth : ℤ) (stopGas : deco_core.gas.Gas) (best : Option deco_core.gas.Gas)
    (g : deco_core.gas.Gas) : Option deco_core.gas.Gas :=
  if g.o2.val < stopGas.o2.val ∧ Usable c e depth depth g then
    match best with
    | none => some g
    | some b => if b.o2.val ≤ g.o2.val then some b else some g
  else best

/-- The break gas for a stop: the leanest one that is leaner than the stop's and may be
breathed there; none where the settings ask for no breaks or the stop's oxygen is
below where they start. -/
def breakGasFx (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (gases : List deco_core.gas.Gas) (depth : ℤ) (stopGas : deco_core.gas.Gas) :
    Option deco_core.gas.Gas :=
  if c.break_on_minutes.val = 0 ∨ DecoSpec.openPpo2Fx stopGas.o2.val (min (DecoSpec.ambientFx
      e.surface_pressure.val e.meters_per_bar.val.toNat depth) (2 ^ 63 - 1)) <
        c.break_above_ppo2.val then none
  else gases.foldl (leaner c e depth stopGas) none
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn breaks_at(
    gases: &[Gas],
    depth: Meters,
    stop_gas: Gas,
    config: &AscentConfig,
    env: &Environment,
) -> Option<Breaks> {
    let (on, off) = config.oxygen_breaks()?;
    let ambient = env.ambient_at(depth);
    if stop_gas.ppo2(ambient) < config.break_above_ppo2 {
        return None;
    }
    let mut leanest: Option<Gas> = None;
    for &gas in gases {
        let leaner = gas.o2() < stop_gas.o2();
        if leaner && usable_gas(&[gas], depth, depth, config, env).is_ok() {
            match leanest {
                Some(current) if current.o2() <= gas.o2() => {}
                _ => leanest = Some(gas),
            }
        }
    }
    debug_assert!(on > 0 && off > 0, "validated break periods are positive");
    leanest.map(|gas| Breaks {
        on: Minutes::new(i64::from(on)),
        off: Minutes::new(i64::from(off)),
        gas,
    })
}
```

### `LoopBreathable`

**Condition.** Checked at the start and where each setpoint change begins.

Lean, in [`Start.lean`](DecoModel/Verification/Start.lean):

```lean
/-- The loop may be breathed at a depth, at the setpoint it runs there. -/
def LoopBreathable (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep : deco_core.ccr.Rebreather) (d : ℤ) : Prop :=
  c.min_ppo2.val ≤ (setpointAt c d deep.setpoint).val ∧
    DecoSpec.loopPpo2Fx (setpointAt c d deep.setpoint).val deep.diluent.o2.val
      (min (DecoSpec.ambientFx e.surface_pressure.val e.meters_per_bar.val.toNat d)
        (2 ^ 63 - 1)) ≤ c.max_ppo2.val + 2 ^ 12
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) fn check_loop_oxygen(
    deep: &Rebreather,
    start: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<(), PlanError> {
    let check = |depth: Meters| {
        let ccr = deep.at_setpoint(config.setpoint_at(depth, deep.setpoint()));
        if ccr.setpoint() < config.min_ppo2 {
            return Err(PlanError::NoBreathableGas);
        }
        if ccr.loop_ppo2(env.ambient_at(depth)) > config.max_ppo2 + PRESSURE_SLACK {
            return Err(PlanError::NoGasWithinMod);
        }
        Ok(())
    };
    check(start)?;
    for change in config.setpoints() {
        let at = config.setpoint_change_depth(change);
        if at < start {
            check(at)?;
        }
    }
    debug_assert!(start >= Meters::ZERO, "the start was validated");
    Ok(())
}
```

## Holding a stop

### `nextTrial`, `bisectTrial`, `HoldSearch`, `HoldSearch.init`, `HoldSearch.advance`, `searchOf`

**Calculation.** Trials double until one clears, then the gap is halved.

Lean, in [`HoldSearch.lean`](../lean/DecoSpec/HoldSearch.lean), [`Stops.lean`](DecoModel/Verification/Stops.lean):

```lean
/-- The next, longer trial after `minutes` did not clear, under a cap. `none`
when the cap has been reached. -/
def nextTrial (minutes cap : ℕ) : Option ℕ :=
  if cap ≤ minutes then none else some (min (max (2 * minutes) 1) cap)

/-- The trial that halves the bracket between `lo` and `hi`. -/
def bisectTrial (lo hi : ℕ) : ℕ := lo + (hi - lo) / 2

/-- The search's state, field for field as `HoldSearch` in `src/plan.rs`. -/
structure HoldSearch where
  /-- Longest hold tried that did not clear; zero before any has. -/
  lo : ℕ
  /-- Shortest hold tried that cleared. -/
  hi : Option ℕ
  /-- The hold to try next. -/
  trial : ℕ

/-- A search that has tried nothing, starting at one minute. -/
def HoldSearch.init : HoldSearch := ⟨0, none, 1⟩

/-- One step: take in whether the current trial cleared, and choose the next.
Mirrors `HoldSearch::advance`; `tooLong` is its `StopTooLong` error. -/
def HoldSearch.advance (s : HoldSearch) (cleared : Bool) (cap : ℕ) : SearchStep :=
  if cleared then
    if s.trial - s.lo ≤ 1 then .settled s.trial
    else .next ⟨s.lo, some s.trial, bisectTrial s.lo s.trial⟩
  else
    match s.hi with
    | some h => if h - s.trial ≤ 1 then .settled h else .next ⟨s.trial, some h, bisectTrial s.trial h⟩
    | none =>
      match nextTrial s.trial cap with
      | none => .tooLong
      | some t => .next ⟨s.trial, none, t⟩

/-- The planner's search as `DecoSpec` models it. -/
def searchOf (s : deco_core.plan.HoldSearch) : DecoSpec.HoldSearch :=
  ⟨s.lo.val, _root_.Option.map (fun x : Std.U32 => x.val) s.hi, s.trial.val⟩
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) fn next_trial(minutes: u32, max_stop: u32) -> Result<u32, PlanError> {
    if minutes >= max_stop {
        return Err(PlanError::StopTooLong);
    }
    let next = minutes.saturating_mul(2).max(1).min(max_stop);
    debug_assert!(
        next > minutes && next <= max_stop,
        "trials grow and stay under the cap"
    );
    Ok(next)
}

pub(crate) fn advance(
    &mut self,
    cleared: bool,
    max_stop: u32,
) -> Result<Option<u32>, PlanError> {
    if cleared {
        self.hi = Some(self.trial);
    } else {
        self.lo = self.trial;
    }
    let Some(hi) = self.hi else {
        self.trial = next_trial(self.trial, max_stop)?;
        return Ok(None);
    };
    let gap = hi.saturating_sub(self.lo);
    debug_assert!(
        gap >= 1,
        "a hold that cleared is longer than one that did not"
    );
    if gap <= 1 {
        return Ok(Some(hi));
    }
    self.trial = self.lo.saturating_add(gap / 2);
    Ok(None)
}
```

### `SearchValid`

**Condition.** What a search keeps between two trials.

Lean, in [`Stops.lean`](DecoModel/Verification/Stops.lean):

```lean
/-- What every search the planner makes keeps: the trial is a minute or more, longer
than the longest hold that failed and shorter than the shortest that cleared. -/
structure SearchValid (s : deco_core.plan.HoldSearch) (cap : ℕ) : Prop where
  above : s.lo.val < s.trial.val
  below : ∀ h ∈ s.hi, s.trial.val < h.val
  capped : s.trial.val ≤ cap
  closed : ∀ h ∈ s.hi, h.val ≤ cap
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) struct HoldSearch {
    /// Longest hold tried that did not clear; zero before any has.
    pub(crate) lo: u32,
    /// Shortest hold tried that cleared.
    pub(crate) hi: Option<u32>,
    /// The hold to try next.
    pub(crate) trial: u32,
}
```

### `stopPeriods`, `breakSum`, `breakTime`, `stopSegments`

**Calculation.** A stop with breaks starts on the stop gas and alternates.

Lean, in [`Stops.lean`](DecoModel/Verification/Stops.lean):

```lean
/-- The periods of a stop that alternates a gas with a break from it: on the gas for
`on`, then on the break gas for `off`, until the time is up. Each entry says
whether it is a break, and how long it lasts. -/
def stopPeriods (on off : ℕ) (onBreak : Bool) (left : ℕ) : List (Bool × ℕ) :=
  if left = 0 then []
  else
    let spent := min (max 1 (if onBreak then off else on)) left
    (onBreak, spent) :: stopPeriods on off (!onBreak) (left - spent)
termination_by left
decreasing_by omega

/-- The time some periods spend on the break gas. -/
def breakSum (periods : List (Bool × ℕ)) : ℕ := (periods.map fun p => if p.1 then p.2 else 0).sum

/-- The time of a stop spent on the break gas. -/
def breakTime (breath : deco_core.model.Breath) (t : ℕ) : ℕ :=
  match breath with
  | .Broken _ b => breakSum (stopPeriods b.on.val.toNat b.off.val.toNat false t)
  | _ => 0

/-- The segments of a stop. -/
def stopSegments (depth : ℤ) (breath : deco_core.model.Breath) (t : ℕ) : List DecoSpec.Segment :=
  match breath with
  | .Open g => [.stay depth g.o2.val g.he.val t]
  | .Loop c => [.loopStay depth c.setpoint.val c.diluent.o2.val c.diluent.he.val t]
  | .Broken g b => (stopPeriods b.on.val.toNat b.off.val.toNat false t).map fun p =>
      if p.1 then .stay depth b.gas.o2.val b.gas.he.val p.2 else .stay depth g.o2.val g.he.val p.2
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub(crate) fn record_stop(
    &mut self,
    depth: Meters,
    duration: Minutes,
    gas: Gas,
    breaks: Option<Breaks>,
) -> Result<Minutes, crate::Error> {
    let Some(breaks) = breaks else {
        self.record(depth, duration, gas)?;
        return Ok(Minutes::ZERO);
    };
    let mut next = *self;
    let (mut remaining, mut on_break, mut broken) = (duration, false, Minutes::ZERO);
    for _ in 0..MAX_BREAK_PERIODS.saturating_add(1) {
        if remaining <= Minutes::ZERO {
            break;
        }
        let (period, breathed) = if on_break {
            (breaks.off, breaks.gas)
        } else {
            (breaks.on, gas)
        };
        let spent = period.min(remaining);
        next.record(depth, spent, breathed)?;
        if on_break {
            broken += spent;
        }
        remaining -= spent;
        on_break = !on_break;
    }
    debug_assert!(
        remaining <= Minutes::ZERO,
        "periods of a minute or more use up any stop the planner allows"
    );
    *self = next;
    Ok(broken)
}
```

### `BreathValid`

**Condition.** Both periods of a break are a minute or more.

Lean, in [`Stops.lean`](DecoModel/Verification/Stops.lean):

```lean
/-- What the planner breathes: a gas, a gas with breaks of a minute or more, or a loop. -/
def BreathValid : deco_core.model.Breath → Prop
  | .Open g => GasValid g
  | .Broken g b => GasValid g ∧ GasValid b.gas ∧ 60000 ≤ b.on.val ∧ 60000 ≤ b.off.val
  | .Loop c => LoopValid c
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub(crate) enum Breath {
    Open(Gas),
    /// A cylinder gas taken with breaks on another.
    Broken(Gas, Breaks),
    Loop(Rebreather),
}
```

### `StopsShort`, `StopRecorded`

**Outcome.** `StopsShort` says why recording a stop can fail part of the way. The model is then untouched.

Lean, in [`Stops.lean`](DecoModel/Verification/Stops.lean):

```lean
/-- The model refuses to go through these segments at one depth: the depth is out of
range, or the check after one of them fails. -/
inductive StopsShort (d : deco_core.units.Meters) : deco_core.model.DecoModel →
    List DecoSpec.Segment → Prop
  | refused {m s rest} : ¬ Accepted m d → StopsShort d m (s :: rest)
  | fails {m next s rest} : AfterSegment m next s → ¬ Holds next.tissues next.oxygen →
      StopsShort d m (s :: rest)
  | later {m next s rest} : AfterSegment m next s → StopsShort d next rest →
      StopsShort d m (s :: rest)

/-- What recording a stop may do: `Ok` with the time on the break gas and the model
after all its segments, or an error with the model untouched. -/
def StopRecorded (m : deco_core.model.DecoModel) (d : deco_core.units.Meters)
    (breath : deco_core.model.Breath) (t : ℕ)
    (outcome : core.result.Result deco_core.units.Minutes deco_core.error.Error)
    (r : deco_core.model.DecoModel) : Prop :=
  (∃ broken, outcome = .Ok broken ∧ Accepted m d ∧ broken.val = breakTime breath t ∧ ModelValid r ∧
      AfterDive m (stopSegments d.val breath t) r) ∨
    ((∃ e, outcome = .Err e) ∧ r = m ∧ StopsShort d m (stopSegments d.val breath t))
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub(crate) fn record_on(
    &mut self,
    depth: Meters,
    duration: Minutes,
    breath: Breath,
) -> Result<Minutes, crate::Error> {
    match breath {
        Breath::Open(gas) => self.record_stop(depth, duration, gas, None),
        Breath::Broken(gas, breaks) => self.record_stop(depth, duration, gas, Some(breaks)),
        Breath::Loop(ccr) => {
            self.record_loop(depth, duration, &ccr)?;
            Ok(Minutes::ZERO)
        }
    }
}
```

### `StopGas`, `breakGasOf`, `Settled`

**Outcome.** The stop that is reported, field by field, and the planner after it.

Lean, in [`Stops.lean`](DecoModel/Verification/Stops.lean):

```lean
/-- The gas a stop reports: the one breathed, or what the loop holds there. -/
def StopGas (breath : deco_core.model.Breath) (ambient : ℤ) (g : deco_core.gas.Gas) : Prop :=
  match breath with
  | .Open gas => g = gas
  | .Broken gas _ => g = gas
  | .Loop c => (g.o2.val, g.he.val) =
      loopGasFx c.setpoint.val c.diluent.o2.val c.diluent.he.val ambient

/-- The break gas a stop reports: none if no time was spent on it. -/
def breakGasOf (breath : deco_core.model.Breath) (t : ℕ) : core.option.Option deco_core.gas.Gas :=
  match breath with
  | .Broken _ b => if 0 < breakTime breath t then some b.gas else none
  | _ => none

/-- What `settle` may do with a stop of `minutes`: hold it, report it and travel on
from the same depth, or return an error and stay as it was. -/
def Settled (p : deco_core.plan.AscentPlanner) (breath : deco_core.model.Breath) (minutes : ℕ)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  (∃ stop after time, outcome = .Ok (.Stop stop) ∧
      p' = { p with probe := after, stop_time := time, phase := .Travel } ∧
      AfterDive p.probe (stopSegments p.depth.val breath (60000 * minutes)) after ∧
      ModelValid after ∧ time.val = min (p.stop_time.val + 60000 * minutes) (2 ^ 63 - 1) ∧
      stop.depth = p.depth ∧ stop.duration.val = 60000 * minutes ∧
      StopGas breath (DecoSpec.ambientFx p.probe.environment.surface_pressure.val
        p.probe.environment.meters_per_bar.val.toNat p.depth.val) stop.gas ∧
      stop.break_minutes.val = breakTime breath (60000 * minutes) ∧
      stop.break_gas = breakGasOf breath (60000 * minutes)) ∨
    ((∃ e, outcome = .Err (.Calculation e)) ∧ p' = p ∧
      StopsShort p.depth p.probe (stopSegments p.depth.val breath (60000 * minutes)))
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn settle(&mut self, gas: Breath, minutes: u32) -> Result<AscentStep, PlanError> {
    debug_assert!(minutes > 0, "a stop holds for at least a minute");
    let duration = Minutes::new(i64::from(minutes));
    let mut probe = self.probe;
    let broken = probe.record_on(self.depth, duration, gas)?;
    // A loop stop reports what the loop holds at that depth.
    let breathed = match gas {
        Breath::Open(gas) | Breath::Broken(gas, _) => gas,
        Breath::Loop(ccr) => ccr.loop_gas(probe.environment().ambient_at(self.depth))?,
    };
    self.probe = probe;
    self.stop_time += duration;
    self.phase = Phase::Travel;
    let stop = Stop::held(self.depth, duration, breathed, broken, gas);
    Ok(AscentStep::Stop(stop))
}
```

### `Tried`

**Outcome.** One trial. A stop is settled on the first length that clears, with one minute less shown not to.

Lean, in [`Stops.lean`](DecoModel/Verification/Stops.lean):

```lean
/-- What `try_hold` may do: one step of the search, on whether the ceiling clears the
next stop after a hold of the trial's length. -/
def Tried (p : deco_core.plan.AscentPlanner) (breath : deco_core.model.Breath)
    (nextUp : deco_core.units.Meters) (floor : Std.U32) (search : deco_core.plan.HoldSearch)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  (∃ after, AfterDive p.probe (stopSegments p.depth.val breath (60000 * search.trial.val)) after ∧
      ModelValid after ∧
      match (searchOf search).advance (decide (ceilingOf after ≤ nextUp.val))
        p.config.max_stop_minutes.val with
      | .tooLong => outcome = .Err .StopTooLong ∧ p' = p
      | .next s => ∃ search', searchOf search' = s ∧
          SearchValid search' p.config.max_stop_minutes.val ∧ outcome = .Ok .Working ∧
          p' = { p with phase := .Hold breath nextUp floor search' }
      | .settled m => Settled p breath (max m floor.val) outcome p') ∨
    ((∃ e, outcome = .Err (.Calculation e)) ∧ p' = p ∧
      StopsShort p.depth p.probe (stopSegments p.depth.val breath (60000 * search.trial.val)))
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn try_hold(
    &mut self,
    gas: Breath,
    next_up: Meters,
    floor: u32,
    mut search: HoldSearch,
) -> Result<AscentStep, PlanError> {
    debug_assert!(search.trial > 0, "a trial holds for at least a minute");
    let trial = Minutes::new(i64::from(search.trial));
    let after = self.probe.ceiling_after_on(self.depth, trial, gas)?;
    let cleared = after <= next_up;
    match search.advance(cleared, self.config.max_stop_minutes)? {
        Some(minutes) => self.settle(gas, minutes.max(floor)),
        None => {
            self.phase = Phase::Hold {
                gas,
                next_up,
                floor,
                search,
            };
            Ok(AscentStep::Working)
        }
    }
}
```

## The planner

### `PlannerValid`

**Condition.** What every planner is between two calls. The constructors make one and `step` keeps it. `2 ^ 34` micrometres is 17 km.

Lean, in [`Travel.lean`](DecoModel/Verification/Travel.lean):

```lean
/-- What every planner is between two calls: its model and settings are valid, the
diver is no deeper than 17 km, far past the 16 bar the model accepts, and a stop that
is being searched for is a valid search on something that may be breathed. -/
structure PlannerValid (p : deco_core.plan.AscentPlanner) : Prop where
  probe : ModelValid p.probe
  config : ConfigValid p.config
  below_surface : 0 ≤ p.depth.val
  depth : p.depth.val ≤ 2 ^ 34
  stop_time : 0 ≤ p.stop_time.val
  travel_time : 0 ≤ p.travel_time.val
  loop : ∀ l, p.ccr = some l → LoopValid l
  hold : ∀ breath nextUp floor search, p.phase = .Hold breath nextUp floor search →
    BreathValid breath ∧ floor.val ≤ 20160 ∧ SearchValid search p.config.max_stop_minutes.val
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub struct AscentPlanner {
    probe: DecoModel,
    config: AscentConfig,
    depth: Meters,
    stop_time: Minutes,
    travel_time: Minutes,
    started_above_ceiling: bool,
    /// The loop the ascent is made on, or `None` for open circuit.
    ccr: Option<Rebreather>,
    phase: Phase,
}
```

### `LegPlanned`

**Outcome.** Where a leg may end, its time and its gas. That the ceiling on arrival is no deeper than the end is `arrival` in `LegTaken`.

Lean, in [`Travel.lean`](DecoModel/Verification/Travel.lean):

```lean
/-- What a planned leg is. The gas is the best one here for a diver the ceiling holds,
and otherwise the best one for this depth and the next stop up. -/
def LegPlanned (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (leg : deco_core.plan.Leg) : Prop :=
  let c := p.config
  let target := targetFx (ceilingOf p.probe) c.stop_interval.val c.last_stop.val p.depth.val
  target ≤ leg.to.val ∧ leg.to.val ≤ p.depth.val ∧
    leg.duration.val = timeForFx (p.depth.val - leg.to.val) (rateAt c p.depth.val).val ∧
    ((target = p.depth.val ∧ bestGas c p.probe.environment gases p.depth.val p.depth.val = some leg.gas) ∨
      (target < p.depth.val ∧ legEndFx c p.probe.environment gases leg.gas p.depth.val target ≤ leg.to.val ∧
        bestGas c p.probe.environment gases p.depth.val
          (nextUpFx c.stop_interval.val c.last_stop.val p.depth.val) = some leg.gas))
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn plan_leg(
    probe: &DecoModel,
    gases: &[Gas],
    depth: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Leg, PlanError> {
    let target = next_target(probe.ceiling(), depth, config);
    if target >= depth {
        return Ok(Leg {
            gas: usable_gas(gases, depth, depth, config, env)?,
            to: depth,
            duration: Minutes::ZERO,
        });
    }
    let gas = travel_gas(gases, depth, config, env)?;
    let end = leg_end(gases, gas, depth, target, config, env);
    let (to, duration) = settle_leg(probe, depth, end, gas, config)?;
    debug_assert!(
        to >= target && to <= depth,
        "a leg ends between the ceiling and the diver"
    );
    Ok(Leg { gas, to, duration })
}

fn settle_leg(
    probe: &DecoModel,
    from: Meters,
    end: Meters,
    gas: Gas,
    config: &AscentConfig,
) -> Result<(Meters, Minutes), PlanError> {
    let mut to = end;
    let rate = config.ascent_rate_at(from);
    for _ in 0..LEG_REFINEMENTS {
        let duration = time_for(from - to, rate);
        let arrival = probe.ceiling_after_transit(from, to, duration, gas)?;
        let deeper = next_target(arrival, from, config);
        if deeper <= to {
            debug_assert!(to >= end, "a leg only gets shorter");
            return Ok((to, duration));
        }
        to = deeper;
    }
    Err(PlanError::NoProgress)
}
```

### `OnStop`

**Calculation.** The depths a leg up may end at: `stop` in `LegTaken`.

Lean, in [`Travel.lean`](DecoModel/Verification/Travel.lean):

```lean
/-- A depth stops are made at: a multiple of the stop interval, or the last stop. -/
def OnStop (c : deco_core.plan.AscentConfig) (depth : ℤ) : Prop :=
  c.stop_interval.val ∣ depth ∨ depth = c.last_stop.val
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub fn next_stop_depth(ceiling: Meters, interval: Meters) -> Meters {
    let ceiling = ceiling.non_negative();
    if interval <= Meters::ZERO {
        return ceiling;
    }
    let above = stop_depth_above(ceiling, interval);
    // Saturates towards the deeper side for an interval no dive could use.
    let depth = if above < ceiling {
        above + interval
    } else {
        above
    };
    debug_assert!(depth >= ceiling, "rounding is towards the deeper stop");
    depth
}
```

### `LegTaken`, `arrivedAt`, `SurfacedAt`, `StopBreath`, `TravelledOn`, `Travelled`

**Outcome.** One leg, and then one of four things: the diver surfaces, has to hold, may go on, or settles a stop that only a gas switch asks for. `SurfacedAt` does say that no ceiling is left. `arrival` leaves out a leg of no length: a diver who starts above the ceiling stays there.

Lean, in [`Travel.lean`](DecoModel/Verification/Travel.lean):

```lean
/-- A leg up, whatever is breathed on it: where it ends, how long it takes, and
the model after it. A leg that goes up ends no shallower than the ceiling is there,
and at a stop depth. `segment` is the leg as a segment of a dive, from its end and its time. -/
structure LegTaken (p : deco_core.plan.AscentPlanner) (segment : ℤ → ℕ → DecoSpec.Segment)
    (finish : deco_core.units.Meters) (t : deco_core.units.Minutes)
    (after : deco_core.model.DecoModel) : Prop where
  up : finish.val ≤ p.depth.val
  below_ceiling : targetFx (ceilingOf p.probe) p.config.stop_interval.val p.config.last_stop.val
    p.depth.val ≤ finish.val
  below_surface : 0 ≤ finish.val
  time : t.val = timeForFx (p.depth.val - finish.val) (rateAt p.config p.depth.val).val
  model : (finish.val = p.depth.val ∧ after = p.probe) ∨ (finish.val < p.depth.val ∧
    AfterSegment p.probe after (segment finish.val t.val.toNat))
  valid : ModelValid after
  arrival : finish.val < p.depth.val → ceilingOf after ≤ finish.val
  stop : finish.val < p.depth.val → OnStop p.config finish.val

/-- The planner after a leg. -/
def arrivedAt (p : deco_core.plan.AscentPlanner) (finish : deco_core.units.Meters)
    (time : deco_core.units.Minutes) (after : deco_core.model.DecoModel)
    (phase : deco_core.plan.Phase) : deco_core.plan.AscentPlanner :=
  { p with probe := after, depth := finish, travel_time := time, phase := phase }

/-- The planner has surfaced: no ceiling is left, and the totals are what it kept. -/
def SurfacedAt (p : deco_core.plan.AscentPlanner) (finish : deco_core.units.Meters)
    (time : deco_core.units.Minutes) (after : deco_core.model.DecoModel)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  finish.val = 0 ∧ ceilingPressureOf after ≤ after.environment.surface_pressure.val ∧
    ∃ totals, outcome = .Ok (.Surfaced totals) ∧ p' = arrivedAt p finish time after (.Surfaced totals) ∧
      totals.time_to_surface.val = min (p.stop_time.val + time.val) (2 ^ 63 - 1) ∧
      totals.stop_time = p.stop_time ∧ totals.started_above_ceiling = p.started_above_ceiling

/-- The gas or gases of a stop on open circuit: the best gas there, and the break gas if
breaks are due. -/
def StopBreath (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas) (depth : ℤ)
    (g : deco_core.gas.Gas) (breath : deco_core.model.Breath) : Prop :=
  match breakGasFx p.config p.probe.environment gases depth g with
  | none => breath = .Open g
  | some b => ∃ on off, breath = .Broken g { on := on, off := off, gas := b } ∧
      on.val = 60000 * p.config.break_on_minutes.val ∧
      off.val = 60000 * p.config.break_off_minutes.val

/-- What one step of travel does with the leg planned for it, when it gives no error. -/
def TravelledOn (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (leg : deco_core.plan.Leg)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  ∃ after time, LegPlanned p gases leg ∧
    LegTaken p (fun finish t => .move p.depth.val finish leg.gas.o2.val leg.gas.he.val t)
      leg.to leg.duration after ∧
    time.val = min (p.travel_time.val + leg.duration.val) (2 ^ 63 - 1) ∧
    (SurfacedAt p leg.to time after outcome p' ∨
      (0 < leg.to.val ∧ ∃ g breath nextUp floor,
        bestGas p.config p.probe.environment gases leg.to.val leg.to.val = some g ∧
        StopBreath p gases leg.to.val g breath ∧
        nextUp.val = nextUpFx p.config.stop_interval.val p.config.last_stop.val leg.to.val ∧
        floor = (if leg.gas = g then 0#u32 else p.config.gas_switch_minutes) ∧
        ((nextUp.val < ceilingOf after ∧ outcome = .Ok .Working ∧ ∃ search,
            searchOf search = DecoSpec.HoldSearch.init ∧
            p' = arrivedAt p leg.to time after (.Hold breath nextUp floor search)) ∨
          (ceilingOf after ≤ nextUp.val ∧ leg.to.val < p.depth.val ∧ floor.val = 0 ∧
            outcome = .Ok .Working ∧ p' = arrivedAt p leg.to time after .Travel) ∨
          (ceilingOf after ≤ nextUp.val ∧ leg.to.val < p.depth.val ∧ 0 < floor.val ∧
            Settled (arrivedAt p leg.to time after .Travel) breath floor.val outcome p'))))

/-- What one step of travel does on open circuit, when it gives no error. -/
def Travelled (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  ∃ leg, TravelledOn p gases leg outcome p'
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn travel(&mut self, gases: &[Gas]) -> Result<AscentStep, PlanError> {
    let env = *self.probe.environment();
    let leg = plan_leg(&self.probe, gases, self.depth, &self.config, &env)?;
    let mut probe = self.probe;
    probe.record_transit(self.depth, leg.to, leg.duration, leg.gas)?;
    let travel_time = self.travel_time + leg.duration;
    if leg.to <= Meters::ZERO {
        let above = self.started_above_ceiling;
        let totals = totals(&probe, self.stop_time, travel_time, above)?;
        self.arrive(probe, leg.to, travel_time, Phase::Surfaced(totals));
        return Ok(AscentStep::Surfaced(totals));
    }
    // At the stop, switch to the richest gas this depth allows.
    let gas = usable_gas(gases, leg.to, leg.to, &self.config, &env)?;
    let next_up = next_up(leg.to, &self.config)?;
    let floor = self.config.switch_hold(leg.gas, gas);
    debug_assert!(leg.to <= self.depth, "legs only go up");
    let breath = match breaks_at(gases, leg.to, gas, &self.config, &env) {
        Some(breaks) => Breath::Broken(gas, breaks),
        None => Breath::Open(gas),
    };
    if probe.ceiling() > next_up {
        let search = HoldSearch::new();
        let hold = Phase::Hold {
            gas: breath,
            next_up,
            floor,
            search,
        };
        self.arrive(probe, leg.to, travel_time, hold);
        return Ok(AscentStep::Working);
    }
    check_progress(self.depth, leg.to)?;
    self.arrive(probe, leg.to, travel_time, Phase::Travel);
    if floor == 0 {
        return Ok(AscentStep::Working);
    }
    self.settle(breath, floor)
}

fn totals(
    probe: &DecoModel,
    stop_time: Minutes,
    travel_time: Minutes,
    started_above_ceiling: bool,
) -> Result<AscentTotals, PlanError> {
    if probe.in_decompression() {
        return Err(PlanError::NoProgress);
    }
    let total = stop_time + travel_time;
    debug_assert!(stop_time <= total, "travel time is never negative");
    Ok(AscentTotals {
        time_to_surface: total,
        stop_time,
        started_above_ceiling,
    })
}
```

### `LoopTravelled`

**Outcome.** The same on a loop, without gases.

Lean, in [`Travel.lean`](DecoModel/Verification/Travel.lean):

```lean
/-- What one step of travel does on a loop, when it gives no error. -/
def LoopTravelled (p : deco_core.plan.AscentPlanner) (deep : deco_core.ccr.Rebreather)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  let l := loopAt p.config deep p.depth.val
  ∃ finish t after time,
    LegTaken p (fun f t => .loopMove p.depth.val f l.setpoint.val l.diluent.o2.val
      l.diluent.he.val t) finish t after ∧
    loopEndFx p.config deep p.depth.val (targetFx (ceilingOf p.probe) p.config.stop_interval.val
      p.config.last_stop.val p.depth.val) ≤ finish.val ∧
    time.val = min (p.travel_time.val + t.val) (2 ^ 63 - 1) ∧
    (SurfacedAt p finish time after outcome p' ∨
      (0 < finish.val ∧ outcome = .Ok .Working ∧ ∃ nextUp : deco_core.units.Meters,
        nextUp.val = nextUpFx p.config.stop_interval.val p.config.last_stop.val finish.val ∧
        ((nextUp.val < ceilingOf after ∧ ∃ search, searchOf search = DecoSpec.HoldSearch.init ∧
            p' = arrivedAt p finish time after
              (.Hold (.Loop (loopAt p.config deep finish.val)) nextUp 0#u32 search)) ∨
          (ceilingOf after ≤ nextUp.val ∧ finish.val < p.depth.val ∧
            p' = arrivedAt p finish time after .Travel))))
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn travel_loop(&mut self, deep: Rebreather) -> Result<AscentStep, PlanError> {
    let (from, config) = (self.depth, self.config);
    // The loop as it runs on this leg, and where the leg has to end for
    // the setpoint to change.
    let ccr = deep.at_setpoint(config.setpoint_at(from, deep.setpoint()));
    let mut to = next_target(self.probe.ceiling(), from, &config);
    to = rate_change_between(from, to, &config);
    for change in config.setpoints() {
        let at = config.setpoint_change_depth(change);
        let differs = config.setpoint_at(at, deep.setpoint()) != ccr.setpoint();
        if at > to && at < from && differs {
            to = at;
        }
    }
    let (to, duration) = settle_loop_leg(&self.probe, from, to, &ccr, &config)?;
    debug_assert!(to <= from, "legs only go up");
    let mut probe = self.probe;
    probe.record_loop_transit(from, to, duration, &ccr)?;
    let travel_time = self.travel_time + duration;
    if to <= Meters::ZERO {
        let above = self.started_above_ceiling;
        let totals = totals(&probe, self.stop_time, travel_time, above)?;
        self.arrive(probe, to, travel_time, Phase::Surfaced(totals));
        return Ok(AscentStep::Surfaced(totals));
    }
    let next_up = next_up(to, &config)?;
    // A stop is held at the setpoint in force at its depth.
    let held = deep.at_setpoint(config.setpoint_at(to, deep.setpoint()));
    let phase = if probe.ceiling() > next_up {
        Phase::Hold {
            gas: Breath::Loop(held),
            next_up,
            floor: 0,
            search: HoldSearch::new(),
        }
    } else {
        check_progress(from, to)?;
        Phase::Travel
    };
    self.arrive(probe, to, travel_time, phase);
    Ok(AscentStep::Working)
}

fn settle_loop_leg(
    probe: &DecoModel,
    from: Meters,
    end: Meters,
    ccr: &Rebreather,
    config: &AscentConfig,
) -> Result<(Meters, Minutes), PlanError> {
    let mut to = end;
    let rate = config.ascent_rate_at(from);
    for _ in 0..LEG_REFINEMENTS {
        let duration = time_for(from - to, rate);
        let arrival = probe.ceiling_after_loop_transit(from, to, duration, ccr)?;
        let deeper = next_target(arrival, from, config);
        if deeper <= to {
            debug_assert!(to >= end, "a leg only gets shorter");
            return Ok((to, duration));
        }
        to = deeper;
    }
    Err(PlanError::NoProgress)
}
```

### `StepTaken`

**Outcome.** In the travel phase any error is allowed, as long as the planner is unchanged. A leg of no length where no stop is needed is one.

Lean, in [`Planner.lean`](DecoModel/Verification/Planner.lean):

```lean
/-- What one call of `AscentPlanner::step` may do: in each phase what `DecoSpec` has the
planner do there, or an error. -/
def StepTaken (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas)
    (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError)
    (p' : deco_core.plan.AscentPlanner) : Prop :=
  match p.phase with
  | .Travel => (match p.ccr with
      | none => Travelled p gases outcome p'
      | some deep => LoopTravelled p deep outcome p') ∨ ((∃ e, outcome = .Err e) ∧ p' = p)
  | .Hold breath nextUp floor search => Tried p breath nextUp floor search outcome p'
  | .Surfaced totals => outcome = .Ok (.Surfaced totals) ∧ p' = p
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub fn step(&mut self, gases: &[Gas]) -> Result<AscentStep, PlanError> {
    match self.phase {
        Phase::Travel => match self.ccr {
            Some(ccr) => self.travel_loop(ccr),
            None => self.travel(gases),
        },
        Phase::Hold {
            gas,
            next_up,
            floor,
            search,
        } => self.try_hold(gas, next_up, floor, search),
        Phase::Surfaced(totals) => Ok(AscentStep::Surfaced(totals)),
    }
}
```

### `StartValid`

**Condition.** Every `ModelBuilt` model is one: `ModelBuilt.start`.

Lean, in [`Start.lean`](DecoModel/Verification/Start.lean):

```lean
/-- What a planner may be started from: a model whose site has at most 100 metres to the
bar, as `Environment::new` allows, and gradient factors of at most one. Every model the
public API makes is one (`ModelBuilt.start`). The settings are not here, because the
constructors check them. -/
structure StartValid (m : deco_core.model.DecoModel) : Prop where
  environment : EnvironmentValid m.environment
  water : m.environment.meters_per_bar.val ≤ 100000000
  low : m.gradient_factors.low.val ≤ 2 ^ 31
  high : m.gradient_factors.high.val ≤ 2 ^ 31
  reference : ∀ r ∈ referenceValue m.gradient_reference, 0 ≤ r ∧ r ≤ 2 ^ 44
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn new(
    environment: Environment,
    variant: Variant,
    gradient_factors: GradientFactors,
) -> Self {
    DecoModel {
        tissues: Tissues::equilibrated_internal(environment.surface_pressure(), Gas::AIR),
        oxygen: OxygenExposure::new(),
        environment,
        variant,
        gradient_factors,
        gradient_reference: None,
    }
}
```

### `Returned`, `Started`

**Outcome.** A diver above the ceiling goes down to the stop it asks for. When there is an error, the theorem does not say why.

Lean, in [`Start.lean`](DecoModel/Verification/Start.lean):

```lean
/-- `return_to_ceiling`: a diver no shallower than the ceiling stays. Any other goes down
to the stop the ceiling asks for, on a gas that may be breathed on the way. -/
def Returned (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (gases : List deco_core.gas.Gas) (c : deco_core.plan.AscentConfig)
    (depth : deco_core.units.Meters) (time : deco_core.units.Minutes)
    (after : deco_core.model.DecoModel) : Prop :=
  (ceilingOf m ≤ start.val ∧ depth = start ∧ time.val = 0 ∧ after = m) ∨
  (start.val < ceilingOf m ∧ depth.val = stopFx (ceilingOf m) c.stop_interval.val c.last_stop.val ∧
    time.val = timeForFx (depth.val - start.val) c.ascent_rate.val ∧
    ∃ g, bestGas c m.environment gases depth.val start.val = some g ∧
      AfterSegment m after (.move start.val depth.val g.o2.val g.he.val time.val.toNat))

/-- `DecoModel::ascent_planner` starts a planner that is valid, so `step_spec` holds from
its first call to its last. -/
def Started (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (gases : List deco_core.gas.Gas) (c : deco_core.plan.AscentConfig)
    (p : deco_core.plan.AscentPlanner) : Prop :=
  ConfigAccepted c ∧ ModelValid m ∧ Accepted m start ∧ gases ≠ [] ∧
    p.config = c ∧ p.stop_time.val = 0 ∧ p.ccr = none ∧ p.phase = .Travel ∧
    (p.started_above_ceiling = true ↔ start.val < ceilingOf m) ∧
    (start.val < ceilingOf m → c.require_below_ceiling = false) ∧
    Returned m start gases c p.depth p.travel_time p.probe
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn return_to_ceiling(
    probe: &mut DecoModel,
    from: Meters,
    gases: &[Gas],
    config: &AscentConfig,
    env: &Environment,
) -> Result<(Meters, Minutes), PlanError> {
    let ceiling = probe.ceiling();
    if from >= ceiling {
        return Ok((from, Minutes::ZERO));
    }
    let to = stop_at_or_below(ceiling, config);
    // Within its limit at the stop, and breathable where the diver is now.
    let gas = usable_gas(gases, to, from, config, env)?;
    let minutes = time_for(to - from, config.ascent_rate);
    debug_assert!(
        minutes > Minutes::ZERO,
        "the first stop is deeper than the diver"
    );
    probe.record_transit(from, to, minutes, gas)?;
    Ok((to, minutes))
}

pub fn ascent_planner(
    &self,
    from_depth: Meters,
    gases: &[Gas],
    config: &AscentConfig,
) -> Result<AscentPlanner, PlanError> {
    config.validate()?;
    check_start(from_depth, self.environment())?;
    self.validate()?;
    let started_above_ceiling = from_depth < self.ceiling();
    if started_above_ceiling && config.require_below_ceiling {
        return Err(PlanError::AboveCeiling);
    }
    if gases.is_empty() {
        return Err(PlanError::NoGases);
    }
    debug_assert!(from_depth >= Meters::ZERO, "the start was validated");
    let env = *self.environment();
    let mut probe = *self;
    let (depth, travel_time) = return_to_ceiling(&mut probe, from_depth, gases, config, &env)?;
    Ok(AscentPlanner {
        probe,
        config: *config,
        depth,
        stop_time: Minutes::ZERO,
        travel_time,
        started_above_ceiling,
        ccr: None,
        phase: Phase::Travel,
    })
}
```

### `LoopReturned`, `LoopStarted`

**Outcome.** The same on a loop.

Lean, in [`Start.lean`](DecoModel/Verification/Start.lean):

```lean
/-- Where `loop_ascent_planner` starts from: the diver's depth, or, above the ceiling,
the stop the ceiling asks for, reached on the loop. -/
def LoopReturned (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (deep : deco_core.ccr.Rebreather) (c : deco_core.plan.AscentConfig)
    (depth : deco_core.units.Meters) (time : deco_core.units.Minutes)
    (after : deco_core.model.DecoModel) : Prop :=
  (ceilingOf m ≤ start.val ∧ depth = start ∧ time.val = 0 ∧ after = m) ∨
  (start.val < ceilingOf m ∧ depth.val = stopFx (ceilingOf m) c.stop_interval.val c.last_stop.val ∧
    time.val = timeForFx (depth.val - start.val) c.ascent_rate.val ∧
    AfterSegment m after (.loopMove start.val depth.val deep.setpoint.val deep.diluent.o2.val
      deep.diluent.he.val time.val.toNat))

/-- `DecoModel::loop_ascent_planner` starts a planner that is valid, on a loop that may be
breathed at the start and wherever its setpoint changes. -/
def LoopStarted (m : deco_core.model.DecoModel) (start : deco_core.units.Meters)
    (deep : deco_core.ccr.Rebreather) (c : deco_core.plan.AscentConfig)
    (p : deco_core.plan.AscentPlanner) : Prop :=
  ConfigAccepted c ∧ ModelValid m ∧ Accepted m start ∧
    p.config = c ∧ p.stop_time.val = 0 ∧ p.ccr = some deep ∧ p.phase = .Travel ∧
    (p.started_above_ceiling = true ↔ start.val < ceilingOf m) ∧
    (start.val < ceilingOf m → c.require_below_ceiling = false) ∧
    LoopReturned m start deep c p.depth p.travel_time p.probe ∧
    LoopBreathable c m.environment deep p.depth.val ∧ ∀ s ∈ setpointsOf c,
      changeDepth c s < p.depth.val → LoopBreathable c m.environment deep (changeDepth c s)
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub fn loop_ascent_planner(
    &self,
    from_depth: Meters,
    ccr: &Rebreather,
    config: &AscentConfig,
) -> Result<LoopAscentPlanner, PlanError> {
    config.validate()?;
    check_start(from_depth, self.environment())?;
    self.validate()?;
    let ceiling = self.ceiling();
    let started_above_ceiling = from_depth < ceiling;
    if started_above_ceiling && config.require_below_ceiling {
        return Err(PlanError::AboveCeiling);
    }
    let mut probe = *self;
    let (mut depth, mut travel_time) = (from_depth, Minutes::ZERO);
    if started_above_ceiling {
        depth = stop_at_or_below(ceiling, config);
        travel_time = time_for(depth - from_depth, config.ascent_rate);
        probe.record_loop_transit(from_depth, depth, travel_time, ccr)?;
    }
    check_loop_oxygen(ccr, depth, config, self.environment())?;
    debug_assert!(depth >= from_depth, "a plan starts at or below the diver");
    Ok(LoopAscentPlanner(AscentPlanner {
        probe,
        config: *config,
        depth,
        stop_time: Minutes::ZERO,
        travel_time,
        started_above_ceiling,
        ccr: Some(*ccr),
        phase: Phase::Travel,
    }))
}
```

### `Plans`, `Reported`

**Outcome.** The plan is what calling `step` again and again gives. `Plans` lists every way it can end.

Lean, in [`Plan.lean`](DecoModel/Verification/Plan.lean):

```lean
/-- A plan worked out a step at a time: what calling `step` on a planner, up to `budget`
times, comes to. It lists the stops in order, at most `room` of them, and ends where the
planner surfaces, a call fails, the budget is spent or there is no room for a stop. -/
inductive Plans (step : deco_core.plan.AscentPlanner →
    RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
      deco_core.plan.AscentPlanner)) :
    deco_core.plan.AscentPlanner → ℕ → ℕ → List deco_core.plan.Stop →
      core.result.Result deco_core.plan.AscentTotals deco_core.error.PlanError → Prop
  | spent (p room) : Plans step p 0 room [] (.Err .BudgetExceeded)
  | failed {p p' budget room e} : step p = ok (.Err e, p') →
      Plans step p (budget + 1) room [] (.Err e)
  | surfaced {p p' budget room t} : step p = ok (.Ok (.Surfaced t), p') →
      Plans step p (budget + 1) room [] (.Ok t)
  | working {p p' budget room stops r} : step p = ok (.Ok .Working, p') →
      Plans step p' budget room stops r → Plans step p (budget + 1) room stops r
  | stop {p p' budget room s stops r} : step p = ok (.Ok (.Stop s), p') →
      Plans step p' budget room stops r → Plans step p (budget + 1) (room + 1) (s :: stops) r
  | full {p p' budget s} : step p = ok (.Ok (.Stop s), p') →
      Plans step p (budget + 1) 0 [] (.Err .BufferTooSmall)

/-- What a planning call returns for such a plan: the stops are written from the start of
the buffer, the rest of it is untouched, and the summary has those stops and the
planner's totals. -/
def Reported (buffer : List deco_core.plan.Stop) (stops : List deco_core.plan.Stop)
    (r : core.result.Result deco_core.plan.AscentTotals deco_core.error.PlanError)
    (outcome : core.result.Result deco_core.plan.AscentSummary deco_core.error.PlanError)
    (out : Slice deco_core.plan.Stop) : Prop :=
  stops.length ≤ buffer.length ∧ out.val = stops ++ buffer.drop stops.length ∧
  match r with
  | .Err e => outcome = .Err e
  | .Ok t => ∃ s, outcome = .Ok s ∧ s.stops.val = stops ∧ s.time_to_surface = t.time_to_surface ∧
      s.stop_time = t.stop_time ∧ s.started_above_ceiling = t.started_above_ceiling
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) fn run<'o>(
    &mut self,
    gases: &[Gas],
    out: &'o mut [Stop],
) -> Result<AscentSummary<'o>, PlanError> {
    let mut budget = self.config.max_iterations;
    let mut written = 0usize;
    // bound: every pass spends budget, capped at `MAX_PLAN_ITERATIONS`.
    loop {
        spend_iteration(&mut budget)?;
        match self.step(gases)? {
            AscentStep::Working => {}
            AscentStep::Stop(stop) => written = write_stop(out, written, stop)?,
            AscentStep::Surfaced(totals) => {
                debug_assert!(written <= out.len(), "never write past the buffer");
                return Ok(AscentSummary::of(written_prefix(out, written), totals));
            }
        }
    }
}
```

### `GoesOn`, `EndsWithin`, `stopsAbove`, `callsPerStop`, `callsNeeded`

**Outcome.** The planner is over within `callsNeeded` calls of `step`. `searchFuel` is the most trials one stop takes.

Lean, in [`Plan.lean`](DecoModel/Verification/Plan.lean), [`Ends.lean`](DecoModel/Verification/Ends.lean):

```lean
/-- The planner goes on after this answer. -/
def GoesOn (outcome : core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError) :
    Prop := outcome = .Ok .Working ∨ ∃ s, outcome = .Ok (.Stop s)

/-- Within `n` calls of `step` one surfaces the diver or returns an error. -/
def EndsWithin (step : deco_core.plan.AscentPlanner →
    RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
      deco_core.plan.AscentPlanner)) : ℕ → deco_core.plan.AscentPlanner → Prop
  | 0, _ => False
  | n + 1, p => ∃ o p', step p = ok (o, p') ∧ (GoesOn o → EndsWithin step n p')

/-- How many stop depths there are between a depth and the surface. -/
def stopsAbove (c : deco_core.plan.AscentConfig) (depth : ℤ) : ℕ :=
  ((depth - 1) / c.stop_interval.val).toNat + if c.last_stop.val < depth then 1 else 0

/-- The most calls a planner may need at one depth, and one more. -/
def callsPerStop (c : deco_core.plan.AscentConfig) : ℕ :=
  2 * DecoSpec.searchFuel c.max_stop_minutes.val + 3

/-- The most calls of `step` a plan from `depth` takes. -/
def callsNeeded (c : deco_core.plan.AscentConfig) (depth : ℤ) : ℕ :=
  (stopsAbove c depth + 1) * callsPerStop c
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub enum AscentStep {
    /// Work was done and there is nothing to report yet. Step again.
    Working,
    /// A stop was settled. Stops arrive in ascent order.
    Stop(Stop),
    /// The diver has surfaced and the plan is complete.
    Surfaced(AscentTotals),
}

fn check_progress(from: Meters, to: Meters) -> Result<(), PlanError> {
    if to < from {
        Ok(())
    } else {
        Err(PlanError::NoProgress)
    }
}
```

### `SettledGas`

**Condition.** What that asks of the start, on open circuit only. It holds at every stop depth.

Lean, in [`Ends.lean`](DecoModel/Verification/Ends.lean):

```lean
/-- The gas for a stop at the depth the planner is at is also the one to leave it on, or
no time is asked for to change gas. It holds at every stop depth; it says something only
of a start between two stops. -/
def SettledGas (p : deco_core.plan.AscentPlanner) (gases : List deco_core.gas.Gas) : Prop :=
  p.ccr = none → OnStop p.config p.depth.val ∨ p.config.gas_switch_minutes.val = 0 ∨
    bestGas p.config p.probe.environment gases p.depth.val p.depth.val =
      bestGas p.config p.probe.environment gases p.depth.val
        (nextUpFx p.config.stop_interval.val p.config.last_stop.val p.depth.val)
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
fn travel_gas(
    gases: &[Gas],
    depth: Meters,
    config: &AscentConfig,
    env: &Environment,
) -> Result<Gas, PlanError> {
    let up = next_up(depth, config)?;
    usable_gas(gases, depth, up, config, env)
}
```

## No-stop limits

### `SupplyValid`

**Condition.** A gas, or a loop, as its own constructor makes it.

Lean, in [`NoStop.lean`](DecoModel/Verification/NoStop.lean):

```lean
/-- A supply the API can build. -/
def SupplyValid : deco_core.model.Supply → Prop
  | .Open g => GasValid g
  | .Loop c => LoopValid c
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub(crate) enum Supply {
    Open(Gas),
    Loop(Rebreather),
}
```

### `supplyDrive`, `breathedFx`, `supplyPpo2Fx`

**Calculation.** The inert gas and the oxygen a diver breathes at one pressure. On a loop they are what the rows under The loop say.

Lean, in [`NoStop.lean`](DecoModel/Verification/NoStop.lean):

```lean
/-- What a supply does to the ambient pressure and the gas: `loopDrive` for a loop, and
nothing for open circuit. -/
def supplyDrive (s : deco_core.model.Supply) (helium : Bool) (p : ℤ) : ℤ × ℕ :=
  match s with
  | .Open g => (0, DecoSpec.gasShare helium g.o2.val g.he.val)
  | .Loop c => DecoSpec.loopDrive c.setpoint.val c.diluent.o2.val c.diluent.he.val helium p

/-- The inert gas pressure a diver breathes from a supply at an ambient pressure. -/
def breathedFx (s : deco_core.model.Supply) (p : ℤ) (helium : Bool) : ℤ :=
  DecoSpec.inspiredFx (p - (supplyDrive s helium p).1) (supplyDrive s helium p).2

/-- The oxygen pressure the clocks run on. -/
def supplyPpo2Fx (s : deco_core.model.Supply) (p : ℤ) : ℤ :=
  match s with
  | .Open g => DecoSpec.openPpo2Fx g.o2.val p
  | .Loop c => DecoSpec.loopPpo2Fx c.setpoint.val c.diluent.o2.val p
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn drive_at(self, ambient: Bar) -> (Bar, Gas) {
    match self {
        Supply::Open(gas) => (Bar::ZERO, gas),
        Supply::Loop(ccr) => ccr.drive_at(ambient),
    }
}
```

### `HeldAt`

**Outcome.** The model after a stay. Only `Stepped` says what the tissues and clocks are.

Lean, in [`NoStop.lean`](DecoModel/Verification/NoStop.lean):

```lean
/-- `r` is `m` after `t` milliseconds at the pressure `p`. The model's own check may
still refuse it. -/
def HeldAt (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply) (t : ℕ)
    (r : deco_core.model.DecoModel) : Prop :=
  (t = 0 ∧ r = m) ∨
    (0 < t ∧ Stepped m r
      (fun h helium T => DecoSpec.fxStep T (breathedFx s p helium) (breathedFx s p helium) t h)
      [⟨supplyPpo2Fx s p, 0, t⟩])
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn owes_after(
    &self,
    ambient: Bar,
    duration: Minutes,
    supply: Supply,
) -> Result<bool, crate::Error> {
    let mut probe = *self;
    let outcome = match supply {
        Supply::Open(gas) => probe.record_pressure(ambient, duration, gas),
        Supply::Loop(ccr) => probe.record_loop_pressure(ambient, duration, &ccr),
    };
    outcome?;
    Ok(probe.in_decompression())
}
```

### `SettledAt`

**Outcome.** The model after an endless stay: every tension is the pressure breathed.

Lean, in [`NoStop.lean`](DecoModel/Verification/NoStop.lean):

```lean
/-- `r` is `m` with every compartment settled at the pressure `p`, as after an endless
stay there. The clocks stay as they were. -/
def SettledAt (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply)
    (r : deco_core.model.DecoModel) : Prop :=
  (∀ i, (entryAt r.tissues.n2 i).val = breathedFx s p false ∧
    (entryAt r.tissues.he i).val = breathedFx s p true) ∧
  referenceValue r.gradient_reference =
    DecoSpec.refreshFx m.gradient_factors.low.val m.environment.surface_pressure.val
      (totalFx r.tissues) (blendedAFx r.tissues m.variant) (blendedBFx r.tissues m.variant)
      (owesFx m.environment.surface_pressure.val m.gradient_factors.high.val (totalFx r.tissues)
        (blendedAFx r.tissues m.variant) (blendedBFx r.tissues m.variant))
      (referenceValue m.gradient_reference) ∧
  r = { m with tissues := r.tissues, gradient_reference := r.gradient_reference }
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn owes_at_equilibrium(&self, ambient: Bar, supply: Supply) -> Result<bool, crate::Error> {
    let (shift, gas) = supply.drive_at(ambient);
    let mut settled = *self;
    settled.tissues = Tissues::equilibrated_internal(ambient - shift, gas);
    settled.refresh_gradient_reference();
    settled.validate()?;
    Ok(settled.in_decompression())
}
```

### `OwesStop`

**Calculation.** The ceiling is deeper than the surface.

Lean, in [`NoStop.lean`](DecoModel/Verification/NoStop.lean):

```lean
/-- The model owes a stop: its ceiling is deeper than the surface. -/
def OwesStop (m : deco_core.model.DecoModel) : Prop :=
  m.environment.surface_pressure.val < ceilingPressureOf m
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn in_decompression(&self) -> bool {
    self.ceiling_pressure() > self.environment.surface_pressure()
}
```

### `Owing`, `CheckFails`

**Outcome.** `Stepped` fixes every tension, clock and reference, so there is only one model to speak of.

Lean, in [`NoStop.lean`](DecoModel/Verification/NoStop.lean):

```lean
/-- Some model `After` allows, which the model's check passes, owes a stop or does not. -/
def Owing (After : deco_core.model.DecoModel → Prop) (owes : Prop) : Prop :=
  ∃ r, After r ∧ ModelValid r ∧ (OwesStop r ↔ owes)

/-- Some model `After` allows is one the model's check refuses. -/
def CheckFails (After : deco_core.model.DecoModel → Prop) : Prop :=
  ∃ r, After r ∧ ¬ Holds r.tissues r.oxygen
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn owes_after(
    &self,
    ambient: Bar,
    duration: Minutes,
    supply: Supply,
) -> Result<bool, crate::Error> {
    let mut probe = *self;
    let outcome = match supply {
        Supply::Open(gas) => probe.record_pressure(ambient, duration, gas),
        Supply::Loop(ccr) => probe.record_loop_pressure(ambient, duration, &ccr),
    };
    outcome?;
    Ok(probe.in_decompression())
}
```

### `saturationTime`, `NoStop`, `NoStopAt`, `NoStopUnder`

**Outcome.** A limit owes no stop, and one millisecond more does. **It does not say that no shorter time owes one**: the search tries 32 times on the way, and could step over a stop that comes and goes.

Lean, in [`NoStop.lean`](DecoModel/Verification/NoStop.lean):

```lean
/-- `NDL_SATURATION`: 6350 minutes. -/
def saturationTime : ℤ := 381000000

/-- What `no_stop_limit` may answer. -/
def NoStop (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply) (horizon : ℤ)
    (Refused : Prop) :
    core.result.Result deco_core.model.Ndl deco_core.error.Error → Prop
  | .Ok .AlreadyInDecompression => OwesStop m
  | .Ok (.Limit t) => ¬ OwesStop m ∧ ¬ Refused ∧ 0 ≤ t.val ∧ t.val < horizon ∧
      Owing (HeldAt m p s t.val.toNat) False ∧ Owing (HeldAt m p s (t.val.toNat + 1)) True
  | .Ok (.BeyondHorizon h) => ¬ OwesStop m ∧ ¬ Refused ∧ h.val = horizon ∧
      Owing (HeldAt m p s horizon.toNat) False
  | .Ok .Unlimited => ¬ OwesStop m ∧ ¬ Refused ∧ saturationTime ≤ horizon ∧
      Owing (HeldAt m p s horizon.toNat) False ∧ Owing (SettledAt m p s) False
  | .Err _ => Refused ∨ CheckFails (SettledAt m p s) ∨
      ∃ t : ℕ, (t : ℤ) ≤ horizon ∧ CheckFails (HeldAt m p s t)

/-- The answers at a depth. -/
def NoStopAt (m : deco_core.model.DecoModel) (d : ℤ) (s : deco_core.model.Supply) (horizon : ℤ)
    (r : core.result.Result deco_core.model.Ndl deco_core.error.Error) : Prop :=
  let p := DecoSpec.ambientFx m.environment.surface_pressure.val
    m.environment.meters_per_bar.val.toNat d
  NoStop m p s horizon (d < 0 ∨ horizon ≤ 0 ∨ ¬ (0 < p ∧ p ≤ 2 ^ 44)) r

/-- The answers at an absolute pressure. -/
def NoStopUnder (m : deco_core.model.DecoModel) (p : ℤ) (s : deco_core.model.Supply)
    (horizon : ℤ) (r : core.result.Result deco_core.model.Ndl deco_core.error.Error) : Prop :=
  NoStop m p s horizon (horizon ≤ 0 ∨ ¬ (0 < p ∧ p ≤ 2 ^ 44)) r
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn no_stop_limit(
    &self,
    ambient: Bar,
    field: Field,
    supply: Supply,
    horizon: Minutes,
) -> Result<Ndl, crate::Error> {
    crate::error::positive(horizon.0, Field::Duration)?;
    if self.in_decompression() {
        return Ok(Ndl::AlreadyInDecompression);
    }
    crate::error::pressure(ambient, field)?;
    let Some((clean, owing)) = self.first_owing_sample(ambient, supply, horizon)? else {
        let settled =
            horizon >= NDL_SATURATION && !self.owes_at_equilibrium(ambient, supply)?;
        return Ok(if settled {
            Ndl::Unlimited
        } else {
            Ndl::BeyondHorizon(horizon)
        });
    };
    debug_assert!(owing <= horizon, "samples stay inside the horizon");
    // An obligation starts somewhere between the two samples.
    let limit = self.last_clean_time(ambient, supply, clean, owing)?;
    Ok(Ndl::Limit(limit))
}

fn first_owing_sample(
    &self,
    ambient: Bar,
    supply: Supply,
    horizon: Minutes,
) -> Result<Option<(Minutes, Minutes)>, crate::Error> {
    let mut clean = Minutes::ZERO;
    for k in 0..NDL_SAMPLES {
        // Never backwards, however the powers of two round.
        let sample = sample_time(k, horizon).max(clean);
        debug_assert!(sample <= horizon, "samples stay inside the horizon");
        if self.owes_after(ambient, sample, supply)? {
            return Ok(Some((clean, sample)));
        }
        clean = sample;
    }
    Ok(None)
}

fn last_clean_time(
    &self,
    ambient: Bar,
    supply: Supply,
    mut lo: Minutes,
    mut hi: Minutes,
) -> Result<Minutes, crate::Error> {
    for _ in 0..LIMIT_ITERATIONS {
        let mid = lo + Minutes((hi - lo).0 / 2);
        if mid <= lo {
            break;
        }
        if self.owes_after(ambient, mid, supply)? {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    debug_assert!(lo <= hi, "the bracket never turns inside out");
    Ok(lo)
}
```

## The wait before an altitude

### `RestedFor`

**Outcome.** A stay at the surface on air, and then no gradient reference. `450971566` is 21% oxygen.

Lean, in [`Altitude.lean`](DecoModel/Verification/Altitude.lean):

```lean
/-- `r` is `m` after `t` milliseconds at the surface on air. The model's own check may
still refuse it. -/
def RestedFor (m : deco_core.model.DecoModel) (t : ℕ) (r : deco_core.model.DecoModel) : Prop :=
  (t = 0 ∧ r = m) ∨
    (0 < t ∧ Rested m
      (fun h helium T =>
        let inspired := DecoSpec.inspiredFx m.environment.surface_pressure.val
          (DecoSpec.gasShare helium 450971566 0)
        DecoSpec.fxStep T inspired inspired t h)
      [⟨DecoSpec.openPpo2Fx 450971566 m.environment.surface_pressure.val, 0, t⟩] r)
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn surface_interval(&mut self, duration: Minutes) -> Result<(), crate::Error> {
    crate::error::nonnegative(duration.0, Field::Duration)?;
    if duration == Minutes::ZERO {
        return Ok(());
    }
    let mut next = *self;
    next.surface_interval_unchecked(duration);
    next.validate()?;
    *self = next;
    Ok(())
}
```

### `Blocked`

**Outcome.** `Rested` fixes every tension, so there is only one model to speak of.

Lean, in [`Altitude.lean`](DecoModel/Verification/Altitude.lean):

```lean
/-- After `t` milliseconds of rest the ceiling is deeper than the pressure `p`, or it is
not. -/
def Blocked (m : deco_core.model.DecoModel) (p : ℤ) (t : ℕ) (blocked : Prop) : Prop :=
  ∃ r, RestedFor m t r ∧ ModelValid r ∧ (p < ceilingPressureOf r ↔ blocked)
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
fn blocked_after(&self, ambient: Bar, wait: Minutes) -> Result<bool, crate::Error> {
    let mut probe = *self;
    probe.surface_interval(wait)?;
    Ok(probe.ceiling_pressure() > ambient)
}
```

### `WaitFor`, `WaitForAltitude`

**Outcome.** The altitude is permitted after the wait and at the horizon, and a millisecond less is not enough. **It does not say that it is permitted all the time in between.**

Lean, in [`Altitude.lean`](DecoModel/Verification/Altitude.lean):

```lean
/-- What the search for a wait may answer, for an altitude with the pressure `p`. -/
def WaitFor (m : deco_core.model.DecoModel) (p horizon : ℤ) :
    core.result.Result (core.option.Option deco_core.units.Minutes) deco_core.error.Error → Prop
  | .Ok (.Some t) => 0 < horizon ∧ 0 ≤ t.val ∧ t.val ≤ horizon ∧
      Blocked m p t.val.toNat False ∧ (0 < t.val → Blocked m p (t.val.toNat - 1) True) ∧
      Blocked m p horizon.toNat False
  | .Ok .None => 0 < horizon ∧ Blocked m p horizon.toNat True
  | .Err _ => horizon ≤ 0 ∨ ∃ t : ℕ, (t : ℤ) ≤ horizon ∧ CheckFails (RestedFor m t)

/-- The answers for an altitude, at the pressure `atmospheric_pressure` gives it. -/
def WaitForAltitude (m : deco_core.model.DecoModel) (altitude : deco_core.units.Meters)
    (horizon : ℤ)
    (r : core.result.Result (core.option.Option deco_core.units.Minutes) deco_core.error.Error) :
    Prop :=
  ∃ p, deco_core.environment.atmospheric_pressure altitude = ok p ∧ WaitFor m p.val horizon r
```

Rust, in [`model.rs`](../../src/model.rs):

```rust
pub fn time_to_altitude_within(
    &self,
    altitude: Meters,
    horizon: Minutes,
) -> Result<Option<Minutes>, crate::Error> {
    crate::error::positive(horizon.0, Field::Duration)?;
    let ambient = atmospheric_pressure(altitude);
    let Some((blocked, clear)) = self.last_blocked_sample(ambient, horizon)? else {
        return Ok(None);
    };
    debug_assert!(clear <= horizon, "samples stay inside the horizon");
    let wait = self.first_clear_wait(ambient, blocked, clear)?;
    Ok(Some(wait))
}

fn last_blocked_sample(
    &self,
    ambient: Bar,
    horizon: Minutes,
) -> Result<Option<(Minutes, Minutes)>, crate::Error> {
    let mut blocked = Minutes::ZERO;
    let mut clear = Minutes::ZERO;
    let mut waiting = self.ceiling_pressure() > ambient;
    let mut sample = Minutes::ZERO;
    for k in 0..NDL_SAMPLES {
        // Never backwards, however the powers of two round.
        sample = sample_time(k, horizon).max(sample);
        debug_assert!(sample <= horizon, "samples stay inside the horizon");
        if self.blocked_after(ambient, sample)? {
            waiting = true;
            blocked = sample;
        } else if waiting {
            waiting = false;
            clear = sample;
        }
    }
    Ok(if waiting {
        None
    } else {
        Some((blocked, clear))
    })
}

fn first_clear_wait(
    &self,
    ambient: Bar,
    mut lo: Minutes,
    mut hi: Minutes,
) -> Result<Minutes, crate::Error> {
    for _ in 0..LIMIT_ITERATIONS {
        let mid = lo + Minutes((hi - lo).0 / 2);
        if mid <= lo {
            break;
        }
        if self.blocked_after(ambient, mid)? {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    debug_assert!(lo <= hi, "the bracket never turns inside out");
    Ok(hi)
}
```

## The gas helpers

### `mixWeight`, `densityFx`

**Calculation.** Rounded to a tenth of a g/m³ and then down to a whole one.

Lean, in [`Mixes.lean`](DecoModel/Verification/Mixes.lean):

```lean
/-- The weight of a mix at 1 bar, in tenths of a g/m³ and steps of `2^-31`. -/
def mixWeight (g : deco_core.gas.Gas) : ℕ :=
  g.o2.val * 14102 + nitrogenShare g * 12346 + g.he.val * 1764

/-- `Gas::density`, in g/m³. -/
def densityFx (g : deco_core.gas.Gas) (p : ℤ) : ℕ :=
  ((p.toNat * mixWeight g + 2 ^ 39) / 2 ^ 40 + 5 * 2 ^ 31) / 2 ^ 31 / 10
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn density(self, ambient: Bar) -> u32 {
    // Tenths of a g/m³ per bar, in steps of 2^-31. Below 2^45.
    let part = |share: Fraction, density: u64| u64::from(share.to_bits()).wrapping_mul(density);
    let per_bar = part(self.o2, OXYGEN_DENSITY)
        .wrapping_add(part(self.n2(), NITROGEN_DENSITY))
        .wrapping_add(part(self.he, HELIUM_DENSITY));
    debug_assert!(per_bar < 1 << 45, "no mix is denser than oxygen");
    let steps = mul_shift(ambient.0.max(0).unsigned_abs(), per_bar, BITS);
    let tenths = steps.saturating_add(5 << 31) >> 31;
    u32::try_from(tenths / 10).unwrap_or(u32::MAX)
}
```

### `flatPressureFx`

**Calculation.** Depths count from a flat 1 bar, as for `max_operating_depth`.

Lean, in [`Mixes.lean`](DecoModel/Verification/Mixes.lean):

```lean
/-- The pressure at a depth under a flat 1 bar surface, held at `i64::MAX`. -/
def flatPressureFx (mpb : ℕ) (depth : ℤ) : ℤ :=
  min (DecoSpec.ambientFx (2 ^ 40) mpb depth) (2 ^ 63 - 1)
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn best_mix(
    depth: Meters,
    max_ppo2: Bar,
    narcotic_depth: Meters,
    narcotic: Narcotic,
    meters_per_bar: Meters,
) -> Option<Self> {
    if depth.min(narcotic_depth) < Meters::ZERO
        || max_ppo2 <= Bar::ZERO
        || meters_per_bar <= Meters::ZERO
    {
        return None;
    }
    let ambient = FLAT_SURFACE + water_pressure(depth, meters_per_bar);
    let on_air = FLAT_SURFACE + water_pressure(narcotic_depth, meters_per_bar);
    let o2 = share_within(max_ppo2, ambient);
    // Everything but the helium.
    let rest = match narcotic {
        Narcotic::Nitrogen => {
            let n2 = share_within(Bar(portion(on_air.0, Gas::AIR.n2())), ambient);
            Fraction::from_bits(o2.to_bits().saturating_add(n2.to_bits()))
        }
        Narcotic::NitrogenAndOxygen => share_within(on_air, ambient),
    };
    debug_assert!(rest <= Fraction::ONE, "a share is at most the whole");
    Some(Gas::new_unchecked(o2.min(rest), rest.complement()))
}
```

### `airNitrogen`, `onAirFx`, `narcoticDepthFx`

**Calculation.** `450971566` is 21% oxygen, so `airNitrogen` is 79%.

Lean, in [`Mixes.lean`](DecoModel/Verification/Mixes.lean):

```lean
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
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn equivalent_narcotic_depth(
    self,
    depth: Meters,
    narcotic: Narcotic,
    meters_per_bar: Meters,
) -> Meters {
    let ambient = FLAT_SURFACE + water_pressure(depth, meters_per_bar);
    let on_air = match narcotic {
        Narcotic::Nitrogen => divide_by_share(portion(ambient.0, self.n2()), Gas::AIR.n2()),
        Narcotic::NitrogenAndOxygen => portion(ambient.0, self.he.complement()),
    };
    water_depth(Bar(on_air) - FLAT_SURFACE, meters_per_bar, false).non_negative()
}
```

### `shareWithinFx`

**Calculation.** The quotient can be a step over, so one is taken off.

Lean, in [`Mixes.lean`](DecoModel/Verification/Mixes.lean):

```lean
/-- `share_within`: the share of `ambient` that comes to `limit`, rounded down. -/
def shareWithinFx (limit ambient : ℤ) : ℕ :=
  if ambient ≤ limit then 2 ^ 31
  else DecoSpec.shareFx limit.toNat ambient.toNat / 2 ^ 33 - 1
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
fn share_within(limit: Bar, ambient: Bar) -> Fraction {
    if limit >= ambient {
        return Fraction::ONE;
    }
    let part = share(
        limit.0.max(0).unsigned_abs(),
        ambient.0.max(0).unsigned_abs(),
    );
    // The quotient can be a step over.
    let steps = u32::try_from(part >> 33).unwrap_or(0);
    Fraction::from_bits(steps.saturating_sub(1))
}
```

### `notHeliumFx`, `bestMixFx`

**Calculation.** The oxygen and the helium.

Lean, in [`Mixes.lean`](DecoModel/Verification/Mixes.lean):

```lean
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
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn best_mix(
    depth: Meters,
    max_ppo2: Bar,
    narcotic_depth: Meters,
    narcotic: Narcotic,
    meters_per_bar: Meters,
) -> Option<Self> {
    if depth.min(narcotic_depth) < Meters::ZERO
        || max_ppo2 <= Bar::ZERO
        || meters_per_bar <= Meters::ZERO
    {
        return None;
    }
    let ambient = FLAT_SURFACE + water_pressure(depth, meters_per_bar);
    let on_air = FLAT_SURFACE + water_pressure(narcotic_depth, meters_per_bar);
    let o2 = share_within(max_ppo2, ambient);
    // Everything but the helium.
    let rest = match narcotic {
        Narcotic::Nitrogen => {
            let n2 = share_within(Bar(portion(on_air.0, Gas::AIR.n2())), ambient);
            Fraction::from_bits(o2.to_bits().saturating_add(n2.to_bits()))
        }
        Narcotic::NitrogenAndOxygen => share_within(on_air, ambient),
    };
    debug_assert!(rest <= Fraction::ONE, "a share is at most the whole");
    Some(Gas::new_unchecked(o2.min(rest), rest.complement()))
}
```

### `Sensible`

**Outcome.** There is a mix exactly for these inputs.

Lean, in [`Mixes.lean`](DecoModel/Verification/Mixes.lean):

```lean
/-- The inputs `Gas::best_mix` has an answer for. -/
def Sensible (d : deco_core.units.Meters) (limit : deco_core.units.Bar)
    (nd mpb : deco_core.units.Meters) : Prop :=
  0 ≤ d.val ∧ 0 ≤ nd.val ∧ 0 < limit.val ∧ 0 < mpb.val
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn best_mix(
    depth: Meters,
    max_ppo2: Bar,
    narcotic_depth: Meters,
    narcotic: Narcotic,
    meters_per_bar: Meters,
) -> Option<Self> {
    if depth.min(narcotic_depth) < Meters::ZERO
        || max_ppo2 <= Bar::ZERO
        || meters_per_bar <= Meters::ZERO
    {
        return None;
    }
    let ambient = FLAT_SURFACE + water_pressure(depth, meters_per_bar);
    let on_air = FLAT_SURFACE + water_pressure(narcotic_depth, meters_per_bar);
    let o2 = share_within(max_ppo2, ambient);
    // Everything but the helium.
    let rest = match narcotic {
        Narcotic::Nitrogen => {
            let n2 = share_within(Bar(portion(on_air.0, Gas::AIR.n2())), ambient);
            Fraction::from_bits(o2.to_bits().saturating_add(n2.to_bits()))
        }
        Narcotic::NitrogenAndOxygen => share_within(on_air, ambient),
    };
    debug_assert!(rest <= Fraction::ONE, "a share is at most the whole");
    Some(Gas::new_unchecked(o2.min(rest), rest.complement()))
}
```

### `WithinBoth`, `NoneBetter`

**Outcome.** What the documentation promises. `p` is the pressure at depth, and `air` the one where air is as narcotic as allowed.

Lean, in [`Mixes.lean`](DecoModel/Verification/Mixes.lean):

```lean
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
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn best_mix(
    depth: Meters,
    max_ppo2: Bar,
    narcotic_depth: Meters,
    narcotic: Narcotic,
    meters_per_bar: Meters,
) -> Option<Self> {
    if depth.min(narcotic_depth) < Meters::ZERO
        || max_ppo2 <= Bar::ZERO
        || meters_per_bar <= Meters::ZERO
    {
        return None;
    }
    let ambient = FLAT_SURFACE + water_pressure(depth, meters_per_bar);
    let on_air = FLAT_SURFACE + water_pressure(narcotic_depth, meters_per_bar);
    let o2 = share_within(max_ppo2, ambient);
    // Everything but the helium.
    let rest = match narcotic {
        Narcotic::Nitrogen => {
            let n2 = share_within(Bar(portion(on_air.0, Gas::AIR.n2())), ambient);
            Fraction::from_bits(o2.to_bits().saturating_add(n2.to_bits()))
        }
        Narcotic::NitrogenAndOxygen => share_within(on_air, ambient),
    };
    debug_assert!(rest <= Fraction::ONE, "a share is at most the whole");
    Some(Gas::new_unchecked(o2.min(rest), rest.complement()))
}
```

### `perMinuteFx`, `gasUsedFx`

**Calculation.** Rounded once for a minute and once for the whole time.

Lean, in [`Mixes.lean`](DecoModel/Verification/Mixes.lean):

```lean
/-- What a diver at the pressure `p` breathes in a minute, for `rate` at 1 bar. -/
def perMinuteFx (rate p : ℤ) : ℕ := (rate.toNat * p.toNat + 2 ^ 39) / 2 ^ 40

/-- `gas_used`, in microlitres: `rate` microlitres a minute for `t` milliseconds. -/
def gasUsedFx (rate p : ℤ) (t : ℕ) : ℕ := (perMinuteFx rate p * t + 30000) / 60000
```

Rust, in [`gas.rs`](../../src/gas.rs):

```rust
pub fn gas_used(surface_rate: Liters, ambient: Bar, duration: Minutes) -> Liters {
    let size = |value: i64| value.max(0).unsigned_abs();
    let per_minute = mul_shift(size(surface_rate.0), size(ambient.0), BITS);
    let used = per_minute
        .checked_mul(duration.elapsed())
        .map_or(u64::MAX, |total| total.saturating_add(30_000) / 60_000);
    Liters(i64::try_from(used).unwrap_or(i64::MAX))
}
```

## Planning a whole dive

### `limitsOf`, `DiveAccepted`

**Condition.** The ascent's settings have to be good for the ascent and, with the other oxygen limit, for the levels.

Lean, in [`Dives.lean`](DecoModel/Verification/Dives.lean):

```lean
/-- `AscentConfig::at_levels`: the limits before the ascent. The oxygen limit is the one
for the levels, a depth is met exactly, and no setpoint changes. -/
def limitsOf (c : deco_core.dive.DiveConfig) : deco_core.plan.AscentConfig :=
  { c.ascent with
    max_ppo2 := c.max_ppo2
    gas_switch_tolerance := deco_core.units.Meters.ZERO
    setpoint_change_count := 0#u8 }

/-- What `DiveConfig::validate` accepts. -/
def DiveAccepted (c : deco_core.dive.DiveConfig) : Prop :=
  ConfigAccepted c.ascent ∧ 0 < c.descent_rate.val ∧ ConfigAccepted (limitsOf c)
```

Rust, in [`plan.rs`](../../src/plan.rs), [`dive.rs`](../../src/dive.rs):

```rust
pub(crate) const fn at_levels(&self, max_ppo2: Bar) -> AscentConfig {
    let mut limits = *self;
    limits.max_ppo2 = max_ppo2;
    limits.gas_switch_tolerance = Meters::ZERO;
    limits.setpoint_change_count = 0;
    limits
}

pub fn validate(&self) -> Result<(), Error> {
    AscentConfig::validate(&self.ascent)?;
    crate::error::positive(self.descent_rate.0, Field::DescentRate)?;
    AscentConfig::validate(&self.ascent.at_levels(self.max_ppo2))
}
```

### `SupplyAllowed`

**Condition.** 

Lean, in [`Dives.lean`](DecoModel/Verification/Dives.lean):

```lean
/-- A supply that may be breathed from `deep` up to `shallow`. A loop is judged at the deep
end, where it holds the most oxygen. -/
def SupplyAllowed (c : deco_core.plan.AscentConfig) (e : deco_core.environment.Environment)
    (deep shallow : ℤ) : deco_core.model.Supply → Prop
  | .Open g => Usable c e deep shallow g
  | .Loop l => LoopBreathable c e l deep
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn check_supply(
    supply: Supply,
    deep: Meters,
    shallow: Meters,
    limits: &AscentConfig,
    env: &Environment,
) -> Result<(), PlanError> {
    match supply {
        Supply::Open(gas) => usable_gas(&[gas], deep, shallow, limits, env).map(|_| ()),
        Supply::Loop(ccr) => check_loop_oxygen(&ccr, deep, limits, env),
    }
}
```

### `onTheWay`, `travelTime`

**Calculation.** What is breathed between two levels, and how long that takes.

Lean, in [`Dives.lean`](DecoModel/Verification/Dives.lean):

```lean
/-- What is breathed from one level to the next: the switch is made at the shallower end. -/
def onTheWay (a b : deco_core.dive.Stay) : deco_core.model.Supply :=
  if a.depth.val < b.depth.val then b.supply else a.supply

/-- How long it takes from one level to the next, in milliseconds. -/
def travelTime (c : deco_core.dive.DiveConfig) (a b : deco_core.dive.Stay) : ℤ :=
  if a.depth.val < b.depth.val then timeForFx (b.depth.val - a.depth.val) c.descent_rate.val
  else timeForFx (a.depth.val - b.depth.val) c.ascent.ascent_rate.val
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn go_to(&mut self, from: &Stay, to: Stay, config: &DiveConfig) -> Result<Stay, PlanError> {
    crate::error::nonnegative(to.depth.0, Field::Depth)?;
    crate::error::positive(to.duration.0, Field::Duration)?;
    let env = *self.environment();
    crate::error::pressure(env.ambient_at(to.depth), Field::Depth)?;
    let on_the_way = from.supply_towards(&to);
    let travel = from.time_to(&to, config);
    let limits = config.ascent.at_levels(config.max_ppo2);
    let (deep, shallow) = (from.depth.max(to.depth), from.depth.min(to.depth));
    check_supply(on_the_way, deep, shallow, &limits, &env)?;
    check_supply(to.supply, to.depth, to.depth, &limits, &env)?;
    if travel > to.duration {
        return Err(Error::InvalidInput(Field::Duration).into());
    }
    self.record_travel(from.depth, to.depth, travel, on_the_way)?;
    if self.ceiling() > to.depth {
        return Err(PlanError::AboveCeiling);
    }
    debug_assert!(travel <= to.duration, "the travel fits in the level");
    self.record_stay(to.depth, to.duration - travel, to.supply)?;
    Ok(to)
}
```

### `travelSegment`, `staySegment`

**Calculation.** `move` and `stay` are open circuit, and the other two are the loop.

Lean, in [`Dives.lean`](DecoModel/Verification/Dives.lean):

```lean
/-- The change of depth `DecoSpec` works out for a supply. -/
def travelSegment (a b : ℤ) (t : ℕ) : deco_core.model.Supply → DecoSpec.Segment
  | .Open g => .move a b g.o2.val g.he.val t
  | .Loop l => .loopMove a b l.setpoint.val l.diluent.o2.val l.diluent.he.val t

/-- The stay `DecoSpec` works out for a supply. -/
def staySegment (d : ℤ) (t : ℕ) : deco_core.model.Supply → DecoSpec.Segment
  | .Open g => .stay d g.o2.val g.he.val t
  | .Loop l => .loopStay d l.setpoint.val l.diluent.o2.val l.diluent.he.val t
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn record_travel(
    &mut self,
    from: Meters,
    to: Meters,
    duration: Minutes,
    supply: Supply,
) -> Result<(), Error> {
    match supply {
        Supply::Open(gas) => self.record_transit(from, to, duration, gas),
        Supply::Loop(ccr) => self.record_loop_transit(from, to, duration, &ccr),
    }
}

fn record_stay(
    &mut self,
    depth: Meters,
    duration: Minutes,
    supply: Supply,
) -> Result<(), Error> {
    match supply {
        Supply::Open(gas) => self.record(depth, duration, gas),
        Supply::Loop(ccr) => self.record_loop(depth, duration, &ccr),
    }
}
```

### `Took`, `Moved`

**Outcome.** **The heart of it:** the checks, the travel, the ceiling on arrival and the stay, in that order.

Lean, in [`Dives.lean`](DecoModel/Verification/Dives.lean):

```lean
/-- `r` is `m` after a segment, which may take no time. -/
def Took (m : deco_core.model.DecoModel) (s : DecoSpec.Segment)
    (r : deco_core.model.DecoModel) : Prop :=
  (s.duration = 0 ∧ r = m) ∨ (0 < s.duration ∧ AfterSegment m r s)

/-- The diver `m` at the level `a` goes to the level `b` and stays there, which leaves `r`.
Everything breathed is within the limits, there is time to get there, and the ceiling is no
deeper than the level on arrival. -/
def Moved (c : deco_core.dive.DiveConfig) (m : deco_core.model.DecoModel)
    (a b : deco_core.dive.Stay) (r : deco_core.model.DecoModel) : Prop :=
  0 ≤ b.depth.val ∧ 0 < b.duration.val ∧ Accepted m b.depth ∧
    SupplyAllowed (limitsOf c) m.environment (max a.depth.val b.depth.val)
      (min a.depth.val b.depth.val) (onTheWay a b) ∧
    SupplyAllowed (limitsOf c) m.environment b.depth.val b.depth.val b.supply ∧
    travelTime c a b ≤ b.duration.val ∧
    ∃ arrived,
      Took m (travelSegment a.depth.val b.depth.val (travelTime c a b).toNat (onTheWay a b))
        arrived ∧
      ceilingOf arrived ≤ b.depth.val ∧
      Took arrived (staySegment b.depth.val (b.duration.val - travelTime c a b).toNat b.supply) r
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn go_to(&mut self, from: &Stay, to: Stay, config: &DiveConfig) -> Result<Stay, PlanError> {
    crate::error::nonnegative(to.depth.0, Field::Depth)?;
    crate::error::positive(to.duration.0, Field::Duration)?;
    let env = *self.environment();
    crate::error::pressure(env.ambient_at(to.depth), Field::Depth)?;
    let on_the_way = from.supply_towards(&to);
    let travel = from.time_to(&to, config);
    let limits = config.ascent.at_levels(config.max_ppo2);
    let (deep, shallow) = (from.depth.max(to.depth), from.depth.min(to.depth));
    check_supply(on_the_way, deep, shallow, &limits, &env)?;
    check_supply(to.supply, to.depth, to.depth, &limits, &env)?;
    if travel > to.duration {
        return Err(Error::InvalidInput(Field::Duration).into());
    }
    self.record_travel(from.depth, to.depth, travel, on_the_way)?;
    if self.ceiling() > to.depth {
        return Err(PlanError::AboveCeiling);
    }
    debug_assert!(travel <= to.duration, "the travel fits in the level");
    self.record_stay(to.depth, to.duration - travel, to.supply)?;
    Ok(to)
}
```

### `openStay`, `loopStay`, `surfaceBefore`

**Condition.** 

Lean, in [`Dives.lean`](DecoModel/Verification/Dives.lean):

```lean
/-- `Stay::open` and `Stay::on_loop`. -/
def openStay (l : deco_core.dive.Level) : deco_core.dive.Stay :=
  { depth := l.depth, duration := l.duration, supply := .Open l.gas }

def loopStay (l : deco_core.dive.LoopLevel) : deco_core.dive.Stay :=
  { depth := l.depth, duration := l.duration, supply := .Loop l.ccr }

/-- `Stay::before`: the diver at the surface, about to go down to the first level. -/
def surfaceBefore (first : deco_core.dive.Stay) : deco_core.dive.Stay :=
  { first with depth := deco_core.units.Meters.ZERO, duration := deco_core.units.Minutes.ZERO }
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn open(level: &Level) -> Stay {
    Stay {
        depth: level.depth,
        duration: level.duration,
        supply: Supply::Open(level.gas),
    }
}

fn on_loop(level: &LoopLevel) -> Stay {
    Stay {
        depth: level.depth,
        duration: level.duration,
        supply: Supply::Loop(level.ccr),
    }
}

fn before(first: &Stay) -> Stay {
    Stay {
        depth: Meters::ZERO,
        duration: Minutes::ZERO,
        supply: first.supply,
    }
}
```

### `Dived`, `bottomTime`

**Outcome.** Each level starts from the one before it. The times add up to the bottom time.

Lean, in [`Dives.lean`](DecoModel/Verification/Dives.lean):

```lean
/-- The diver goes from one level to the next, to the end of the list. -/
inductive Dived (c : deco_core.dive.DiveConfig) :
    deco_core.model.DecoModel → deco_core.dive.Stay → List deco_core.dive.Stay →
      deco_core.model.DecoModel → deco_core.dive.Stay → Prop
  | arrived (m a) : Dived c m a [] m a
  | level {m m' r a b last rest} : deco_core.dive.DecoModel.go_to m a b c = ok (.Ok b, m') →
      Moved c m a b m' → Dived c m' b rest r last → Dived c m a (b :: rest) r last

/-- The levels' times together. -/
def bottomTime (levels : List deco_core.dive.Stay) : ℤ :=
  (levels.map fun s => s.duration.val).sum
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
pub fn plan_dive<'o>(
    &self,
    levels: &[Level],
    gases: &[Gas],
    config: &DiveConfig,
    out: &'o mut [Stop],
) -> Result<DiveSummary<'o>, PlanError> {
    config.validate()?;
    self.validate()?;
    let Some(first) = levels.first() else {
        return Err(PlanError::NoLevels);
    };
    let mut diver = *self;
    let mut at = Stay::before(&Stay::open(first));
    let mut bottom_time = Minutes::ZERO;
    for level in levels {
        at = diver.go_to(&at, Stay::open(level), config)?;
        bottom_time += at.duration;
    }
    debug_assert!(bottom_time > Minutes::ZERO, "every level takes time");
    let mut planner = diver.ascent_planner(at.depth, gases, &config.ascent)?;
    let ascent = planner.run(gases, out)?;
    Ok(DiveSummary::of(bottom_time, ascent, *planner.model()))
}
```

### `Leads`, `Surfaces`

**Outcome.** `run` leaves the planner that has just surfaced, and `after` is its model.

Lean, in [`Plan.lean`](DecoModel/Verification/Plan.lean):

```lean
/-- Calling `step` leads from the first planner to the second, and it has not surfaced or
failed on the way. -/
inductive Leads (step : deco_core.plan.AscentPlanner →
    RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
      deco_core.plan.AscentPlanner)) :
    deco_core.plan.AscentPlanner → deco_core.plan.AscentPlanner → Prop
  | here (p) : Leads step p p
  | step {p p' q o} : step p = ok (o, p') → GoesOn o → Leads step p' q → Leads step p q

/-- Calling `step` on `p` again and again surfaces in the end, with the totals `t`, and
leaves the planner `p'`. -/
def Surfaces (step : deco_core.plan.AscentPlanner →
    RustM (core.result.Result deco_core.plan.AscentStep deco_core.error.PlanError ×
      deco_core.plan.AscentPlanner)) (p : deco_core.plan.AscentPlanner)
    (t : deco_core.plan.AscentTotals) (p' : deco_core.plan.AscentPlanner) : Prop :=
  ∃ q, Leads step p q ∧ step q = ok (.Ok (.Surfaced t), p')
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) fn run<'o>(
    &mut self,
    gases: &[Gas],
    out: &'o mut [Stop],
) -> Result<AscentSummary<'o>, PlanError> {
    let mut budget = self.config.max_iterations;
    let mut written = 0usize;
    // bound: every pass spends budget, capped at `MAX_PLAN_ITERATIONS`.
    loop {
        spend_iteration(&mut budget)?;
        match self.step(gases)? {
            AscentStep::Working => {}
            AscentStep::Stop(stop) => written = write_stop(out, written, stop)?,
            AscentStep::Surfaced(totals) => {
                debug_assert!(written <= out.len(), "never write past the buffer");
                return Ok(AscentSummary::of(written_prefix(out, written), totals));
            }
        }
    }
}
```

### `DivePlanned`

**Outcome.** `ascend` is the answer of `plan_ascent` or `plan_loop_ascent`, and `surfaced` ties `after` to the same planner.

Lean, in [`Dives.lean`](DecoModel/Verification/Dives.lean):

```lean
/-- A planned dive: the levels in order, and then the ascent `ascend` gives from the last,
with `surfaced` saying what it leaves. -/
def DivePlanned (c : deco_core.dive.DiveConfig) (m : deco_core.model.DecoModel)
    (levels : List deco_core.dive.Stay)
    (ascend : deco_core.model.DecoModel → deco_core.dive.Stay →
      deco_core.plan.AscentSummary → Prop)
    (surfaced : deco_core.model.DecoModel → deco_core.dive.Stay →
      deco_core.model.DecoModel → Prop)
    (s : deco_core.dive.DiveSummary) : Prop :=
  ∃ first diver last, levels.head? = some first ∧
    Dived c m (surfaceBefore first) levels diver last ∧ ascend diver last s.ascent ∧
    surfaced diver last s.after ∧
    s.bottom_time.val = min (bottomTime levels) (2 ^ 63 - 1) ∧
    s.run_time.val = min (s.bottom_time.val + s.ascent.time_to_surface.val) (2 ^ 63 - 1)
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
pub fn plan_dive<'o>(
    &self,
    levels: &[Level],
    gases: &[Gas],
    config: &DiveConfig,
    out: &'o mut [Stop],
) -> Result<DiveSummary<'o>, PlanError> {
    config.validate()?;
    self.validate()?;
    let Some(first) = levels.first() else {
        return Err(PlanError::NoLevels);
    };
    let mut diver = *self;
    let mut at = Stay::before(&Stay::open(first));
    let mut bottom_time = Minutes::ZERO;
    for level in levels {
        at = diver.go_to(&at, Stay::open(level), config)?;
        bottom_time += at.duration;
    }
    debug_assert!(bottom_time > Minutes::ZERO, "every level takes time");
    let mut planner = diver.ascent_planner(at.depth, gases, &config.ascent)?;
    let ascent = planner.run(gases, out)?;
    Ok(DiveSummary::of(bottom_time, ascent, *planner.model()))
}

pub fn plan_loop_dive<'o>(
    &self,
    levels: &[LoopLevel],
    config: &DiveConfig,
    out: &'o mut [Stop],
) -> Result<DiveSummary<'o>, PlanError> {
    config.validate()?;
    self.validate()?;
    let Some(first) = levels.first() else {
        return Err(PlanError::NoLevels);
    };
    let mut diver = *self;
    let mut at = Stay::before(&Stay::on_loop(first));
    let mut ccr = first.ccr;
    let mut bottom_time = Minutes::ZERO;
    for level in levels {
        at = diver.go_to(&at, Stay::on_loop(level), config)?;
        ccr = level.ccr;
        bottom_time += at.duration;
    }
    debug_assert!(bottom_time > Minutes::ZERO, "every level takes time");
    let mut planner = diver.loop_ascent_planner(at.depth, &ccr, &config.ascent)?;
    let ascent = planner.0.run(&[], out)?;
    Ok(DiveSummary::of(bottom_time, ascent, *planner.model()))
}
```

## The gas for a whole dive

### `Costs`

**Outcome.** `gas_used` at the pressure halfway along the stretch.

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- The volume is what `gas_used` gives for the time of the stretch, at the pressure
halfway. -/
def Costs (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (x : Cost) : Prop :=
  ∃ p : deco_core.units.Bar,
    p.val = min (DecoSpec.ambientFx e.surface_pressure.val e.meters_per_bar.val.toNat
      ((min (x.1.from.val + x.1.to.val) (2 ^ 63 - 1)) / 2)) (2 ^ 63 - 1) ∧
    deco_core.gas.gas_used rate p x.1.duration = ok x.2
```

Rust, in [`dive.rs`](../../src/dive.rs), [`gas.rs`](../../src/gas.rs):

```rust
fn charge(
    &self,
    gases: &[Gas],
    rate: Liters,
    env: &Environment,
    used: &mut [Liters],
) -> Result<(), PlanError> {
    let halfway = Meters((self.from + self.to).0 / 2);
    let amount = gas_used(rate, env.ambient_at(halfway), self.duration);
    let index = listed_at(gases, self.gas)?;
    let Some(entry) = used.get_mut(index) else {
        return Err(PlanError::BufferTooSmall);
    };
    let before = *entry;
    *entry = before + amount;
    debug_assert!(*entry >= before, "gas is only ever used");
    Ok(())
}

pub fn gas_used(surface_rate: Liters, ambient: Bar, duration: Minutes) -> Liters {
    let size = |value: i64| value.max(0).unsigned_abs();
    let per_minute = mul_shift(size(surface_rate.0), size(ambient.0), BITS);
    let used = per_minute
        .checked_mul(duration.elapsed())
        .map_or(u64::MAX, |total| total.saturating_add(30_000) / 60_000);
    Liters(i64::try_from(used).unwrap_or(i64::MAX))
}
```

### `usedOf`, `Charged`

**Outcome.** `idxOf` is where a gas first comes in the list.

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- What the stretches on the `i`th gas take. A gas counts where it comes first in the
list. -/
def usedOf (gases : List deco_core.gas.Gas) (i : ℕ) : List Cost → ℤ
  | [] => 0
  | x :: rest => (if gases.idxOf x.1.gas = i then x.2.val else 0) + usedOf gases i rest

/-- `used'` is `used` with the stretches added, held at `i64::MAX`. -/
structure Charged (gases : List deco_core.gas.Gas) (used used' : Slice deco_core.units.Liters)
    (costs : List Cost) : Prop where
  length : used'.val.length = used.val.length
  listed : ∀ x ∈ costs, x.1.gas ∈ gases ∧ 0 ≤ x.2.val
  sums : ∀ i u, used.val[i]? = some u → ∃ u', used'.val[i]? = some u' ∧
    u'.val = min (u.val + usedOf gases i costs) (2 ^ 63 - 1)
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn charge(
    &self,
    gases: &[Gas],
    rate: Liters,
    env: &Environment,
    used: &mut [Liters],
) -> Result<(), PlanError> {
    let halfway = Meters((self.from + self.to).0 / 2);
    let amount = gas_used(rate, env.ambient_at(halfway), self.duration);
    let index = listed_at(gases, self.gas)?;
    let Some(entry) = used.get_mut(index) else {
        return Err(PlanError::BufferTooSmall);
    };
    let before = *entry;
    *entry = before + amount;
    debug_assert!(*entry >= before, "gas is only ever used");
    Ok(())
}

fn listed_at(gases: &[Gas], gas: Gas) -> Result<usize, PlanError> {
    let mut index = 0usize;
    for listed in gases {
        if *listed == gas {
            return Ok(index);
        }
        index = index.saturating_add(1);
    }
    Err(PlanError::GasNotListed)
}
```

### `LevelCost`

**Calculation.** 

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- What going from the level `a` to the level `b` and staying there takes. The time at the
level includes the travel, and the switch is made at the shallower end. -/
def LevelCost (c : deco_core.dive.DiveConfig) (e : deco_core.environment.Environment)
    (rate : deco_core.units.Liters) (a b : deco_core.dive.Level) (costs : List Cost) : Prop :=
  ∃ way stay : Cost, costs = [way, stay] ∧ Costs e rate way ∧ Costs e rate stay ∧
    way.1.gas = (if a.depth.val < b.depth.val then b.gas else a.gas) ∧
    way.1.from = a.depth ∧ way.1.to = b.depth ∧
    way.1.duration.val = travelTime c (openStay a) (openStay b) ∧
    stay.1.gas = b.gas ∧ stay.1.from = b.depth ∧ stay.1.to = b.depth ∧
    stay.1.duration.val = b.duration.val - travelTime c (openStay a) (openStay b)
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn charge_level(
    &mut self,
    from: &Level,
    to: &Level,
    gases: &[Gas],
    config: &DiveConfig,
    rate: Liters,
    used: &mut [Liters],
) -> Result<(), PlanError> {
    let (start, next) = (Stay::open(from), Stay::open(to));
    let env = *self.environment();
    // This checks the level, so the time to it comes after.
    let _ = self.go_to(&start, next, config)?;
    let travel = start.time_to(&next, config);
    // As `Stay::supply_towards`.
    let gas = if to.depth > from.depth {
        to.gas
    } else {
        from.gas
    };
    debug_assert!(travel <= to.duration, "the travel fits in the level");
    let way = Stretch::new(gas, from.depth, to.depth, travel);
    way.charge(gases, rate, &env, used)?;
    let stay = Stretch::new(to.gas, to.depth, to.depth, to.duration - travel);
    stay.charge(gases, rate, &env, used)
}
```

### `LevelCosts`

**Outcome.** 

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- What the levels take, one after the other. -/
inductive LevelCosts (c : deco_core.dive.DiveConfig) (e : deco_core.environment.Environment)
    (rate : deco_core.units.Liters) :
    deco_core.dive.Level → List deco_core.dive.Level → List Cost → Prop
  | none (a) : LevelCosts c e rate a [] []
  | level {a b rest x y} : LevelCost c e rate a b x → LevelCosts c e rate b rest y →
      LevelCosts c e rate a (b :: rest) (x ++ y)
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn charge_levels(
    &mut self,
    first: Gas,
    levels: &[Level],
    gases: &[Gas],
    config: &DiveConfig,
    rate: Liters,
    used: &mut [Liters],
) -> Result<Meters, PlanError> {
    let mut at = Level::new(Meters::ZERO, Minutes::ZERO, first);
    for level in levels {
        self.charge_level(&at, level, gases, config, rate, used)?;
        at = *level;
    }
    debug_assert!(at.depth >= Meters::ZERO, "every level was checked");
    Ok(at.depth)
}
```

### `WayBackCost`

**Calculation.** Only for a diver whose ceiling is below the last level.

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- What the way back down takes, for a diver at `start` whose ceiling is deeper. `p` is the
planner that starts there, so its depth is the first stop. -/
def WayBackCost (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (gases : List deco_core.gas.Gas) (start : deco_core.units.Meters)
    (p : deco_core.plan.AscentPlanner) (costs : List Cost) : Prop :=
  (p.depth.val ≤ start.val ∧ costs = []) ∨
    (start.val < p.depth.val ∧ ∃ (g : deco_core.gas.Gas) (x : Cost), costs = [x] ∧
      Costs e rate x ∧ bestGas p.config p.probe.environment gases p.depth.val start.val = some g ∧
      x.1 = { gas := g, «from» := start, «to» := p.depth, duration := p.travel_time })
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) fn way_back(&self, from: Meters, gases: &[Gas]) -> Result<Option<Leg>, PlanError> {
    if self.depth <= from {
        return Ok(None);
    }
    let env = self.probe.environment();
    let gas = usable_gas(gases, self.depth, from, &self.config, env)?;
    Ok(Some(Leg {
        gas,
        to: self.depth,
        duration: self.travel_time,
    }))
}
```

### `LegCost`

**Outcome.** **The heart of it:** the leg that is counted is the leg `step` takes.

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- What the leg of one step takes, from the planner `p` to the planner `q`. Only travel
has a leg. It is the leg that the step takes: it ends where the step leaves the diver, and
its time is what the step adds. -/
def LegCost (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (gases : List deco_core.gas.Gas) (p q : deco_core.plan.AscentPlanner)
    (costs : List Cost) : Prop :=
  match p.phase with
  | .Travel => ∃ (leg : deco_core.plan.Leg) (x : Cost), costs = [x] ∧ Costs e rate x ∧
      x.1 = { gas := leg.gas, «from» := p.depth, «to» := leg.to, duration := leg.duration } ∧
      LegPlanned p gases leg ∧ q.depth = leg.to ∧
      q.travel_time.val = min (p.travel_time.val + leg.duration.val) (2 ^ 63 - 1)
  | _ => costs = []
```

Rust, in [`plan.rs`](../../src/plan.rs):

```rust
pub(crate) fn next_leg(&self, gases: &[Gas]) -> Result<Option<Leg>, PlanError> {
    match self.phase {
        Phase::Travel => {
            let env = self.probe.environment();
            let leg = plan_leg(&self.probe, gases, self.depth, &self.config, env)?;
            Ok(Some(leg))
        }
        Phase::Hold { .. } | Phase::Surfaced(_) => Ok(None),
    }
}
```

### `StopCost`

**Calculation.** 

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- What a stop takes: the stop gas, and the break gas for the breaks. -/
def StopCost (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (stop : deco_core.plan.Stop) (costs : List Cost) : Prop :=
  ∃ x : Cost, Costs e rate x ∧ x.1.gas = stop.gas ∧ x.1.from = stop.depth ∧
    x.1.to = stop.depth ∧ x.1.duration.val = stop.duration.val - stop.break_minutes.val ∧
    match stop.break_gas with
    | none => costs = [x]
    | some g => ∃ y : Cost, Costs e rate y ∧ costs = [x, y] ∧
        y.1 = { gas := g, «from» := stop.depth, «to» := stop.depth,
                duration := stop.break_minutes }
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn charge_stop(
    stop: &Stop,
    gases: &[Gas],
    rate: Liters,
    env: &Environment,
    used: &mut [Liters],
) -> Result<(), PlanError> {
    let on_gas = stop.duration - stop.break_minutes;
    Stretch::new(stop.gas, stop.depth, stop.depth, on_gas).charge(gases, rate, env, used)?;
    match stop.break_gas {
        Some(gas) => Stretch::new(gas, stop.depth, stop.depth, stop.break_minutes)
            .charge(gases, rate, env, used),
        None => Ok(()),
    }
}
```

### `AscentCosts`

**Outcome.** 

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- What the ascent takes, calling `step` until it surfaces. -/
inductive AscentCosts (e : deco_core.environment.Environment) (rate : deco_core.units.Liters)
    (gases : Slice deco_core.gas.Gas) : deco_core.plan.AscentPlanner → List Cost → Prop
  | surfaced {p q t x} : deco_core.plan.AscentPlanner.step p gases = ok (.Ok (.Surfaced t), q) →
      LegCost e rate gases.val p q x → AscentCosts e rate gases p x
  | working {p q x rest} : deco_core.plan.AscentPlanner.step p gases = ok (.Ok .Working, q) →
      LegCost e rate gases.val p q x → AscentCosts e rate gases q rest →
      AscentCosts e rate gases p (x ++ rest)
  | stop {p q s x y rest} : deco_core.plan.AscentPlanner.step p gases = ok (.Ok (.Stop s), q) →
      LegCost e rate gases.val p q x → StopCost e rate s y → AscentCosts e rate gases q rest →
      AscentCosts e rate gases p (x ++ (y ++ rest))
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
fn charge_ascent(
    mut planner: AscentPlanner,
    gases: &[Gas],
    rate: Liters,
    used: &mut [Liters],
) -> Result<(), PlanError> {
    let env = *planner.model().environment();
    let mut budget = planner.budget();
    // bound: every pass spends budget, capped at `MAX_PLAN_ITERATIONS`.
    loop {
        spend_iteration(&mut budget)?;
        let from = planner.depth();
        let leg = planner.next_leg(gases)?;
        let step = planner.step(gases)?;
        if let Some(leg) = leg {
            debug_assert!(leg.to <= from, "legs only go up");
            Stretch::of_leg(from, &leg).charge(gases, rate, &env, used)?;
        }
        match step {
            AscentStep::Working => {}
            AscentStep::Stop(stop) => charge_stop(&stop, gases, rate, &env, used)?,
            AscentStep::Surfaced(_) => return Ok(()),
        }
    }
}
```

### `GasCounted`

**Outcome.** The bottom rate counts for the levels, and the ascent rate for everything after them.

Lean, in [`DiveGas.lean`](DecoModel/Verification/DiveGas.lean):

```lean
/-- `used'` holds the gas for the dive that ends at the last level as `diver`, with the
planner `p` for the ascent: the sum over the levels, the way back down if there is one, and
the ascent, for each gas in the list. The rest of `used` is as it was. -/
def GasCounted (c : deco_core.dive.DiveConfig) (m : deco_core.model.DecoModel)
    (first : deco_core.dive.Level) (levels : List deco_core.dive.Level)
    (gases : Slice deco_core.gas.Gas) (rates : deco_core.dive.BreathingRates)
    (start : deco_core.units.Meters) (p : deco_core.plan.AscentPlanner)
    (used used' : Slice deco_core.units.Liters) : Prop :=
  ∃ bottom back up,
    LevelCosts c m.environment rates.bottom
      ⟨deco_core.units.Meters.ZERO, deco_core.units.Minutes.ZERO, first.gas⟩ levels bottom ∧
    WayBackCost m.environment rates.ascent gases.val start p back ∧
    AscentCosts m.environment rates.ascent gases p up ∧
    gases.val.length ≤ used.val.length ∧ used'.val.length = used.val.length ∧
    (∀ i < gases.val.length, ∃ u, used'.val[i]? = some u ∧
      u.val = min (usedOf gases.val i (bottom ++ (back ++ up))) (2 ^ 63 - 1)) ∧
    ∀ i, gases.val.length ≤ i → used'.val[i]? = used.val[i]?
```

Rust, in [`dive.rs`](../../src/dive.rs):

```rust
pub fn dive_gas(
    &self,
    levels: &[Level],
    gases: &[Gas],
    config: &DiveConfig,
    rates: &BreathingRates,
    used: &mut [Liters],
) -> Result<(), PlanError> {
    config.validate()?;
    self.validate()?;
    let Some(first) = levels.first() else {
        return Err(PlanError::NoLevels);
    };
    clear(used, gases.len())?;
    let mut diver = *self;
    let at = diver.charge_levels(first.gas, levels, gases, config, rates.bottom, used)?;
    let planner = diver.ascent_planner(at, gases, &config.ascent)?;
    debug_assert!(used.len() >= gases.len(), "every gas has an entry");
    if let Some(leg) = planner.way_back(at, gases)? {
        Stretch::of_leg(at, &leg).charge(gases, rates.ascent, self.environment(), used)?;
    }
    charge_ascent(planner, gases, rates.ascent, used)
}
```

## Left out

These definitions only carry a proof from one step to the next. The theorems about the
public calls do not rest on what they say.

| Definition | What it is |
| --- | --- |
| `ahead` | A slice iterator, as a list |
| `Bounded` | Tensions up to 128 bar |
| `Cleared` | The ceiling lets the diver go to the next stop up |
| `Compartment` | A row of the translated tables that matches the figures |
| `Cost` | A stretch with its volume |
| `entryValues` | A table entry as numbers |
| `GivesPpo2` | A closure that computes an oxygen pressure |
| `HalfTimeValid` | A `HalfTime` that `from_millis` made |
| `inspiredMax` | A bound on inspired pressure |
| `LineFor` | A `FactorLine` built from given settings |
| `Loaded` | `Stepped` before the reference is refreshed |
| `maxBelow` | A maximum, as a loop builds it up |
| `Moderate` | A pressure up to `2^20` bar either side of zero |
| `Narrowing` | A search as the planner starts and steps it |
| `nodeValues` | A table entry as numbers |
| `Paced` | What a planner keeps for `planRank` to go down |
| `pending` | An array iterator, as a list |
| `planRank` | The calls left in all |
| `remaining` | A reversed iterator, as a list |
| `RunTo` | The state inside the loop over a leg's cuts |
| `SameCut` | A cut held at `i64::MAX` |
| `StepKept` | What a step leaves alone |
| `trialsLeft` | The most trials a search has left |
| `Underway` | The state inside the loop over a dive's levels |
| `Within` | A bound on tensions |
| `workHere` | The calls left at one depth |

The error bounds in [`../lean`](../lean) have definitions of their own, about real numbers.
[FIXED.md](../lean/FIXED.md) introduces them.
