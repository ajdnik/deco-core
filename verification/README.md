# Formal verification

For a one-page summary of what Kani and the Lean specification guarantee, what
those guarantees rest on, and what is open, see [OVERVIEW.md](OVERVIEW.md).
This page covers the Kani proofs in detail.

## Run the implementation proofs

Install Rust through rustup, then:

```sh
cargo install --locked kani-verifier --version 0.66.0
cargo kani setup
python3 -m unittest discover -s verification -p 'test_*.py'
python3 verification/run_kani.py
```

The `Formal verification` workflow runs the same pinned verifier and audit gate
on pull requests and pushes to `main`. CBMC is single-threaded and Kani's
`--jobs` only supports terse output, which lacks the per-check records the gate
audits, so CI splits the inventory across four runners instead:
`run_kani.py --shard I/N` proves and audits one slice, balanced by each harness's
recorded `ci_seconds`. The `kani` job then runs `run_kani.py --merge DIR`, which
fails unless every shard passed against the current source digest and the
shards jointly cover the inventory exactly once. Refresh `ci_seconds` when a
harness's cost changes noticeably; it affects only balance, not soundness.
Each harness is allowed 15 minutes (`HARNESS_TIMEOUT` in `run_kani.py`), three
times the slowest one on a CI runner; keep that margin at two or more. The runner requires all harnesses in
[inventory.json](inventory.json), all emitted covers to be satisfied, each
harness's minimum cover count, successful safety checks, and a complete successful
summary. Missing or unfamiliar output fails the gate. The one deterministic
initial-snapshot harness has an explicit no-cover exemption. Individual
unreachable safety checks are retained in the report rather than silently
discarded; this is not a claim that every program branch is covered.

`target/verification/kani.log` and `audit.json` (per shard in CI:
`kani-shard-I-of-N.log`, `audit-shard-I-of-N.json`) retain full output and checked
per-harness evidence, including a source/policy digest. CI uploads these artifacts
even after failure. The inventory also documents domains, stubs, excluded
experiments and remaining obligations; those scope descriptions still require
review when implementation or harness assumptions change.

For diagnostic replay only, `python3 verification/run_kani.py --check-log PATH`
audits a regular-format log and labels the report as imported evidence, without
claiming it belongs to the current source revision.

Repository administrators can require its `kani` check in branch
protection. Normal builds contain no Kani code or dependency. `Cargo.toml`
registers `cfg(kani)` with the `unexpected_cfgs` lint's check-cfg list.

## Proof inventory

All 80 default harnesses passed locally with Kani 0.66.0 / CBMC 6.8.0
on Apple Silicon, including 205 satisfied reachability covers. The audited
inventory includes gradient-factor, coefficient-blending, and CNS-table contracts,
and the `math::lerp` function contract (`-Z function-contracts`) reused by the
composed GF and blend harnesses.
The workflow checks Linux on hosted runners, and the repository ruleset
requires all four `kani` shards to pass before a merge to `main`. These are
implementation contracts, not a
whole-library correctness or physiological safety claim.

| Harness | Property | Scope |
| --- | --- | --- |
| `gas_constructor_contract` | Acceptance matches finite, nonnegative fractions with floating-point sum at most one; accepted fields preserve input bits | All pairs of f64 bit patterns |
| `gradient_constructor_contract` | Acceptance matches finite fractions in [0,1]; accepted fields preserve input bits | All f64 pairs; low greater than high is intentionally permitted |
| `scalar_validation_contract` | Positive/nonnegative validators accept exactly their finite domains | All f64 bit patterns |
| `tissue_accessor_bounds` | `tension` is present exactly for indices below 16 and returns zero for zero tissues | All usize indices, zero tissue state; unwind 17 |
| `summary_prefix_bounds` | Checked slice returns the requested prefix exactly when it fits | All usize counts; buffer lengths 0 through 4 |

The state-transition tranche adds:

| Harness | Property | Scope |
| --- | --- | --- |
| `rejected_record_preserves_state` | Invalid depth/duration returns an error before numerical work and preserves snapshot bits | Arbitrary invalid f64 inputs and arbitrary model fields (including invalid states); air |
| `rejected_transit_preserves_state` | Invalid endpoints/duration and zero-duration movement reject without mutation | Arbitrary model fields and invalid input triples; air |
| `rejected_surface_interval_preserves_state` | Invalid duration rejects without mutation | Arbitrary model fields and invalid duration |
| `snapshot_rejects_unknown_version` | Every version other than 1 returns UnsupportedVersion | Otherwise initial model snapshot |
| `snapshot_rejects_invalid_reference` | Nonfinite or below-surface references reject | Otherwise initial model snapshot |
| `surface_snapshot_roundtrip` | Restore/snapshot preserves all fields and floating-point bits | Initial model snapshot; actual validation, unwind 65 |

The atomic-update tranche (`src/verification/model_state.rs`) adds one harness
per public fallible update of `DecoModel`: `record`, `record_pressure`,
`record_transit`, `record_transit_pressure`, `surface_interval`,
`surface_interval_on`, `surface_interval_at`, `record_loop`,
`record_loop_pressure`, `record_loop_transit`, `record_loop_transit_pressure`
and `set_environment` (`<name>_is_atomic`). Each starts from an arbitrary model
state at a sea-level saltwater site with arbitrary input bits. The numerical
update and the gradient-reference refresh are replaced by stubs free to leave
the working copy in any state, and the validator by one that accepts exactly the
states carrying a marker. Property: an error leaves the model bit for bit as it
was, and a success leaves it untouched or in a state the validator accepted.
This is the update's plumbing, not its numbers; that valid updates pass the real
validator is still open. Moving a commit ahead of its validation fails these
harnesses.

The three early-rejection proofs now cover arbitrary representable model states,
which includes every valid loaded state. This uses verification-only Arbitrary
derives; production builds and public APIs are unchanged. The comparison explicitly
checks both raw oxygen fields as well as tissue/settings/reference float bits.
Rejection harnesses assume the documented invalid-input domain. Their downstream
numerical calls (or snapshot model validation) are replaced with panic-only stubs:
reaching a stub fails the proof. Thus the proven path must reject *before* that
call; no successful mathematical result is assumed. The initial-model round-trip is unstubbed.
Kani's `-Z stubbing` enables these verification-only substitutions. A per-harness
timeout fails CI rather than allowing an incomplete run to pass.

Inputs are generated from arbitrary u64 bits, including NaNs, signed zero,
infinities and subnormals. The buffer-length harness assumes lengths fit its four-element backing array;
the new rejection harnesses restrict inputs to their stated invalid domains. Cover properties
check constructor success/error paths, reversed gradient factors, invalid indices,
and exact/undersized buffers. Unwinding assertions and default safety checks
remain enabled. Numerical accuracy is not assumed or established by the structural proofs below.

Trust includes Kani's Rust/float translation, CBMC and its solver, the compiler,
and the execution environment. Proofs use machine floating-point semantics;
the gas sum condition is not a theorem about exact real-number sums. Kani may
report unsupported constructs elsewhere in the compiled crate; a reachable
unsupported construct must fail verification. Timeouts or incomplete unwinding
are unresolved results, never successes.

## Structural state and persistence proofs

| Harness | Property | Scope and abstraction |
| --- | --- | --- |
| `record_validation_failure_is_atomic` | A rejected candidate never changes original state bits | Arbitrary starting fields, constructor-valid environment; arbitrary depth, positive finite duration, air |
| `transit_validation_failure_is_atomic` | Same guarantee for transit | Arbitrary starting fields, constructor-valid environment; arbitrary endpoints, positive finite duration, air |
| `surface_validation_failure_is_atomic` | Same guarantee for surface intervals | Arbitrary starting fields; positive finite duration |
| `accepted_snapshot_preserves_fields` | Every accepted snapshot preserves all fields bit-for-bit | Arbitrary snapshot, including version/reference; abstract validation outcome |
| `accepted_tissues_have_valid_tensions` | Accepted tissue arrays have finite nonnegative individual and total tensions | Arbitrary 16-element nitrogen and helium arrays; actual constructor, unwind 17 |

The three candidate-rejection harnesses replace each unchecked update with an
arbitrary replacement of the candidate model and replace final validation with
NumericalFailure. The replacement can alter *every* field, including settings;
this over-approximates the resulting candidate state. These proofs establish
rollback for any candidate when validation rejects, not that any particular
physical input produces a numerical failure. Covers ensure record/transit can
reach the final-validation failure rather than only early input errors.

The arbitrary-snapshot harness uses nondeterministic validation success/failure
and checks field preservation whenever restore succeeds. It proves the copying
and metadata control flow independently of the numerical validator. It does not
establish that every valid loaded state passes the actual validator. Covers
require accepted cases with and without a gradient reference.

All these structural harnesses unwind at 33 to compare the 32 tissue fields.
The real tissue constructor establishes an invariant used by update validation;
it does not prove that the numerical kernels always produce acceptable values.
No approximation of libm accuracy has been introduced.

## Bounded planner proofs

| Harness | Property | Bounds and assumptions |
| --- | --- | --- |
| `planner_config_contract` | Configuration accepts exactly its documented finite positive/nonnegative domains and a nonzero budget | All f64 bit patterns and u32 budgets; actual validation |
| `planner_rejects_invalid_depth_before_model_work` | Invalid starting depth rejects before model validation and preserves model and buffer | Arbitrary model state and invalid depth; default configuration, air, two slots; panic-only model-validation stub |
| `planner_persistent_ceiling_exhausts_budget` | A ceiling that never clears exhausts the iteration budget without writing stops or modifying the input model | Budgets 1–4, start/last stop 6 m, interval 3 m, air, two slots |
| `planner_last_stop_buffer_and_summary` | Last-stop clearance, buffer error priority, written prefix, untouched tail, exact summary, and input-model preservation | Budgets 1–4, buffer lengths 0–2, start/last stop 6 m, interval 3 m, air |

The last two harnesses use an explicit two-state model: pending ceiling 3 m or
cleared ceiling 0 m. Gradient-factor settings encode this proof-only state;
they are not a physiological model. Validation succeeds, transit preserves that
state, and a one-minute hold either clears it or leaves it pending. The transit
stub asserts that any move to the surface starts with a cleared ceiling.
Gas selection, stop rounding, planner loops, buffer writes and summary arithmetic
are the actual implementation. All planner loops and state comparisons unwind
at 33; successful unwinding is required. This establishes bounded control-flow
properties under the stated abstraction, not numerical accuracy or general
termination for arbitrary configurations and ceilings.

For the clearing case, budget 1 fails before holding; budget 2 permits the hold
and stop write but cannot start the next outer iteration. An empty buffer fails
after the hold. Budgets 3–4 with space succeed with one 6 m/1 minute stop and
1.6 minutes to surface. Success, buffer failure and budget failure are covered.
This case specifically distinguishes a 6 m last stop from a 3 m stop interval.
Mutation check: temporarily replacing the last-stop surface target with the
ordinary one-increment target caused this harness to fail an assertion. The
production implementation was restored before the final verification run.

### Planner update errors and resource guards

Two default harnesses, `planner_transit_failure_is_propagated` and
`planner_hold_failure_is_propagated`, check the first transit/hold failure in the
6 m last-stop scenario. The failing update stub can replace every field of the
planner's private probe before returning NumericalFailure. The planner must
return the corresponding Calculation error, leave the input model unchanged,
and leave the entire buffer unchanged. Symbolic buffer lengths cover 0–2 slots.
These are error-propagation proofs under an abstraction, not demonstrations that
the numerical kernels fail for these particular physical inputs; later failures
after already-written stops remain to be covered.

The actual planner shares its resource guards and its stop-length search with
default proofs:

- `planner_iteration_budget_contract`: for every u32 budget, zero rejects without
  mutation and a positive value succeeds with exactly one unit deducted.
- `planner_hold_trials_grow_to_the_cap`: for every u32 trial length and cap, a
  trial at or past the cap returns StopTooLong; otherwise the next trial is
  strictly longer, within the cap, and double the last unless the cap or the
  first minute intervenes.
- `hold_search_step_narrows_or_settles`: one step of the search from every
  bracketed state and either trial outcome. It reports StopTooLong only at the
  cap with nothing cleared; otherwise it lengthens the trial under the cap,
  strictly narrows the bracket, or settles on a hold that cleared and whose
  predecessor was tried and did not.
- `planner_stop_cap_and_budget_precedence`: the real search inside the planner
  against a ceiling that never clears. Trials run at 1, 2, 4, ... 512 and 600
  minutes under the default cap; a budget of 12 reports the cap and a budget of
  11 runs out first. This harness timed out when a stop was held one minute at
  a time and is now part of the passing inventory.

The first three are unbounded counter-domain proofs of the actual guards. The
step proof shows each step makes progress; that the search finishes within its
fixed trial bound for every cap up to `MAX_STOP_MINUTES` is checked by the unit
tests in `src/plan.rs`, not by Kani. None of these establish behavior of
numerical subcalls.

The search is written as a small state machine the planner loop drives, with
the budget spent in the loop itself. That shape is deliberate: a search that
returned its answer through a `Result` made every later value symbolic and the
whole-planner harnesses went from seconds to timeouts.

### The step planner and its lookups

`AscentPlanner::step` drives the same helpers as `plan_ascent`, a piece at a
time. Three harnesses run it under the same abstraction as the whole-planner
harnesses, with concrete inputs:

- `stepper_last_stop_travels_holds_and_surfaces`: in the 6 m last-stop
  scenario the first step arrives and finds the ceiling pending, the second
  settles a one-minute stop on air, and the third surfaces with the exact
  totals. The input model is preserved. Stepping a finished planner again is
  left to the integration tests; doing it here sends the harness from seconds
  to a timeout.
- `stepper_failed_transit_changes_nothing` and
  `stepper_failed_hold_changes_nothing`: a step whose update fails, with a
  stub free to replace every field of the planner's private probe, returns the
  calculation error and leaves the planner equal to what it was.

These do not show the step planner agrees with `plan_ascent`. That is checked
by execution: an integration test over generated dives, and the `planner` fuzz
target on every input.

`zone_lookups_return_a_configured_value` covers the ascent rate and loop
setpoint lookups for every finite nonnegative depth on one fixed configuration:
the result is always one of the configured values, each over exactly its own
range of depths.

Two small oxygen harnesses sit with the CNS table ones:
`oxygen_slices_are_bounded` shows a depth change is charged to the oxygen
clocks in 1 to 64 slices for any two finite oxygen pressures, and
`loop_drive_has_three_regimes` shows how a 1.3 bar loop on air loads the
tissues at any finite pressure: oxygen, plain diluent, or an oxygen-free mix at
ambient less the setpoint, each in its own band.

## Numerical implementation proofs

The numerical harnesses call the production `haldane_tension` scalar kernel,
which `decay_all` uses for each compartment. There are **no numerical stubs**,
including for `libm::exp2`. Tension inputs range over every finite f64 in [0,16]
bar, including subnormals. This is a proof domain, not an operating recommendation.

| Harness | Guarantee |
| --- | --- |
| `haldane_half_time_stays_between_tensions` | At duration/half-time 4/4 minutes, exp2 returns exactly 0.5; result is finite, between the input tensions, and preserves equilibrium |
| `haldane_two_half_times_containment` | At 8/4 minutes, decay is exactly 0.25 and result is finite and between the input tensions |
| `haldane_four_half_times_containment` | At 16/4 minutes, decay is exactly 0.0625 and result is finite and between the input tensions |
| `published_half_times_normalize_exactly` | Every entry of both nitrogen tables and the helium table is finite and positive; durations h, 2h, 4h produce exact exp2 arguments -1, -2, -4 |
| `haldane_fractional_half_time_equilibrium` | At 1/4 minutes (a non-power-of-two decay factor), equal tensions remain equal |
| `haldane_tiny_duration_preserves_tension` | At 1e-300/4 minutes, exp2 rounds to 1 and every initial tension is preserved numerically, independently of inspired tension |

The table-normalization proof covers both variants, both gases and all 16
compartment indices. Combined with the scalar containment proofs, it connects
one/two/four half-time updates to all published half-times: the exp2 arguments
are identical, and the remaining kernel expression depends only on the two
tensions and resulting decay. This does not generalize to arbitrary durations.

Numerical harnesses unwind at 8 with unwinding checks enabled; normalization is
loop-free. Covers witness uptake/off-gassing, equilibrium, subnormal tensions,
and table-selection branches where relevant. These are local Kani 0.66.0 proofs
using locked libm 0.2.16 on Apple Silicon. CI checks Linux independently; these
results do not establish all target floating-point behavior.

### Cancellation regression and correction

A public-API regression test reproduced a real failure: starting with 1e-20 bar
nitrogen, an inspired pressure of about 1 bar and duration 1e-300 minutes, the
old expression `inspired + (initial - inspired) * decay` returned zero. At that
duration decay rounds to 1, and subtracting nearly equal pressures loses the
small initial tension. This violates interval containment during uptake.

For decay greater than 0.5, the kernel now uses the algebraically equivalent
`initial + (inspired - initial) * (1 - decay)`. Otherwise it retains the original
expression. This avoids that cancellation near the initial state. The public-API
regression exercises all 16 nitrogen compartments; the symbolic tiny-duration
proof covers every input tension pair in its domain. Existing parity tests
check the effects of the changed rounding on regular profiles.

### Arbitrary-decay interpolation

`interpolation_equilibrium_for_any_decay` passed: every finite tension in [0,16]
is preserved numerically when both endpoints are equal, for every finite decay
in [0,1]. Covers check 0, 0.5, 1, and the upper interpolation branch. It uses the
actual shared interpolation helper and no stubs. The helper extraction preserves
the arithmetic introduced by the cancellation correction.

Four default harnesses now prove containment for arbitrary decay by an exhaustive
partition, using the actual production helper and no stubs:

| Harness | Tension ordering | Decay branch |
| --- | --- | --- |
| `containment_uptake_near_initial` | initial <= inspired | decay > 0.5 |
| `containment_uptake_near_inspired` | initial <= inspired | decay <= 0.5 |
| `containment_offgas_near_initial` | initial > inspired | decay > 0.5 |
| `containment_offgas_near_inspired` | initial > inspired | decay <= 0.5 |

Every case quantifies over finite initial/inspired tensions in [0,16] and finite
decay in [0,1], checks finite output and exact interval containment, and covers
an interior decay with unequal tensions. Equality and the 0.5 boundary are
included explicitly. The four cases together cover the original full domain;
no inputs were discarded to get a passing result. They passed locally in about
17–29 seconds each. `interpolation_endpoints_are_exact` separately proves that
decay 0 returns inspired tension and decay 1 returns initial tension for all
input pairs in this domain (numeric, not signed-zero bit equality).

These are floating-point interpolation guarantees, conditional on a finite decay
in [0,1]. The exponential range obligations below connect this to production Haldane
inputs; neither set of proofs bounds error relative to the real-valued solution.

The original monolithic `interpolation_containment_for_any_decay` remains an
opt-in solver benchmark under `cfg(kani_expensive)`, excluded from the passing
inventory. Its 120-second default-solver attempt and a 60-second Z3 attempt
timed out; this limitation no
longer blocks the containment result because the exhaustive partitions passed.
To reproduce the monolithic attempt:

```sh
RUSTFLAGS="--cfg kani_expensive" cargo kani -Z stubbing -Z unstable-options \
  --harness interpolation_containment_for_any_decay --harness-timeout 5m \
  --output-format terse
```

### Exponential range and composition

The following default harnesses execute the actual libm 0.2.16 code without
stubs and retain all generated safety checks:

| Harness | Domain and result |
| --- | --- |
| `haldane_exponent_is_finite_nonpositive` | For finite duration >= 0 and finite half-time >= 1, the actual `-duration / half_time` is finite and <= 0 |
| `exp2_nonpositive_tiny_range` | For -2^-54 < x <= 0, exp2(x) is finite and in [0,1] |
| `exp2_nonpositive_polynomial_range` | For -1075 < x <= -2^-54, exp2(x) is finite and in [0,1], including table reduction, polynomial evaluation, and scaling |
| `exp2_nonpositive_underflow_range` | For finite x <= -1075, exp2(x) is zero |

`published_half_times_normalize_exactly` now also proves every table entry is
at least 1 minute. The exponent harness covers zero, a strictly negative finite
result, and the maximum finite duration with half-time 1. The exp2 partitions
are exhaustive for finite nonpositive inputs, with their boundaries covered.

Together with the exhaustive interpolation proofs, these establish a compositional
scalar Haldane result: for every finite duration >= 0, every published half-time,
and initial/inspired tensions in [0,16] bar, the production scalar update is
finite and stays between its endpoint tensions. This is a range guarantee,
not an accuracy bound, time-monotonicity theorem, or whole-model invariant.
The public-API maximum-duration regression also exercises all 16 compartments,
both variants, and both inert gases at f64::MAX minutes.

The half-time >= 1 premise follows from the shipped tables; it is not an
assumption about arbitrary user-supplied half-times. Public tissue updates use
Variant-selected tables. Inputs with half-time below 1 are outside this result.
In particular, division overflow to negative infinity cannot occur in the
proved production exponent domain.

An optional `exp2_negative_infinity_is_zero` experiment remains under
`cfg(kani_expensive)`: Kani reports a generated NaN-on-division failure inside
libm's negative-infinity path, including when that input is isolated. It is not
counted as passing, and no check was disabled. This case is outside the finite
exponent domain above. Investigate it separately before claiming an exp2 theorem
covering negative infinity or extending the half-time domain below 1.

### Stationary transit correction

A public-API regression also reproduced cancellation in the stationary Schreiner
path at duration 1e-300 minutes: a 1e-20 bar tension became zero. Exactly equal
start/end pressures now dispatch to the stable constant-depth kernel. The
regression compares every compartment by bits for both variants and nitrogen/
helium gases. Moving-pressure Schreiner integration remains unchanged. This is
a regression-tested correction, not a proof of moving-transit correctness.

### Moving Schreiner transit: representative cases

The production moving-pressure expression is extracted into `schreiner_tension`
without changing arithmetic or evaluation order. Six default harnesses execute
that function, including actual `libm::exp`, without stubs. Each quantifies over
all finite initial tensions in [0,16] bar, including subnormals, and checks that
the result is finite and between the minimum/maximum of the initial tension and
the two inspired-pressure endpoints:

| Harness pair | Inspired-pressure ramp (bar) | Duration / half-time (minutes) |
| --- | --- | --- |
| `schreiner_rising_pressure_containment`, `schreiner_falling_pressure_containment` | 1 to 2 / 2 to 1 | 4 / 4 (fastest A nitrogen compartment) |
| `schreiner_c_rising_containment`, `schreiner_c_falling_containment` | 1 to 2 / 2 to 1 | 5 / 5 (fastest C nitrogen compartment) |
| `schreiner_helium_rising_containment`, `schreiner_helium_falling_containment` | 1 to 2 / 2 to 1 | 1.51 / 1.51 (fastest helium compartment) |

The floating-point rate is the indicated endpoint difference divided by duration.
Each proof covers zero, 16 bar, and a positive subnormal initial tension and uses
unwind 8 with generated checks enabled. These are representative moving-ramp
proofs, not universal proofs for all rates, durations, or compartments.

`tests/it/tissues.rs::moving_transit_matches_high_precision_reference` additionally
checks five rising/falling ramps through the public API against an independent
100-digit Decimal evaluation of the real equation, rounded once at the output.
The tolerance is 1e-12 bar. Reproduce the reference values with:

```sh
python3 verification/schreiner_reference.py
```

Two broader experiments, `schreiner_symbolic_rising_containment` and
`schreiner_symbolic_falling_containment`, quantify over all three tensions in
[0,16] at duration/half-time 4/4 minutes. Both timed out after 60 seconds and
remain under `cfg(kani_expensive)`, outside the passing inventory and default CI:

```sh
RUSTFLAGS="--cfg kani_expensive" cargo kani -Z stubbing -Z unstable-options \
  --harness schreiner_symbolic --harness-timeout 5m --output-format terse
```

Six further `schreiner_partition_*` experiments split rising/falling ramps by
whether the initial tension is below, inside, or above the endpoint interval.
The cases exhaust the same domain, with boundary equality assigned explicitly.
All six also timed out at 60 seconds each and remain opt-in. Reproduce with
`--harness schreiner_partition` and the same opt-in command above. No assumptions
were narrowed to present these attempts as proofs. A different numerical proof
strategy is needed before claiming general moving-transit bounds; timeouts
establish neither success nor a counterexample.

This is numerical accuracy testing, not a formal error bound. Existing
whole-leg versus subdivided-leg tests continue to check transit consistency.
The stationary-transit correction remains in place; this extraction changes no
moving-transit behavior.

Still open: exact real-number error bounds, correctly rounded midpoint results,
a formal Rust/Lean correspondence for the exp2 accuracy bound, time monotonicity,
whole-model successful-update invariants, and Schreiner correctness. The earlier
full 16-compartment numerical attempt remains unresolved; scalar decomposition
makes smaller obligations tractable. The separate [Lean specification](lean/README.md) now proves 16 real-number
kinetics theorems, nine conditional error-accounting theorems, and 11
binary64 rounding-contract theorems. The latter discharge interpolation
residual bounds and instantiate the division budget under nearest-rounding
semantics, including subnormals; see [BINARY64.md](lean/BINARY64.md). Six further
theorems establish [partial exp2 accuracy certificates](lean/EXP2.md) for the
near-zero and underflow regions, including a uniform Haldane underflow-tail bound. See the
[Haldane error-bound contract](lean/ROUNDING.md) for what is and is not established.
These do not establish unconditional accuracy of the actual Rust kernel or
resolve the remaining moving-Schreiner implementation obligations.

## Gradient factors, coefficients, and ceilings

[The gradient/ceiling specification](lean/GRADIENT_CEILING.md) adds 17 checked
real-number theorems for interpolation bounds and endpoints, pressure
monotonicity, coefficient blending, and the constant-GF ceiling inequality.
Three new unstubbed Kani harnesses cover GF endpoints for every valid GF pair,
normalization with arbitrary finite nonnegative pressures, and the degenerate
reference-span fallback. The endpoint proof exposed a real cancellation bug:
GF 1/tiny returned zero at the surface. GF now uses the shared stable interpolation
helper; Haldane retains exactly its existing arithmetic order.

Stable coefficient blending now normalizes the gas weight before interpolation
and preserves pure-gas coefficients exactly. Three further unstubbed harnesses
check pure-gas identity, weight normalization over all valid gas tension pairs,
and the published coefficient bounds. Regression tests first reproduced
subnormal coefficient corruption and extreme-mixture range failures, then passed
with the normalized formulation.

The CNS table domain/range harness checks the actual lookup for every pressure
bit pattern, including invalid values, interval interpolation, and both tails.
It does not cover oxygen accumulation via `powf` or CNS recovery via `exp2`.
The separate [oxygen-clock specification](lean/OXYGEN.md) proves eight real-number
properties of accumulation and CNS recovery, and ten of the limit the CNS clock
uses past the end of its table; it does not discharge those floating-point
obligations. Two further specifications cover code that has no numerical proof
here: [rebreather loops](lean/LOOP.md), six theorems on the inert pressure a
loop delivers and why a loop depth change integrates in closed form, and the
[stop search](lean/HOLD_SEARCH.md), six on the arithmetic that makes each step
of the planner's search make progress.
Proof completion is tracked by the checked suite output, not inclusion in this
inventory alone.

## Remaining roadmap

1. State transitions: prove successful updates preserve finite nonnegative state,
   errors preserve every state field, and snapshot restoration preserves valid
   state while rejecting invalid metadata. Include arithmetic paths, not only
   early validation returns. Compare floats by bits when checking preservation.
2. Planner: expand the bounded two-state proofs to multiple stops, gas lists,
   and failures after a written prefix; connect the proved resource guards to
   complete loop execution. Establish general termination using
   the decreasing budget and bounded internal loops, then connect the abstract
   ceiling behavior to the numerical model. Continuous transit clearance needs
   a separate argument beyond endpoint checks.
3. Numerical specification: real-number specifications for blended
   coefficients, oxygen exposure, and constant-GF ceilings are checked (see
   above). Remaining: the sliding-GF ceiling bisection (bracket invariant,
   uniqueness, convergence) and OTU recovery, which is not modeled.
4. Refinement: establish error bounds for the actual f64 expressions and pinned
   libm implementation over documented domains. Any abstraction remains a
   conditional proof until its contract is independently justified.

Numerical update success, concrete numerical-failure reachability, acceptance of
arbitrary valid loaded-state round-trips by the real numerical validator, floating-point
refinement of the oxygen, blending and ceiling specifications, general planner proofs, and a formal Rust/Lean correspondence for the libm
error bounds remain open.
A direct unstubbed tissue update feasibility attempt (1 or 2 minutes at 4 bar)
was stopped during solver processing without a result; it is not included in the
passing proof inventory. Expanding numerical proofs needs a separate solver-cost
investigation. Keep parity tests and fuzzing alongside proofs. Add expensive
proofs to scheduled CI only once executable harnesses exist. Record useful
counterexamples as regression tests; never weaken assumptions just to obtain a
passing result without documenting the reduced scope.
