# Formal verification

For a one-page summary of what Kani and the Lean specification guarantee, what
those guarantees rest on, and what is open, see [OVERVIEW.md](OVERVIEW.md).
This page covers the Kani proofs in detail.

## Run the implementation proofs

Install Rust through rustup, then:

```sh
make setup-kani   # Kani 0.66.0
make kani         # or one slice of it: make kani KANI_SHARD=1/4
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

Normal builds contain no Kani code or dependency. `Cargo.toml`
registers `cfg(kani)` with the `unexpected_cfgs` lint's check-cfg list.

## Proof inventory

All 67 default harnesses passed locally with Kani 0.66.0 / CBMC 6.8.0
on Apple Silicon, including 141 satisfied reachability covers. The audited
inventory includes gradient-factor, coefficient-blending, and CNS-table contracts,
and the two function contracts (`-Z function-contracts`) the numerical
harnesses are composed from.
The workflow checks Linux on hosted runners. These are
implementation contracts, not a
whole-library correctness or physiological safety claim.

| Harness | Property | Scope |
| --- | --- | --- |
| `gas_constructor_contract` | Accepted exactly when the shares add up to at most one rounding step over the whole; that step comes off the helium and the three parts make up the whole | All pairs of fractions |
| `gradient_constructor_contract` | Accepted exactly when both are at most 100% | All u32 pairs; low greater than high is intentionally permitted |
| `scalar_validation_contract` | Positive, nonnegative and pressure validators accept exactly their domains | All i64 values |
| `tissue_accessor_bounds` | `tension` is present exactly for indices below 16 and returns zero for zero tissues | All usize indices, zero tissue state; unwind 17 |
| `best_mix_is_a_gas` | `Gas::best_mix` returns a mix exactly when the depths, the limit and the water make sense, and its shares are at most the whole | All inputs; the quotient and the water pressure may be anything |
| `written_prefix_bounds` | Returns exactly the written prefix of the caller's buffer | Every written count that fits; buffer lengths 0 through 4 |

The state-transition tranche adds:

| Harness | Property | Scope |
| --- | --- | --- |
| `rejected_record_preserves_state` | Invalid depth/duration returns an error before numerical work and preserves snapshot bits | Arbitrary invalid inputs and arbitrary model fields (including invalid states); air |
| `rejected_transit_preserves_state` | Invalid endpoints/duration and zero-duration movement reject without mutation | Arbitrary model fields and invalid input triples; air |
| `rejected_surface_interval_preserves_state` | Invalid duration rejects without mutation | Arbitrary model fields and invalid duration |
| `snapshot_rejects_unknown_version` | Every version other than 2 returns UnsupportedVersion | Otherwise initial model snapshot |
| `snapshot_rejects_invalid_reference` | Below-surface or over-range references reject | Otherwise initial model snapshot |
| `surface_snapshot_roundtrip` | Restore/snapshot preserves all fields | Initial model snapshot; actual validation, unwind 65 |

The atomic-update tranche (`src/verification/model_state.rs`) adds one harness
per public fallible update of `DecoModel`: `record`, `record_pressure`,
`record_transit`, `record_transit_pressure`, `surface_interval`,
`surface_interval_on`, `surface_interval_at`, `record_loop`,
`record_loop_pressure`, `record_loop_transit`, `record_loop_transit_pressure`
and `set_environment` (`<name>_is_atomic`). Each starts from an arbitrary model
state with arbitrary inputs, at any site; the pressure a depth converts to is
free to be anything. The numerical
update and the gradient-reference refresh are replaced by stubs free to leave
the working copy in any state, and the validator by one that accepts exactly the
states carrying a marker. Property: an error leaves the model bit for bit as it
was, and a success leaves it untouched or in a state the validator accepted.
This is the update's plumbing, not its numbers; that valid updates pass the real
validator is still open. Moving a commit ahead of its validation fails these
harnesses.

The three early-rejection proofs now cover arbitrary representable model states,
which includes every valid loaded state. This uses verification-only Arbitrary
derives; production builds and public APIs are unchanged. The comparison covers
every field, the oxygen clocks included.
Rejection harnesses assume the documented invalid-input domain. Their downstream
numerical calls (or snapshot model validation) are replaced with panic-only stubs:
reaching a stub fails the proof. Thus the proven path must reject *before* that
call; no successful mathematical result is assumed. The initial-model round-trip is unstubbed.
Kani's `-Z stubbing` enables these verification-only substitutions. A per-harness
timeout fails CI rather than allowing an incomplete run to pass.

Inputs are arbitrary integers of each unit, valid or not. The buffer-length harness assumes lengths fit its four-element backing array;
the new rejection harnesses restrict inputs to their stated invalid domains. Cover properties
check constructor success/error paths, reversed gradient factors, invalid indices,
and exact/undersized buffers. Unwinding assertions and default safety checks
remain enabled. Numerical accuracy is not assumed or established by the structural proofs below.

Trust includes Kani's Rust translation, CBMC and its solvers, the compiler,
and the execution environment. Kani may
report unsupported constructs elsewhere in the compiled crate; a reachable
unsupported construct must fail verification. Timeouts or incomplete unwinding
are unresolved results, never successes.

## Structural state and persistence proofs

| Harness | Property | Scope and abstraction |
| --- | --- | --- |
| `record_validation_failure_is_atomic` | A rejected candidate never changes original state bits | Arbitrary starting fields, any environment; arbitrary depth, positive duration, air |
| `transit_validation_failure_is_atomic` | Same guarantee for transit | Arbitrary starting fields, any environment; arbitrary endpoints, positive duration, air |
| `surface_validation_failure_is_atomic` | Same guarantee for surface intervals | Arbitrary starting fields; positive duration |
| `accepted_snapshot_preserves_fields` | Every accepted snapshot preserves all fields bit-for-bit | Arbitrary snapshot, including version/reference; abstract validation outcome |
| `accepted_tissues_have_valid_tensions` | Accepted tissue arrays have nonnegative tensions of at most 16 bar in total | Arbitrary 16-element nitrogen and helium arrays; actual constructor, unwind 17 |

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

## Bounded planner proofs

| Harness | Property | Bounds and assumptions |
| --- | --- | --- |
| `planner_config_contract` | Configuration accepts exactly its documented domains, upper limits included, and a nonzero budget | All bit patterns; actual validation |
| `planner_rejects_invalid_depth_before_model_work` | Invalid starting depth rejects before model validation and preserves model and buffer | Arbitrary model state and invalid depth; default configuration, air, two slots; panic-only model-validation stub |
| `planner_writes_the_last_stop_and_surfaces` | The stop written, the rest of the buffer untouched, and the exact summary | Budget 3, one slot; the 6 m scenario below |
| `planner_without_room_reports_the_buffer` | A stop with no slot for it is `BufferTooSmall` | Budget 2, no slots; the same scenario |
| `planner_out_of_budget_keeps_the_stops_written` | `BudgetExceeded` leaves the stop written before it in the buffer | Budget 2, two slots; the same scenario |
| `planner_reports_a_stop_past_the_cap` | A ceiling that never clears is `StopTooLong` at the cap, and nothing is written | Budget 12, start and last stop 6 m, air, two slots |
| `planner_persistent_ceiling_exhausts_budget` | The same ceiling, one trial before the cap, is `BudgetExceeded` | Budget 11, otherwise the same |

All but the first also check that the input model is unchanged.

The last five harnesses use an explicit two-state model: pending ceiling 3 m or
cleared ceiling 0 m. Gradient-factor settings encode this proof-only state;
they are not a physiological model. Validation succeeds, transit preserves that
state, and a one-minute hold either clears it or leaves it pending. The transit
stub asserts that any move to the surface starts with a cleared ceiling.
Gas selection, stop rounding, planner loops, buffer writes and summary arithmetic
are the actual implementation. All planner loops and state comparisons unwind
at 33; successful unwinding is required. This establishes bounded control-flow
properties under the stated abstraction, not numerical accuracy or general
termination for arbitrary configurations and ceilings.

In the 6 m scenario the diver starts at 6 m with the last stop there and stops 3 m
apart, on air. The first step travels and finds the ceiling pending, the second
settles a one-minute stop, and the third surfaces after 1.6 minutes in all.
This case specifically distinguishes a 6 m last stop from a 3 m stop interval.
Mutation check: temporarily replacing the last-stop surface target with the
ordinary one-increment target caused the harness for this scenario to fail an
assertion. The production implementation was restored before the final verification run.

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
- `planner_reports_a_stop_past_the_cap` and
  `planner_persistent_ceiling_exhausts_budget`: the real search inside the planner
  against a ceiling that never clears. Trials run at 1, 2, 4, ... 512 and 600
  minutes under the default cap; a budget of 12 reports the cap and a budget of
  11 runs out first.

The first three are unbounded counter-domain proofs of the actual guards. The
step proof shows each step makes progress; that the search finishes within its
fixed trial bound for every cap up to `MAX_STOP_MINUTES` is checked by the unit
tests in `src/plan.rs` and [proved in Lean](extracted/README.md), not by Kani. None of these establish behavior of
numerical subcalls.

`plan_ascent` calls `AscentPlanner::step` until the diver has surfaced, so these
harnesses run `step` as well. The budget and the number of slots are fixed in each
one. Left free, they make every later step's state symbolic and the harness times
out. That the result holds for every budget and buffer is
[proved in Lean](extracted/README.md).

### The step planner and its lookups

Three harnesses run `AscentPlanner::step` alone under the same abstraction as the
whole-planner harnesses, with concrete inputs:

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

`zone_lookups_return_a_configured_value` covers the ascent rate and loop
setpoint lookups for every nonnegative depth on one fixed configuration:
the result is always one of the configured values, each over exactly its own
range of depths.

Two small oxygen harnesses sit with the CNS table ones:
`oxygen_slices_are_bounded` shows a depth change is charged to the oxygen
clocks in 1 to 64 slices for any two oxygen pressures, and
`loop_drive_has_three_regimes` shows how a 1.3 bar loop on air loads the
tissues at any pressure: oxygen, plain diluent, or an oxygen-free mix at
ambient less the setpoint, each in its own band.

## Numerical implementation proofs

The model computes in integers: pressures are `i64` with 40 fractional bits,
shares have 31 or 64. Kani sees exactly the arithmetic the target runs, so
there is no floating-point semantics to trust and no libm in the picture. What
limits it is multiplication: a product of two unknown 64-bit words is out of
reach except for its simplest bounds. The numerical proofs are therefore built
on two function contracts, each proved on the real code for every input with
the kissat solver, and reused through `stub_verified`:

- `fixed::scale` (value times fraction, to nearest): no larger than the value,
  and never of the opposite sign.
- `fixed::mul_fraction` (the high word of a product): below the other factor.

| Harness | Guarantee |
| --- | --- |
| `haldane_is_contained` | A hold leaves the tension between where it was and the inspired pressure, for any two pressures up to 16 bar, any duration, any half-time, and whatever the uptake comes out as |
| `uptake_never_wraps` | The table node and the series step combine without wrapping, for any duration and half-time |
| `exp2_of_nonpositive_is_at_most_one` | `2^x` is at most one for every `x` that is not positive, and one at zero |
| `published_half_times_drive_the_kernels` | Every published half-time is from 1 to 635 minutes and is the one the kernels use |
| `portion_is_contained`, `to_share_rounds_to_nearest` | Shares of a value stay within it, the whole is exact, and rounding a share is to nearest |
| `ceiling_search_step_halves_the_bracket` | From any bracket one halving stays inside and at least halves it, and 31 of them cover any tension up to 16 bar |

These are range guarantees, not accuracy bounds. How far each kernel is from
the real function is proved in [Lean](lean/FIXED.md) for the same integer
operations, and sampled against high-precision references in the tests.

Containment is not proved here for a moving transit. It needs the ramp share to
be no larger than the uptake, a fact about the real functions that Kani cannot
see; the Lean error bound covers transits instead.

Running all 31 halvings of the ceiling search in one harness timed out. The
single-step proof takes its place.

`tests/it/tissues.rs::moving_transit_matches_high_precision_reference` checks
five rising and falling ramps through the public API against an independent
100-digit evaluation of the real equation. Reproduce the reference values with:

```sh
python3 verification/schreiner_reference.py
```

## Gradient factors, coefficients, and oxygen

`gradient_factor_is_contained` and `blend_is_contained` cover every pair of
settings and any tensions, on the verified `scale` contract, with the position
along the line or the gas weight free to be anything. Endpoints, pure gases and
the fallback without a reference are exact. The ceiling search evaluates the
gradient factor through a prepared line instead of a division;
`factor_line_is_contained` and `factor_line_no_span_uses_high` give it the same
two guarantees.

The CNS harnesses run the actual lookup at every pressure.
`cns_clock_limit_is_positive_and_bounded` covers the limit past the end of the
table as well. It was out of reach while that limit went through libm's `pow`.

The [gradient and ceiling](lean/GRADIENT_CEILING.md), [oxygen](lean/OXYGEN.md),
[loop](lean/LOOP.md) and [stop search](lean/HOLD_SEARCH.md) specifications in
Lean prove the real-number properties these implementations are held to.

## Remaining roadmap

1. State transitions: show that valid updates in the model's domain pass the
   real validator. Two gases moving in opposite directions can briefly add up to
   more than either, so the domain has to leave room below 16 bar.
2. Planner: expand the bounded two-state proofs to multiple stops, gas lists,
   and failures after a written prefix. That the loop ends, and what each step
   does, is [proved in Lean](extracted/README.md). Continuous transit clearance
   needs a separate argument beyond endpoint checks.

The link between the Rust integer operations and their Lean model is
[proved](extracted/README.md) for the functions listed there.

Keep parity tests and fuzzing alongside proofs. Record useful counterexamples as
regression tests; never weaken assumptions just to obtain a passing result
without documenting the reduced scope.
