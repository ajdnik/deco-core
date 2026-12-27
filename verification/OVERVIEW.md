# What is verified, and on what it rests

This page summarises the formal verification of deco-core in one place: what
is guaranteed, what each guarantee assumes, and what is still open. The pages
it links to have the detail, exact bounds and theorem names.

None of this is a claim that the Bühlmann model, or any setting of it, is
physiologically safe. Everything here is about whether the code computes what
the model says it should, and how far its fixed-point arithmetic can move it.

## Three layers

| Layer | Checks | Where |
| --- | --- | --- |
| Tests and fuzzing | Behaviour against published tables, other planners, real dive logs and generated dives | [`tests/`](../tests), [`fuzz/`](../fuzz), the [validation guide](../docs/validation.md) |
| Kani | Contracts on the actual Rust code: no panics or undefined behaviour in the harnessed functions, input validation, rollback on error, ranges of the numerical kernels | [`README.md`](README.md), [`inventory.json`](inventory.json) |
| Lean | The mathematics of the model over the reals, and an operation-by-operation model of its fixed-point arithmetic | [`lean/README.md`](lean/README.md) |

Kani works on the compiled Rust code but proves bounded properties with
machine arithmetic. Lean proves unbounded properties of the formulas and of a
model of the integer operations; it does not read the Rust code.

## What is guaranteed

### The model's mathematics (Lean, real numbers)

- **Tissue kinetics.** The Haldane and Schreiner expressions solve the uptake
  equation, start at the initial tension, stay between their endpoints, and
  split at any time without changing the result. ([lean/README.md](lean/README.md))
- **Gradient factors and the ceiling.** With a sliding gradient factor the
  allowance is not monotone in pressure, but because the GF reference is kept
  at or below every compartment's GF Low ceiling (proved for the refresh the
  model runs), the safe pressures are everything below some depth. The
  ceiling bisection of the real model returns a safe pressure within
  `tension / 2^30` of that depth. ([GRADIENT_CEILING.md](lean/GRADIENT_CEILING.md))
- **Stop search.** When a longer hold is never harder to leave, the planner's
  search returns the first clearing minute within `2 ⌈log₂ cap⌉ + 2` trials.
  Waiting is proved never to raise the ceiling, up to the bisection's
  resolution, when every compartment is off-gassing with fixed coefficients;
  beyond that case it is a regression test. Given that, the planner loop
  surfaces or reports a stop too long within `(d + 1) (4 ⌈log₂ cap⌉ + 8)`
  steps from stop depth `d`. ([HOLD_SEARCH.md](lean/HOLD_SEARCH.md#the-planner-loop))
- **Oxygen and loops.** CNS and OTU charging and recovery, the CNS limit past
  the NOAA table, and the inert pressure a rebreather loop delivers. The CNS
  table limit never rises with pressure, as computed.
  ([OXYGEN.md](lean/OXYGEN.md), [LOOP.md](lean/LOOP.md))

### The model in fixed point (Lean, integer operations)

- **The kernels.** The uptake over `t` milliseconds is within `(t + 8) / 2^64` of
  `1 - 2^(-t/h)`, and the ramp's share within `(7 t + 70) / 2^64`, from the
  library's own tables, each entry of which is certified.
- **One tissue update** adds at most `2^-41 + (t + 10) / 2^56` bar at constant
  depth, half a picobar and a little for its length, and twice the first term on
  a transit, however steep.
- **The reported ceiling after a dive.** For a dive given as a list of stays,
  moves, and rebreather loop holds and depth changes, through the GF reference
  refresh, the coefficient blend and the ceiling search: at the ceiling the model
  reports, and at every deeper pressure up to 16 bar, the real model on the real
  tensions is short of its allowance by at most `2^-23 + 140 δ` bar, where `δ` is
  the inspired pressure's rounding plus each segment's budget. That is 0.26
  microbar for a thousand open-circuit stays over ten hours, and 5 microbar for
  ten hours recorded every second. A loop adds 2 microbar, and about 6 more for
  each depth change on it at 3 bar a minute.
- **The ceiling is not needlessly deep**: a pressure the real model allows with
  0.13 microbar to spare is at most 7.5 nanobar shallower.
- **The oxygen clocks after a dive.** Over the same slices the model charges, the
  OTU count is within `2^-30` units a minute of the real formula's, a millionth of
  a unit in ten hours. The CNS clock is within one part in 2.6 million of what is
  charged up to 1.6 bar and one in a thousand past it. That covers the logarithm
  and power kernels, both NOAA tables, the limit past the table, and recovery.
  ([OXYGEN.md](lean/OXYGEN.md#in-fixed-point))

Details and exact statements: [FIXED.md](lean/FIXED.md).

### The Rust code (Kani)

Constructors and validators accept exactly their documented domains; rejected
updates leave the model unchanged, bit for bit; snapshots round-trip; the
numerical kernels stay finite and between their endpoint tensions for every
finite input in their domain; the planner's guards, stop-length search and
error propagation behave as specified under a two-state ceiling abstraction.
The full list, with bounds and abstractions, is in [README.md](README.md).

## What the guarantees rest on

**The Lean kernel and mathlib.** Every theorem is checked by Lean's kernel,
with mathlib pinned. `lean/Audit.lean` walks every theorem in the
specification and fails unless each depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's standard axioms. There is no
`sorry` and no custom axiom; CI enforces both.

**The Lean definitions stand in for the Rust code.** They are the same integer
operations in the same order. For the arithmetic kernels, the model's ceiling, the
oxygen clocks, stays and moves on open circuit or a loop, the constructors, and a step
of the planner that is [proved](extracted/README.md); for the rest it is by reading.
[DEFINITIONS.md](extracted/DEFINITIONS.md) sets the definitions beside the code for a
reader. What a script can compare, `check_fixed_model.py` does, in CI: the constant
tables, the published coefficients, and the kernels against the Rust unit tests'
vectors. There is no
rounding mode to trust. Lean's integers do not wrap; Kani checks the functions it
covers for overflow.

**Kani itself.** Kani's translation of Rust, CBMC and its SAT solvers are trusted.
Timeouts and incomplete unwinding fail the gate rather than pass.

**Domains.** The fixed-point results hold on the model's working domain: ambient
pressures and stored tensions up to 16 bar, the published ZH-L16 coefficients
(the bounds used contain every table entry with margin, checked against the
tables), `GF Low ≤ GF High`, loop setpoints up to 8 bar with a diluent of at most
half oxygen, and a compartment that has breathed air (total tension at least a
quarter bar). [FIXED.md](lean/FIXED.md#domain) has the full list, and each
theorem states its own.

## What is open

- **Charging a depth change in slices.** The oxygen proofs compare with the real
  formula over the same slices, not with charging it continuously along the way.
- **Containment of a moving transit in Kani.** The Lean error bound covers it
  instead.
- **Whole-model state.** Every public update is proved atomic in Kani: it
  commits only a copy the validator accepted, and an error leaves the model
  bit for bit unchanged. In Lean, `restore` is [proved](extracted/README.md) to accept
  every snapshot of a model the API made. Open: that valid updates in the model's
  domain always pass the real validator.
- **The planner loop.** Termination is proved for a model of the step machine
  through any number of stops and gas switches, given that waiting and
  ascending do not raise the ceiling, which is proved only for off-gassing
  compartments. Continuous ascent clearance remains open. What one step of the Rust
  planner does is [proved](extracted/README.md); that the model of the loop is the
  same machine is by reading, except for the stop search and that no leg goes down.
- **A proved Rust-to-Lean link**, which would make the fixed-point results
  unconditional. [`extracted`](extracted/README.md) translates the Rust code to
  Lean and proves that the arithmetic kernels, the model's ceiling, the
  oxygen clocks, and stays and moves on open circuit or a rebreather loop are the
  definitions in `lean`, and so is the planner's stop search. It also proves what a
  step of the planner does, and that `plan_ascent` and `plan_loop_ascent` return the plan
  those steps give, and that the constructors make only models these theorems hold for.
  The tools and their models of the Rust library are trusted.
- **Stops with compartments still on-gassing, and trimix**, where waiting not
  raising the ceiling is a regression test, not a proof.

The Kani obligations are tracked in [`inventory.json`](inventory.json).

## Running it

```sh
# Kani (from the repository root)
python3 verification/run_kani.py

# Lean (from verification/lean)
lake exe cache get $(cat cache-modules.txt)
lake build
python3 check_axioms.py
```

Both run in CI on every pull request and are required to merge.
