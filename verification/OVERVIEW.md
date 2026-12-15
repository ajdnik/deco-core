# What is verified, and on what it rests

This page summarises the formal verification of deco-core in one place: what
is guaranteed, what each guarantee assumes, and what is still open. The pages
it links to have the detail, exact bounds and theorem names.

None of this is a claim that the Bühlmann model, or any setting of it, is
physiologically safe. Everything here is about whether the code computes what
the model says it should, and how far floating-point arithmetic can move it.

## Three layers

| Layer | Checks | Where |
| --- | --- | --- |
| Tests and fuzzing | Behaviour against published tables, other planners, real dive logs and generated dives | [`tests/`](../tests), [`fuzz/`](../fuzz), the [validation guide](../docs/validation.md) |
| Kani | Contracts on the actual Rust code: no panics or undefined behaviour in the harnessed functions, input validation, rollback on error, ranges of the numerical kernels | [`README.md`](README.md), [`inventory.json`](inventory.json) |
| Lean | The mathematics of the model over the reals, and an operation-by-operation model of its binary64 rounding | [`lean/README.md`](lean/README.md) |

Kani works on the compiled Rust code but proves bounded properties with
machine arithmetic. Lean proves unbounded properties of the formulas and of a
rounding model of them; it does not read the Rust code.

## What is guaranteed

### The model's mathematics (Lean, real numbers)

- **Tissue kinetics.** The Haldane and Schreiner expressions solve the uptake
  equation, start at the initial tension, stay between their endpoints, and
  split at any time without changing the result. ([lean/README.md](lean/README.md))
- **Gradient factors and the ceiling.** With a sliding gradient factor the
  allowance is not monotone in pressure, but because the GF reference is kept
  at or below every compartment's GF Low ceiling (proved for the refresh the
  model runs), the safe pressures are everything below some depth. The
  ceiling bisection returns a safe pressure within `tension / 2^30` of that
  depth. ([GRADIENT_CEILING.md](lean/GRADIENT_CEILING.md))
- **Stop search.** When a longer hold is never harder to leave, the planner's
  search returns the first clearing minute within `2 ⌈log₂ cap⌉ + 2` trials.
  Waiting is proved never to raise the ceiling, up to the bisection's
  resolution, when every compartment is off-gassing with fixed coefficients;
  beyond that case it is a regression test. Given that, the planner loop
  surfaces or reports a stop too long within `(d + 1) (4 ⌈log₂ cap⌉ + 8)`
  steps from stop depth `d`. ([HOLD_SEARCH.md](lean/HOLD_SEARCH.md#the-planner-loop))
- **Oxygen and loops.** CNS and OTU charging and recovery, the CNS limit past
  the NOAA table, and the inert pressure a rebreather loop delivers. The CNS
  table limit never rises with pressure, under binary64 rounding.
  ([OXYGEN.md](lean/OXYGEN.md), [LOOP.md](lean/LOOP.md))

### The model under binary64 rounding (Lean, rounding model)

- **libm's exp2** is within `2^-47` (relative, a few units in the last place)
  of `2^x` on every finite nonpositive argument, from libm's exact table and
  coefficients.
  ([EXP2.md](lean/EXP2.md))
- **One tissue update** at constant depth, of any length, is within
  `1/(4·10^12)` bar of the real Haldane result.
  ([BINARY64.md](lean/BINARY64.md), [GRADIENT_CEILING.md](lean/GRADIENT_CEILING.md#from-a-tissue-update-to-the-reported-ceiling))
- **One transit** across a ramp with `|R| · halftime ≤ W` is within
  `(W + 16)/2^44` bar of the real Schreiner result: under `1.2·10^-10` bar for
  ramps up to 3 bar a minute. The bound states its growth for very short,
  steep transits rather than hiding it. ([GRADIENT_CEILING.md](lean/GRADIENT_CEILING.md#depth-changes))
- **The reported ceiling after a dive.** From depth and gas, through
  `N ≤ 3·10^6` rounded constant-depth updates, the rounded GF reference refresh, the rounded
  coefficient blend and the rounded ceiling search: at the ceiling the model
  reports, and at every deeper pressure up to 16 bar, the real model on the
  real tensions is short of its allowance by at most
  `2^-30 + 140 (2^-41 + N/(4·10^12))` bar: under `4·10^-8` bar for a planned
  dive of a thousand segments, two microbar for ten hours sampled every second. A dive given
  as a list of stays, moves and rebreather loop holds and depth changes is
  covered the same way,
  each segment adding its own budget: about `2·10^-6` bar for a thousand stays
  and a hundred moves. Everything about the computed run is derived except
  that the model accepted every update, which its validation enforces.
  ([GRADIENT_CEILING.md](lean/GRADIENT_CEILING.md#a-dive-as-a-list-of-segments)) ([GRADIENT_CEILING.md](lean/GRADIENT_CEILING.md#a-whole-dive))
- **CNS recovery** under rounding. ([OXYGEN.md](lean/OXYGEN.md))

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

**The rounding model stands in for the Rust code.** Each f64 operation is
modelled as the exact result rounded to the nearest binary64 value, including
subnormals (`RoundsNearestOn`). That the Lean operation sequence is the one the
Rust code performs is checked by reading, by the Kani range proofs, and by
`tests/exp2_model`, which reproduces libm's exp2 bit for bit on boundaries,
table nodes, ties and a 200,000-input sweep; it is not proved.
Compiler and hardware conformance to IEEE 754 round-to-nearest is trusted.

**Facts imported from Kani.** A few Lean theorems take as premises facts that
Kani proves about the Rust code, stated where they are used:

- exp2 returns exactly one near zero, zero past underflow, and at most one in
  between (`exp2_nonpositive_*_range`);
- a computed tension stays between its starting tension and inspired pressure,
  so it is nonnegative and in range (`containment_*`).

**Kani itself.** Kani's translation of Rust, CBMC and its SAT solver, and the
pinned libm source are trusted. Timeouts and incomplete unwinding fail the
gate rather than pass.

**Domains.** The rounding results hold on the model's working domain: tissue
and ambient pressures up to 16 bar (7.5 bar per inert gas), a surface pressure
of at least half a bar, the published ZH-L16 coefficients (the bounds used
contain every table entry with margin, and a compartment's helium and nitrogen
coefficients differ by at most `1/2` in `a` and `1/10` in `b`, checked against
the tables), gradient factors in `[0, 1]`, and a
compartment that has breathed air (total tension at least a quarter bar).
Each theorem states its own.

## What is open

- **Rebreather loop legs that end next to a boundary under rounding.** Loop
  holds are covered at any depth, and depth changes whether or not they cross a
  boundary where the loop changes character, as long as each end is at least
  `2^-30` bar from both boundaries and the leg is no faster than 128 bar a
  minute. Kani containment for general Schreiner ramps also still times out;
  the Lean error bound covers them instead.
- **Oxygen accumulation under rounding**, which needs a libm `pow` certificate.
- **Whole-model state.** Every public update is proved atomic in Kani: it
  commits only a copy the validator accepted, and an error leaves the model
  bit for bit unchanged. Open: that valid updates in the model's domain always
  pass the real validator, and that it accepts every valid snapshot.
- **The planner loop.** Termination is proved for a model of the step machine
  through any number of stops and gas switches, given that waiting and
  ascending do not raise the ceiling, which is proved only for off-gassing
  compartments. Continuous ascent clearance, and the correspondence of the
  model with the Rust code beyond inspection, remain open.
- **A proved Rust-to-Lean link**, for example by extracting Lean from the Rust
  code, which would make the rounding results unconditional.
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
