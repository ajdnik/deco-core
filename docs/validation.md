Reference tests, fuzzing, Kani proofs and the Lean specification.

## Reference tests

Five independent references and the last floating-point release, all encoded as
tests.

### Against Subsurface

[Subsurface](https://github.com/subsurface/subsurface) is the most widely used
open-source dive planner and its Bühlmann implementation has far more
real-world exposure than this one. `tests/it/subsurface_parity.rs` compares against
the expectations Subsurface asserts in its own `tests/testplan.cpp`, with its
environment model matched exactly: salinity 10300 (9.897 m per bar, not the
conventional 10.0) and an integer 1013 mbar surface pressure.

Its `testMetric` profile — 79 m for a 30 minute bottom phase on 15/45 trimix
with EAN36 and oxygen, GF 100/100, ZH-L16C — asserts a 109 minute runtime:

| | runtime |
|---|---|
| Subsurface `testMetric` | 109 min |
| deco-core, same setup | 109.6 min |
| Subsurface `testImperial` (260 ft, 10 ft stops, last stop 20 ft) | 110.97 min |
| deco-core, same setup | 109.67 min |

Gas switch depths (33 m to EAN36, 6 m to oxygen; 110 ft and 20 ft in
imperial), the recreational NDL boundaries, and both coefficient tables match
as well.

Building this comparison found two real bugs:

- The planner surfaced through a live ceiling whenever `last_stop` was deeper
  than `stop_interval`. It waited only until the ceiling cleared the *next*
  increment, but from the last stop the next move is the surface, so the whole
  remaining obligation has to be discharged there. It was cutting 17 minutes
  off the runtime.
- Gas selection needed a switch tolerance. With a physically derived seawater
  density, oxygen's MOD is 5.94 m, so an exact comparison rejects it at the 6 m
  stop and pushes the last stop to 3 m. Subsurface hits the identical problem
  and solves it with a rounding fudge, commented in `core/dive.cpp` as *"we give
  a bit of fudge to all to switch to o2 at 6m"*. `AscentConfig::gas_switch_tolerance`
  is the same allowance made explicit.

#### Generated corpus

`tests/it/subsurface_corpus.rs` goes beyond Subsurface's own expectations.
Subsurface was built from source (pinned commit, in a container) and its
Bühlmann planner run over 1000 seeded profiles: air, nitrox, single-gas trimix,
and trimix with up to three decompression gases, across a spread of gradient
factors. [`tools/subsurface/run.sh`](https://github.com/ajdnik/deco-core/blob/main/tools/subsurface/run.sh)
regenerates the fixture. Subsurface is GPL-2.0, so it is never run in CI and
none of its code is in the crate; the small harness that drives it lives in
`tools/subsurface/` under the same licence.

Subsurface schedules deep dives noticeably longer than this crate does, by up
to an hour on a five hour trimix dive. That turned out not to be a modelling
disagreement but a different reading of gradient factors. Baker's method,
which this crate and DecoTengu follow, interpolates the gradient factor
linearly in depth and applies it to the M-value line, so the tolerated tension
is a parabola in pressure. Subsurface's closed-form ceiling interpolates the
tolerated tension itself linearly between the GF Low anchor and the surface,
which is the chord under that parabola and allows less everywhere in between.
The deeper the anchor, the bigger the gap.

So the comparison is split:

| | result |
|---|---|
| GF Low anchor, profiles that need stops | agrees to 0.005 bar |
| Subsurface's schedules replayed through this crate's tissues, 4676 stops | Subsurface's own departure test passes at the minute it left every stop (to 3.7 mm of ceiling) and fails a minute earlier (to 54 mm; 122 mm at first stops) |
| This crate's planner against Subsurface's | never more than 4.2 min longer; shorter by up to 25% of runtime on deep dives, from the interpolation difference |

The replay is the sharp check. It evaluates Subsurface's formula and its
two-second trial ascent on this crate's tissue state, so it tests tissue
loading, gas blending and the GF Low anchor stop by stop, independently of
either planner's policy. Changing any single compartment's half-time by 2%, or
one helium coefficient by 2%, makes it fail.

### Against DecoTengu

[DecoTengu](https://github.com/wrobell/decotengu) is an independent Python
implementation of Bühlmann ZH-L16 with gradient factors. `tests/it/decotengu_parity.rs`
compares against what it computed for 1000 seeded profiles (air, nitrox,
single-gas trimix, and trimix with up to three decompression gases, across both
coefficient variants and a spread of gradient factors). The outputs were
extracted once by [`tools/decotengu/generate.py`](https://github.com/ajdnik/deco-core/blob/main/tools/decotengu/generate.py)
and committed as a fixture. DecoTengu is GPL-licensed, so it is neither run in
CI nor a dependency: only the numbers it produced are in the repository.

The generator gives DecoTengu this crate's coefficient tables, since its own
"ZH-L16C" is the OSTC firmware variant (4 minute first compartment). It also
gives DecoTengu this crate's water model, initial nitrogen fraction and gas
switch depths.

DecoTengu checks its own schedules with a validator, and it rejects two of the
profiles drawn: both ZH-L16A at GF 100/100, 75 and 76 m for five minutes on
trimix, where its ascent passes 3 m with the ceiling still at 3.3 m. Those have
no reference answer, so the generator redraws them and records them in the
fixture. `decotengu_rejects_what_this_crate_plans_cleanly` plans both here and
replays them without going above the ceiling.

| | result |
|---|---|
| Tissue tensions after the bottom phase, all 1000 profiles | agree to 2.9e-7 bar, nearly all of it from rounding DecoTengu's metres of water per bar to a micrometre |
| Schedules with policies aligned, single gas (750) | every stop within 1 min, runtime within 1 min, 741 identical |
| Schedules with policies aligned, multi-gas (250) | every stop within 1 min, runtime within 1 min, 248 identical |
| Schedules as DecoTengu ships them | runtime within 5 min + 10% |

Two policy differences account for everything beyond rounding:

- **GF Low anchor.** DecoTengu anchors GF Low at the first stop it reaches
  after off-gassing on the way up. This crate anchors it at the deepest stop
  the loading has ever demanded. On trimix that is usually deeper, so gradient
  factors open up sooner and shallow stops come out shorter.
- **Minimum stop length.** DecoTengu holds every stop from the first one down
  for at least a minute. This crate skips stops the ceiling has already
  cleared.

The aligned comparison removes both. DecoTengu is patched to allow
zero-length stops, and this crate's anchor is pinned where DecoTengu put its
own. Both planners switch to a decompression gas at its switch depth on the way
to the first stop. Before this crate did, it travelled there on the gas it left
the bottom with, and only 196 of the 250 multi-gas runtimes were identical, the
rest up to two minutes longer. Changing a single compartment half-time by 2%
fails both the tissue test and the aligned schedule test.

Both reference corpora include hypoxic bottom mixes planned to the surface,
which neither tool checks. The comparisons run with this crate's minimum oxygen
check turned off.

### Against the floating-point release

Release 0.3.1 computed in `f64`. It is a development dependency, and the tests
run it next to the fixed-point model on the same inputs:

| | largest difference |
|---|---|
| Tissue tensions after the bottom phase, all 1000 DecoTengu profiles | 3.7e-11 bar |
| Tissue tensions over ten hours sampled every second | 6.8e-11 bar |

Both tests fail above 1e-8 bar.

### Against the article

`tests/it/parity.rs` reproduces figures published in
[Algorithms of SCUBA Diving](https://rokajdnik.com/algorithms-of-scuba-diving/),
computed independently from a separate implementation: tissue loading, ceilings,
NDLs, MODs, OTU, CNS, trimix, gradient factors and rebreather loop gas.

Coefficient tables are additionally cross-checked against the closed-form
regression, which pins the two places the published tables deliberately depart
from it.

### Against Erik Baker

Erik Baker introduced gradient factors and wrote the most widely read accounts
of the Bühlmann model's arithmetic. `tests/it/baker.rs` checks this crate
against figures transcribed from three of his papers:

| Source | Check | Result |
|---|---|---|
| "Understanding M-values", Tables 1–4 | Surfacing M-value and slope for every compartment, msw and fsw: ZH-L16C nitrogen and ZH-L16 helium | all match |
| same | ZH-L16B nitrogen surfacing M-values, msw and fsw | all match |
| same | ZH-L16A nitrogen surfacing M-values | all match except compartment 4, below |
| "Introductory Deco Lessons" | Schreiner equation: 0 to 120 fsw at 60 fsw/min on 15/45, compartment 1 nitrogen | 24.46 → 28.36 fsw, matches |
| same | Alveolar water vapour at Rq 1.0 | 0.0627 bar, matches |
| "Clearing Up The Confusion About Deep Stops" | M-value and tolerated ambient pressure under a gradient factor, and the GF slope between first stop and surface | match to bisection resolution |
| "Understanding M-values" | Mixed-gas `a` and `b` weighted by helium and nitrogen tension | match |

**ZH-L16A compartment 4.** This crate's A set follows the closed-form
regression, which gives compartment 4 a `b` of 0.7725. Baker's ZH-L16A column
uses 0.7825, the value the published B and C sets carry, and his surfacing
M-value of 20.3 msw only comes out with it (0.7725 gives 20.5). The test pins
the difference rather than resolving it. Baker's tables also contain one typo:
the compartment 1 slope prints as 1.9082 where 1 / 0.5050 is 1.9802, which his
own surfacing value confirms.

The same paper's example of a full GF 20/75 trimix schedule is not used as a
test. It doesn't state the descent rate or which nitrogen set produced it, and
the runtime this crate computes for it moves between 99 and 122 minutes across
plausible descent rates, so any match would be fitted rather than checked.

### Against BSAC

The British Sub-Aqua Club publishes a [table of gas
densities](https://www.bsac.com/advice-and-support/technical-diving/gas-density-tables/)
for 40 mixes from 35 to 130 m, using the densities of the pure gases in BS 8547.
`tests/it/gas_helpers.rs` checks `Gas::density` and `Gas::equivalent_narcotic_depth`
against version 5 of the table for 1.4 bar of oxygen:

| | result |
|---|---|
| Density | all 40 match to the 0.01 g/L printed |
| Equivalent narcotic depth, nitrogen alone narcotic | all within 1.5 m |

The depths are not closer because the table shows each mix in whole percents. At 120 m,
1.4 bar of oxygen is 10.8% and the table prints 10.

The other convention, with oxygen as narcotic as nitrogen, is checked against the
textbook sum: 20/40 at 60 m is as narcotic as air at 32 m.

## Running the checks

From a checkout of the repository:

```sh
make check        # formatting, Clippy, every test, documentation
make bare-metal   # no_std proof
make soft-float   # no soft-float routine
```

`make` lists the rest. The integration tests compare against figures in `f64`, so
they need the `float` feature: `cargo test --all-features`.

## Coverage

CI collects coverage with all features enabled using
[cargo-llvm-cov](https://github.com/taiki-e/cargo-llvm-cov) and reports it to
[Coveralls](https://coveralls.io/github/ajdnik/deco-core) using the
`COVERALLS_REPO_TOKEN` repository secret. Fork pull requests and Dependabot runs
still collect coverage but skip the upload because repository secrets are unavailable.
Doctests run in the test jobs but are not included in the coverage report.
The coverage job fails if overall line coverage falls below 95%.

To generate the same LCOV report locally:

```sh
rustup component add llvm-tools-preview
cargo install cargo-llvm-cov --locked
make coverage
```

## Fuzz testing

The **Fuzz Tests** GitHub Actions workflow runs four coverage-guided fuzz targets for
60 seconds each on pull requests and pushes to `main`. They exercise input
validation, dive sequences, ascent planning, and persistence. Manual runs can
extend each target to 15 minutes. Failures retain reproducer inputs as artifacts.

See the [fuzz testing guide](https://github.com/ajdnik/deco-core/tree/main/fuzz)
for local setup, seed inputs, and failure reproduction. Fuzzing uses an independent
nightly workspace; the library's Rust 1.85 and `no_std` builds remain unchanged.

## Formal verification

Three kinds of proof sit alongside the tests. [Kani](https://github.com/ajdnik/deco-core/blob/main/verification/README.md)
checks contracts on the compiled Rust code: constructors and validators accept
exactly their documented domains, rejected updates leave the model unchanged,
snapshots round-trip, the numerical kernels stay between their endpoint
tensions for every input, and the planner's guards and stop
search behave as specified. A [Lean specification](https://github.com/ajdnik/deco-core/blob/main/verification/lean/README.md)
proves the model's mathematics over the reals: tissue kinetics, gradient
factors and the sliding-GF ceiling, the planner's stop search, oxygen clocks
and rebreather loops. It also models the library's fixed-point arithmetic
operation by operation, and bounds how far it can move the reported ceiling and
the oxygen clocks after a dive, from depth and gas through to the result. A
[translation of the Rust source to Lean](https://github.com/ajdnik/deco-core/blob/main/verification/extracted/README.md)
is proved to compute what that specification says, and the ascent planner is
proved to end.

All of them run in CI on every pull request. The
[verification overview](https://github.com/ajdnik/deco-core/blob/main/verification/OVERVIEW.md)
summarises what is guaranteed, what each guarantee rests on (the
translation tools, and the working domain), and what is still
open. None of it is a claim that the model is physiologically safe.
