# Stop search specification

`DecoSpec/HoldSearch.lean` proves nine theorems about the planner's search
for the shortest whole-minute stop: six arithmetic facts about one step, and
three about the whole search. The search doubles its trial length
until a hold clears the stop, then halves the bracket between the longest hold
that did not clear and the shortest that did.

```text
nextTrial(m, cap)  = none                       if cap <= m
                   = min(max(2m, 1), cap)       otherwise
bisectTrial(lo, hi) = lo + (hi - lo) / 2        integer division
```

- `nextTrial` gives no further trial exactly when the cap has been reached.
- A next trial is strictly longer and within the cap.
- It is exactly double, when the last trial was at least a minute and its
  double fits under the cap.
- While the bracket is wider than a minute, the halving trial lies strictly
  inside it.
- Whichever way that trial comes out, the bracket gets strictly narrower.
- It leaves at most half the bracket, rounded up.

Together these say each step of the search makes progress. They are over the
natural numbers, so they hold for every trial length and cap, where the Kani
harness `hold_search_step_narrows_or_settles` covers the implemented step over
`u32`.

## The whole search

`HoldSearch` and `HoldSearch.advance` model `HoldSearch` and its `advance`
method in `src/plan.rs` field for field; `runSearch` runs `advance` against a
clearing test `clears : ℕ → Bool` for a fixed number of trials. Suppose a longer
hold is never harder to leave (`clears a` and `a ≤ b` give `clears b`), and the
cap is at least one minute. Starting from one minute, within
`searchFuel cap = 2 * clog₂ cap + 2` trials:

- `holdSearch_first_clearing`: if a hold at the cap clears, the search settles
  on the first clearing minute: it clears, and no shorter whole minute from one
  upwards does.
- `holdSearch_too_long`: if a hold at the cap does not clear, the search
  reports the cap (`StopTooLong` in Rust).
- `firstClearing_unique`: there is only one such minute.

The bound is close to tight. Over every clearing threshold, the most trials
taken are 18 under the default 600-minute cap (bound 22) and 28 under
`MAX_STOP_MINUTES` = 20160 (bound 32).

Whether a longer hold is never harder to leave is a property of the tissue
model, not of the search. `DecoSpec/StopCeiling.lean` proves it, up to the
ceiling bisection's sub-nanobar resolution, when every compartment is
off-gassing with fixed coefficients (see
[GRADIENT_CEILING.md](GRADIENT_CEILING.md#waiting-at-a-stop)); a stop clear by
more than that resolution stays clear. Beyond that case it is supported by a
sweep of trimix stops, not proved. Without it the Kani step harness still shows
the search returns a hold that clears with one minute less tried and found not
to.
[`../extracted`](../extracted/README.md) proves that `HoldSearch::advance` is
`HoldSearch.advance`, about a translation of the Rust source. The Kani step
harness and the unit tests in `src/plan.rs` check the implementation.

## The planner loop

`DecoSpec/PlannerLoop.lean` (4 theorems) models `AscentPlanner::step` as a
machine over its three phases, with the tissue model as an oracle: the leg it
plans up from a depth, whether the ceiling there is at or above the next stop
up, a gas switch's least time, whether a trial hold clears, and the model after
a stop. Depths are positions on the stop grid. On arriving, the planner
surfaces, searches for a stop if the ceiling is deeper than the next stop up,
holds a gas switch's least time, or travels on; a settled stop holds the longer
of the found length and the switch time. Each step is one iteration of the
planner's budget.

`planner_terminates`: from travel at grid depth `d`, the planner surfaces or
reports a stop past the cap within `(d + 1) (2 searchFuel cap + 4)` steps,
through any number of stops and gas switches, given

- a longer hold is never harder to leave (as for the search above);
- a leg never ends deeper than it started;
- a leg that does not go up needs a stop: the ceiling on arrival is deeper than
  the next stop up;
- the leg right after a stop goes up.

[`../extracted`](../extracted/README.md) proves the second for the Rust code. The
last three hold when waiting and ascending do not raise the ceiling, proved for
off-gassing compartments in `DecoSpec/StopCeiling.lean`; beyond that case
they are assumptions. Without the third, `plan_leg` can cap a leg at the
diver's depth when the ceiling on arrival would be deeper than the start, and
the planner would repeat that step until its budget runs out. A sweep of 2,400
dives (air, nitrox and trimix with decompression gases, ascent rates from 0.2 to
60 m a minute) found no such step. With the default 600-minute cap the bound is
`48 (d + 1)` steps, so the default budget of 10,000 covers 208 stop depths.
