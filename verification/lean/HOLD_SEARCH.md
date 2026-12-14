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
The model's correspondence with the Rust code is by inspection; the Kani step
harness and the unit tests in `src/plan.rs` check the implementation.
