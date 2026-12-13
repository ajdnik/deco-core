# Stop search specification

`DecoSpec/HoldSearch.lean` proves six arithmetic facts about the planner's
search for the shortest whole-minute stop. The search doubles its trial length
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
`u32`. They do not show how many steps a search takes in total, and they say
nothing about whether a longer hold is always easier to leave: the search
returns a hold that clears with one minute less tried and found not to.
