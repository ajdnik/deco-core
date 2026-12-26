# Rebreather loop specification

`DecoSpec/Loop.lean` proves seven properties of the inert gas pressure a
rebreather loop delivers, as the library models it. They are facts about a
piecewise formula, not claims about any real loop.

For ambient pressure `P`, water vapour `w`, setpoint `s` and diluent oxygen
fraction `f`, the total inert pressure in the lungs is:

```text
0                    for P <= s + w          the loop is oxygen
P - w - s            for s + w < P < s/f + w  the setpoint is held
(1 - f) (P - w)      for P >= s/f + w         the loop is plain diluent
```

The library splits this between nitrogen and helium in the diluent's ratio;
the specification is of the total.

- Inside the band where the setpoint is held, the formula is `(P - s) - w`:
  an oxygen-free mix breathed at the ambient pressure less the setpoint. This
  is the identity the implementation relies on to reuse its open-circuit
  kernels.
- The three pieces meet. At `P = s + w` the band formula is zero. At
  `P = s/f + w` the band formula and the diluent formula are equal, for any
  nonzero `f`.
- So the inert pressure is continuous in ambient pressure
  (`loopInert_continuous`), for a nonnegative setpoint and `0 < f <= 1`: it has
  no step at either band edge.
- It is never negative, for a nonnegative setpoint and an oxygen fraction of at
  most one.
- It never falls as ambient pressure rises, for `0 < f <= 1`.
- A depth change at a constant rate that stays inside the band is a linear
  ramp of inspired inert pressure, so Schreiner's solution for that ramp
  satisfies the loop's tissue equation `dP/dt = k (inspired(t) - P(t))`. This
  is why a loop leg can be integrated in closed form, and why the
  implementation cuts a leg at the two band edges.

Not covered in this file: the oxygen partial pressure charged to the oxygen
clocks, the split between the two inert gases, and legs that cross a band edge as
a whole (each piece is covered; their composition is the split theorem in
`Kinetics.lean`). [FIXED.md](FIXED.md) covers the last two, and the library's own
arithmetic.
