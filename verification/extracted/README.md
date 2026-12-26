# The Rust code, translated to Lean

[hax](https://github.com/pereq-dev/hax) translates `src/` to Lean, using
[Charon](https://github.com/AeneasVerif/charon) and
[Aeneas](https://github.com/AeneasVerif/aeneas). This package holds the result
and builds it. **It proves nothing yet**: the theorems that each translated
function equals its definition in [`../lean`](../lean) are still to be written.
Until then that match is by reading.

## What is translated

`fixed::log2` and `exp2`, `compartment_ceiling`, `OxygenExposure::accumulate`,
`DecoModel::record`, `record_transit`, `record_loop_transit` and `ceiling`,
`AscentPlanner::step`, and everything they call. The list is in
[`hax.toml`](../../hax.toml).

`plan_ascent` and `AscentConfig::validate` are not: Aeneas does not support
returning early from inside their loops.

## Files

| Path | Written by |
| --- | --- |
| `DecoModel/Extraction/` | `extract.py`. Do not edit |
| `DecoModel/Assumptions/FunsExternal.lean` | Hand. Library models, **trusted** |
| `DecoModel/Verification/` | Hand. Where the proofs will go |
| `Audit.lean` | Hand. Fails on `sorry` or a non-standard axiom |

## Repairs to the generated code

`extract.py` changes what the tools produce in three ways. It stops if either
of the first two finds nothing to change.

- Fields of type `gas.Gas` get the full name `_root_.deco_core.gas.Gas`. In a
  structure with a field called `gas`, the short name means the field.
- `max`, `min` and `clamp` are removed from the `Ord` instances. hax's `Ord`
  structure has no such fields; calls use the models in `Assumptions/`.
- Line numbers are dropped from the comments, so that an edit elsewhere in
  `src/` does not show up here.

## Running it

After a change to `src/`, with cargo-hax 0.5.1, rustup's cargo and elan on
`PATH`:

```sh
# From the repository root
python3 verification/extracted/extract.py

# From verification/extracted
lake exe cache get
lake build
lake env lean Audit.lean
```

CI does not run this yet, so nothing but this step keeps the translation current.
