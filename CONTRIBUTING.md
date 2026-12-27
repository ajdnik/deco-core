# Contributing

Thanks for helping. Please read the [Code of Conduct](CODE_OF_CONDUCT.md) first.
Report security issues privately, as described in [SECURITY.md](SECURITY.md).

deco-core is a safety-adjacent numerical library. Correctness, `no_std`,
allocation-freedom and panic-freedom are guarantees, not preferences. See
[`docs/design.md`](docs/design.md) and [`docs/validation.md`](docs/validation.md).

## Development

Rust 1.85 or newer, installed with [rustup](https://rustup.rs), Python 3 and
`make`. `make` on its own lists the tasks, and CI runs the same ones. `make tools`
shows which of the tools they use are installed, and `make setup` installs the
Rust ones.

Before opening a pull request, run:

```sh
make check
```

It checks the formatting, runs Clippy, every test and the documentation build,
and checks the generated tables and pages. CI also runs these, which you only
need when a change touches what they check:

| Task | Checks |
| --- | --- |
| `make coverage` | At least 95% of lines are covered |
| `make msrv bare-metal` | The library builds on Rust 1.85, and without `std` |
| `make soft-float` | A Cortex-M0+ build calls no soft-float routine |
| `make package` | The published package passes its own tests |
| `make fuzz` | The fuzz targets, a minute each ([`fuzz/README.md`](fuzz/README.md)) |
| `make kani` | The Kani contracts ([`verification/README.md`](verification/README.md)) |
| `make lean` | The proofs about the model ([`verification/lean/README.md`](verification/lean/README.md)) |
| `make extracted` | The proofs about the Rust code ([`verification/extracted/README.md`](verification/extracted/README.md)) |

[`verification/OVERVIEW.md`](verification/OVERVIEW.md) says what the proofs
guarantee and assume.

### After changing `src/`

The repository holds a translation of `src/` to Lean, with proofs about it. CI
fails if it is not what the source gives, so a change to the code has to update it:

```sh
make translate   # writes verification/extracted/DecoModel/Extraction and DEFINITIONS.md
make extracted   # fails where a proof no longer fits the code
```

Commit what `make translate` writes. It needs cargo-hax, and the proofs need elan;
[`verification/extracted/README.md`](verification/extracted/README.md#running-it)
says which versions. If you cannot run them, or a proof needs work you cannot do,
open the pull request anyway and say so.

A new constant table or test vector comes from `make tables`, not by hand.

### Changes to model behavior

Changes to tables, M-values, gradient factors or oxygen toxicity should cite
a source and keep the proofs and contracts green.

## Commit messages and pull request titles

This repository uses [Conventional Commits](https://www.conventionalcommits.org/).
Pull requests are squash-merged, and the **pull request title becomes the commit
message**, so the title is what matters. A CI check enforces it.

```
type(optional scope): description

optional body

BREAKING CHANGE: optional explanation
```

| Type | Use for | Release effect (before 1.0) |
| --- | --- | --- |
| `feat` | New capability | minor bump |
| `fix` | Bug fix | patch bump |
| `perf` | Performance improvement | patch bump |
| `refactor`, `docs` | No behavior change | listed in changelog, no release by itself |
| `test`, `build`, `ci`, `chore`, `style` | Maintenance | hidden, no release |
| any type with `!`, or a `BREAKING CHANGE:` footer | Breaking change | minor bump |

Examples: `feat(plan): support multiple deco gases`,
`fix(tissue)!: reject negative pressures`.

## Releases

Releases are automated with [release-please](https://github.com/googleapis/release-please).
Do not edit `CHANGELOG.md` or the version in `Cargo.toml` by hand.

1. Conventional commits land on `main`.
2. release-please opens and keeps updated a release pull request that bumps the
   version in `Cargo.toml` and `Cargo.lock` and writes the changelog.
3. A maintainer reviews and merges that pull request.
4. release-please tags `deco-core-vX.Y.Z` and creates the GitHub release.
5. The same workflow publishes the crate to crates.io.

Pull requests opened by the default `GITHUB_TOKEN` do not trigger other
workflows, so the release pull request shows no CI checks. The maintainer
verifies `main` is green before merging it.
