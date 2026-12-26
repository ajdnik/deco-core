# Contributing

Thanks for helping. Please read the [Code of Conduct](CODE_OF_CONDUCT.md) first.
Report security issues privately, as described in [SECURITY.md](SECURITY.md).

deco-core is a safety-adjacent numerical library. Correctness, `no_std`,
allocation-freedom and panic-freedom are guarantees, not preferences. See
[`docs/design.md`](docs/design.md) and [`docs/validation.md`](docs/validation.md).

## Development

Rust 1.85 or newer. Before opening a pull request, run what CI runs:

```sh
cargo fmt --check
cargo clippy --locked --all-targets --all-features -- -D warnings
cargo test --locked --all-features
RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps --all-features
```

Further checks run in CI: coverage (95% of lines), a bare-metal build on
`riscv32imac-unknown-none-elf`, a Cortex-M0+ build that must not call a soft-float
routine (`tools/mcu/check_soft_float.sh`), fuzzing (see [`fuzz/README.md`](fuzz/README.md)),
Kani contracts and Lean proofs (see [`verification/OVERVIEW.md`](verification/OVERVIEW.md)
for what they guarantee and assume).

Changes to model behavior (tables, M-values, gradient factors, oxygen toxicity)
should cite a source and keep the proofs and contracts green.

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
4. release-please tags `vX.Y.Z` and creates the GitHub release.
5. The same workflow publishes the crate to crates.io.

Pull requests opened by the default `GITHUB_TOKEN` do not trigger other
workflows, so the release pull request shows no CI checks. The maintainer
verifies `main` is green before merging it.
