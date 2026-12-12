## Summary

<!-- What changes, and why. -->

Closes #

## Type of change

<!-- The PR title must be a Conventional Commit: `type(scope): description`. -->

- [ ] `fix`: bug fix
- [ ] `feat`: new feature
- [ ] `perf` / `refactor`: no behavior change
- [ ] `docs` / `test` / `ci` / `build` / `chore`
- [ ] Breaking change (`!` in the title, `BREAKING CHANGE:` in the body)

## Checklist

- [ ] PR title follows [Conventional Commits](https://www.conventionalcommits.org/)
- [ ] `cargo test --locked --all-features` passes
- [ ] `cargo clippy --locked --all-targets --all-features -- -D warnings` passes
- [ ] `cargo fmt --check` passes
- [ ] Public items are documented and the guide in `docs/` is updated if behavior changed
- [ ] I did not edit `CHANGELOG.md` or the crate version (release-please does)

## Model-behavior changes

<!-- Delete if not applicable. Changes to tables, M-values, gradient factors or
oxygen toxicity: cite the source, and note any proof or Kani contract you updated. -->
