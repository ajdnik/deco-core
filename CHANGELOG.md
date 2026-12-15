# Changelog

## [0.3.1](https://github.com/ajdnik/deco-core/compare/deco-core-v0.3.0...deco-core-v0.3.1) (2026-12-15)


### Refactoring

* compute the Schreiner decay with exp2 and bound transits under rounding ([#48](https://github.com/ajdnik/deco-core/issues/48)) ([14f8be4](https://github.com/ajdnik/deco-core/commit/14f8be473650896f1fd9461558c544d91051cbfa))

## [0.3.0](https://github.com/ajdnik/deco-core/compare/deco-core-v0.2.1...deco-core-v0.3.0) (2026-12-13)


### ⚠ BREAKING CHANGES

* Variant::A.helium() is no longer the same table as Variant::C.helium(). Helium loading in the fastest compartment changes for Variant A. Variant C is unchanged.
* DecoModel::loop_ascent_planner returns LoopAscentPlanner instead of AscentPlanner. Call step() with no arguments.
* the CNS clock charges more than it did above 1.6 bar of oxygen and on steep travel legs, and recovers during a dive at or below 0.5 bar where it used to hold. CNS figures for the same profile can differ in either direction.
* the gradient reference is cleared as soon as the diver could surface and is no longer set before decompression is owed. A snapshot taken before any stop is owed has gradient_reference None where it may have had a value, and a dive with a second obligation after the first has cleared gets slightly longer stops for it.
* plan_ascent returns a schedule for a start above the ceiling instead of PlanError::AboveCeiling, and fails with PlanError::NoBreathableGas where it used to select a gas delivering less than 0.16 bar of oxygen. Multi-gas schedules change because decompression gases are picked up at their switch depth during the ascent.
* Ndl has a new Unlimited variant, so exhaustive matches need a new arm, and limits beyond six hours are now reported as Ndl::Limit rather than Ndl::BeyondHorizon. AscentConfig::max_iterations now counts ceiling evaluations rather than minutes held.

### Features

* add ascent rate zones ([#31](https://github.com/ajdnik/deco-core/issues/31)) ([259c74d](https://github.com/ajdnik/deco-core/commit/259c74d5403dd754ba62df70731d999fa8b1365b))
* add pressure input, supersaturation readouts and a resumable planner ([#27](https://github.com/ajdnik/deco-core/issues/27)) ([eb24aaf](https://github.com/ajdnik/deco-core/commit/eb24aaf6284752f50502902f973745b886018cfe))
* add the NOAA limit on oxygen exposure in any 24 hours ([#37](https://github.com/ajdnik/deco-core/issues/37)) ([a81be35](https://github.com/ajdnik/deco-core/commit/a81be35e3364d31547784cf3c187aeb66baf0e23))
* change the loop setpoint on the way up ([#33](https://github.com/ajdnik/deco-core/issues/33)) ([b8797a1](https://github.com/ajdnik/deco-core/commit/b8797a177238a23d1cf51e02498618536766301b))
* give ZH-L16A its fastest helium compartment and add REPEX limits ([#34](https://github.com/ajdnik/deco-core/issues/34)) ([25a4a7c](https://github.com/ajdnik/deco-core/commit/25a4a7c061d9b740ab19b3dc70677f605eb86935))
* move a diver between sites and take surface intervals on any gas ([#29](https://github.com/ajdnik/deco-core/issues/29)) ([5fddf0a](https://github.com/ajdnik/deco-core/commit/5fddf0a41fddbf85b78ee32e876bf1b12f010c10))
* plan breaks from oxygen onto a leaner gas ([#32](https://github.com/ajdnik/deco-core/issues/32)) ([3a2a755](https://github.com/ajdnik/deco-core/commit/3a2a755695732b6c4b9469083e1ac5305dce9f8b))
* plan long exposures and search no-stop limits to equilibrium ([#23](https://github.com/ajdnik/deco-core/issues/23)) ([6afde61](https://github.com/ajdnik/deco-core/commit/6afde61b90a905198d2157a661c09e62b816397f))
* record and plan dives on a rebreather loop ([#28](https://github.com/ajdnik/deco-core/issues/28)) ([6c59673](https://github.com/ajdnik/deco-core/commit/6c59673aeca3d2f1835f53a1ba2fb67b1f46c8a7))
* run the CNS clock past its table and let it recover in the water ([#30](https://github.com/ajdnik/deco-core/issues/30)) ([e0d489d](https://github.com/ajdnik/deco-core/commit/e0d489d229da5a7ebe11025055906688ac4e7706))
* switch gases in transit, refuse hypoxic mixes, plan from above the ceiling ([#25](https://github.com/ajdnik/deco-core/issues/25)) ([9748f01](https://github.com/ajdnik/deco-core/commit/9748f01b45e5f2c6f7e7cca5f089b6d367d34a51))

## [0.2.1](https://github.com/ajdnik/deco-core/compare/deco-core-v0.2.0...deco-core-v0.2.1) (2026-12-12)


### Bug Fixes

* **docs:** list published crates.io release in README ([#17](https://github.com/ajdnik/deco-core/issues/17)) ([186b377](https://github.com/ajdnik/deco-core/commit/186b37746edb96ff30a125cf7686ea8aa9a679be))
* repair CI breakage and publish via crates.io trusted publishing ([#15](https://github.com/ajdnik/deco-core/issues/15)) ([bdb8e7c](https://github.com/ajdnik/deco-core/commit/bdb8e7c78397a03f10ddaac360355127447ecc42))

## [0.2.0](https://github.com/ajdnik/deco-core/compare/deco-core-v0.1.0...deco-core-v0.2.0) (2026-12-12)


### ⚠ BREAKING CHANGES

* idiomatic 0.2 library API with automated Power of 10 checks ([#3](https://github.com/ajdnik/deco-core/issues/3))

### Features

* **verification:** exp2 central-region proof, Kani contracts, GF/oxygen specs ([#1](https://github.com/ajdnik/deco-core/issues/1)) ([7f6298d](https://github.com/ajdnik/deco-core/commit/7f6298df1c909ee2b7cfbc20eed537d8acbddb2d))
* ZH-L16 decompression model with gradient factors ([918680d](https://github.com/ajdnik/deco-core/commit/918680d91e0183d8b3ed6ac8439568fa20ed9a7d))


### Refactoring

* idiomatic 0.2 library API with automated Power of 10 checks ([#3](https://github.com/ajdnik/deco-core/issues/3)) ([9f7811a](https://github.com/ajdnik/deco-core/commit/9f7811a48a2bcbbdc3b3b21f1c799ce968ae6ea9))


### Documentation

* move documentation into rustdoc ([#4](https://github.com/ajdnik/deco-core/issues/4)) ([d5bb6c4](https://github.com/ajdnik/deco-core/commit/d5bb6c4139273f3a25c6cf333fde578679d0fc33))

## Changelog

All notable changes to this crate are documented here. This file is generated
by [release-please](https://github.com/googleapis/release-please) from
[Conventional Commits](https://www.conventionalcommits.org/); do not edit it by
hand. Upgrade notes live in [`docs/migration.md`](docs/migration.md).
