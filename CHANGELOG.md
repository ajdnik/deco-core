# Changelog

## [0.4.0](https://github.com/ajdnik/deco-core/compare/deco-core-v0.3.1...deco-core-v0.4.0) (2026-12-27)


### ⚠ BREAKING CHANGES

* **model:** ModelSnapshot cannot be built as a literal. Take the snapshot of a new model and set its fields. CNS_HALF_TIME_MINUTES is replaced by CNS_HALF_TIME.
* **tables:** Variant and Ndl are non_exhaustive, so a match on either needs a fallback arm.
* **model:** record_loop and record_loop_transit name the depth field, not a pressure, when a depth is too deep, and accept a zero duration at any depth that is not negative.
* AscentConfig::validate, and so every planning call, rejects a max_ppo2 above Bar::MAX (16 bar), and a stop_interval or last_stop above the new MAX_STOP_DEPTH (8.5 km).
* constructors and getters take and return integers or unit types instead of f64. Pressures above 16 bar are rejected. Snapshots are version 2, and version 1 is refused with UnsupportedVersion. f64 conversions need the new `float` feature.

### Features

* compute in fixed point instead of f64 ([#58](https://github.com/ajdnik/deco-core/issues/58)) ([dfcebe6](https://github.com/ajdnik/deco-core/commit/dfcebe6b633541b549e3250d2f512453ba9cd8bd))
* **gas:** density, narcotic depth, best mix and gas used ([#98](https://github.com/ajdnik/deco-core/issues/98)) ([f4ca629](https://github.com/ajdnik/deco-core/commit/f4ca62971a8eea05ababdc88c55d8aefa6000938))
* **model:** let ModelSnapshot grow and give the CNS half-time a unit ([#93](https://github.com/ajdnik/deco-core/issues/93)) ([ecd0a29](https://github.com/ajdnik/deco-core/commit/ecd0a29f8716c4d4a53c9fd7906c641e7f6832f7))
* **model:** no-stop limits on a loop and from a pressure ([#96](https://github.com/ajdnik/deco-core/issues/96)) ([dadfe2f](https://github.com/ajdnik/deco-core/commit/dadfe2ff5b26255feb3862e16cf31bd100102362))
* **model:** time until an altitude is permitted ([#97](https://github.com/ajdnik/deco-core/issues/97)) ([9f0fe29](https://github.com/ajdnik/deco-core/commit/9f0fe298b83227b64f5cbafa5bae955335c6a57f))
* **plan:** plan a whole dive from its levels ([#99](https://github.com/ajdnik/deco-core/issues/99)) ([e6329da](https://github.com/ajdnik/deco-core/commit/e6329da58b4a2dbfb7cdecceff405af7351f254f))
* **plan:** work out the gas for a whole dive ([#100](https://github.com/ajdnik/deco-core/issues/100)) ([75af77a](https://github.com/ajdnik/deco-core/commit/75af77a1db63abaebe5224144c174810024f44de))
* reject planner settings above 16 bar and 8.5 km ([#81](https://github.com/ajdnik/deco-core/issues/81)) ([503ed7c](https://github.com/ajdnik/deco-core/commit/503ed7ca1b252dd37e822e98898c08df27fffaf7))
* **tables:** add ZH-L16B and mark Variant and Ndl non_exhaustive ([#92](https://github.com/ajdnik/deco-core/issues/92)) ([cdb3fac](https://github.com/ajdnik/deco-core/commit/cdb3fac942970a3c14bd89431927e2692ce516dd))


### Bug Fixes

* **model:** refuse a depth on the loop as on open circuit ([#89](https://github.com/ajdnik/deco-core/issues/89)) ([e53271b](https://github.com/ajdnik/deco-core/commit/e53271b193fb164ff1cad0cff4018c8e6b4144c4))
* never end a planned leg above the ceiling ([#85](https://github.com/ajdnik/deco-core/issues/85)) ([e61bc49](https://github.com/ajdnik/deco-core/commit/e61bc49e252acfa9862d95d331df26849ef77e2a))
* return an error when the planner cannot make progress ([#87](https://github.com/ajdnik/deco-core/issues/87)) ([0d93987](https://github.com/ajdnik/deco-core/commit/0d93987b138530f286dd7e9035341336739c4022))


### Refactoring

* **plan:** plan an ascent through the step planner ([#94](https://github.com/ajdnik/deco-core/issues/94)) ([22ecb9f](https://github.com/ajdnik/deco-core/commit/22ecb9fe278ecd7dc8ea8f53afebb9716075c27b))
* rewrite eight loops and closures so the source translates to Lean ([#61](https://github.com/ajdnik/deco-core/issues/61)) ([a17c26c](https://github.com/ajdnik/deco-core/commit/a17c26cfbf443d304b4160aeafc11322a5db9d66))
* rewrite the planning loop and settings checks so they translate to Lean ([#77](https://github.com/ajdnik/deco-core/issues/77)) ([a6f6378](https://github.com/ajdnik/deco-core/commit/a6f63787ef665e5fef8dc605aebefcd445be2456))


### Documentation

* bring the README and guides up to 0.4.0 and add two examples ([#102](https://github.com/ajdnik/deco-core/issues/102)) ([e7cf5af](https://github.com/ajdnik/deco-core/commit/e7cf5aff473a9361cbe54e92a89195c1addffeca))
* set the hand-written Lean definitions beside the Rust code ([#84](https://github.com/ajdnik/deco-core/issues/84)) ([8677fbc](https://github.com/ajdnik/deco-core/commit/8677fbce5a7cf1e1ed40c7c12c2926a0cba8e9d0))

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
