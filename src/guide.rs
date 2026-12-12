//! Guides and background reading.
//!
//! The item documentation says what each type and function does. These pages
//! say why, and how the pieces fit together. This module exists only in the
//! documentation: it contains no code and is not part of a build.
//!
//! # Start here
//!
//! | Page | |
//! |---|---|
//! | [`quickstart`] | Record a dive and plan the ascent. |
//!
//! # Concepts
//!
//! | Page | |
//! |---|---|
//! | [`model`] | Compartments, gas kinetics, M-values and the ceiling. |
//! | [`gradient_factors`] | How much of the M-value the model is allowed to spend. |
//! | [`oxygen_toxicity`] | The CNS clock and OTU. |
//! | [`design`] | What the crate guarantees, and how each guarantee is enforced. |
//!
//! The published coefficients, and the decisions behind which sets are shipped,
//! are documented on [`crate::tables`].
//!
//! # How-to
//!
//! | Page | |
//! |---|---|
//! | [`real_time`] | The loop a dive computer runs each sample. |
//! | [`planning`] | A worked 45 m trimix dive, from gas plan to schedule. |
//! | [`repetitive_dives`] | Surface intervals, second dives, and altitude. |
//! | [`persistence`] | Saving a model and resuming exactly where it left off. |
//!
//! # Project
//!
//! | Page | |
//! |---|---|
//! | [`validation`] | Reference tests, fuzzing, Kani proofs and the Lean specification. |
//! | [`migration`] | Upgrade notes between releases. |

#[doc = include_str!("../docs/quickstart.md")]
pub mod quickstart {}

#[doc = include_str!("../docs/model.md")]
pub mod model {}

#[doc = include_str!("../docs/gradient-factors.md")]
pub mod gradient_factors {}

#[doc = include_str!("../docs/oxygen-toxicity.md")]
pub mod oxygen_toxicity {}

#[doc = include_str!("../docs/design.md")]
pub mod design {}

#[doc = include_str!("../docs/real-time.md")]
pub mod real_time {}

#[doc = include_str!("../docs/planning.md")]
pub mod planning {}

#[doc = include_str!("../docs/repetitive-dives.md")]
pub mod repetitive_dives {}

#[doc = include_str!("../docs/persistence.md")]
pub mod persistence {}

#[doc = include_str!("../docs/validation.md")]
pub mod validation {}

#[doc = include_str!("../docs/migration.md")]
pub mod migration {}
