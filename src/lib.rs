//! Bühlmann ZH-L16 with Gradient Factors: a decompression model for dive
//! computers and dive planning software.
//!
//! <div class="warning">
//!
//! **This crate is not certified for use as life support.**
//!
//! Decompression algorithms in real dive computers are developed, validated and
//! certified by qualified professionals against experimental data and against
//! the standards that govern life-support equipment. This crate is none of
//! those things. It is a careful, tested implementation of a published model,
//! written to be read and reasoned about. Do not plan or conduct a dive with
//! it.
//!
//! </div>
//!
//! # What this is
//!
//! ZH-L16 models the body as 16 theoretical compartments, each absorbing and
//! releasing inert gas at its own fixed rate. Every compartment has a limit on
//! how much it may hold at a given ambient pressure, its M-value, and the
//! shallowest depth where no compartment exceeds its limit is the diver's
//! ceiling. Gradient Factors shrink those limits to a tunable fraction.
//!
//! # Design
//!
//! - **`no_std` and allocation-free.** No `alloc`, no `std`, no heap. The
//!   planner writes into a slice the caller owns.
//! - **No unsafe, no panics.** `unsafe_code` is forbidden. Indexing goes through
//!   checked accessors and validated state boundaries reject invalid updates.
//! - **State is plain data.** [`ModelSnapshot`] is `Copy` with no references
//!   and preserves all restart state. Enable `serde` for serialization.
//! - **Planning cannot corrupt live state.** [`DecoModel::plan_ascent`] takes the model by
//!   shared reference and works on a copy.
//!
//! # Features
//!
//! | Feature | Effect |
//! |---|---|
//! | *(none)* | `no_std`, allocation-free. The default. |
//! | `serde` | `Serialize`/`Deserialize` on the persistable state types. |
//!
//! # Example
//!
//! Twenty-five minutes at 40 m on air, then find the way up.
//!
//! ```
//! use deco_core::{
//!     AscentConfig, DecoModel, Environment, Gas, GradientFactors,
//!     Meters, Minutes, Stop, Variant,
//! };
//!
//! let mut model = DecoModel::new(
//!     Environment::SEA_LEVEL_SALT,
//!     Variant::C,
//!     GradientFactors::new(0.40, 0.85).unwrap(),
//! );
//!
//! model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR).unwrap();
//!
//! assert!(model.in_decompression());
//!
//! let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
//! let mut stops = [Stop::default(); 16];
//! let plan = model
//!     .plan_ascent(Meters::new(40.0), &gases, &AscentConfig::default(), &mut stops)
//!     .expect("schedule fits");
//!
//! for stop in plan.stops {
//!     println!("{:.0} for {:.0}", stop.depth, stop.duration);
//! }
//! println!("time to surface: {:.0}", plan.time_to_surface);
//! ```
//!
//! # Real-time use
//!
//! A dive computer calls [`DecoModel::record`] every sample tick with the depth
//! it just measured and the gas the diver is on, then reads
//! [`DecoModel::ceiling`] and [`DecoModel::no_decompression_limit`]. Sampling
//! every second or two makes the constant-pressure assumption in Haldane's
//! equation harmless. A planner projecting an ascent that has not happened yet
//! should use [`DecoModel::record_transit`], which integrates properly across a
//! changing pressure.

#![no_std]
#![cfg_attr(docsrs, feature(doc_cfg))]

// Unit tests format values; the library itself never touches `std`.
#[cfg(test)]
extern crate std;

mod ccr;
mod environment;
mod error;
mod gas;
mod gradient;
mod math;
mod model;
mod oxygen;
mod plan;
mod tissue;
mod units;

pub mod tables;

pub use ccr::Rebreather;
pub use environment::{
    Environment, FRESH_WATER_M_PER_BAR, SALT_WATER_M_PER_BAR, atmospheric_pressure,
    meters_per_bar_from_density,
};
pub use error::{Error, Field, GasError, PlanError};
pub use gas::{Gas, richest_gas_within_mod};
pub use gradient::GradientFactors;
pub use model::{DecoModel, ModelSnapshot, Ndl};
pub use oxygen::{
    CNS_HALF_TIME_MINUTES, MAX_PPO2_DECO, MAX_PPO2_WORKING, OxygenExposure, cns_limit_minutes,
};
pub use plan::{AscentConfig, AscentSummary, MAX_PLAN_ITERATIONS, Stop, next_stop_depth};
pub use tables::{COMPARTMENTS, Variant};
pub use tissue::Tissues;
pub use units::{Bar, Meters, Minutes};

/// The types most programs need, for a single glob import.
///
/// ```
/// use deco_core::prelude::*;
///
/// let model = DecoModel::new(
///     Environment::SEA_LEVEL_SALT,
///     Variant::C,
///     GradientFactors::new(0.30, 0.85).unwrap(),
/// );
/// assert!(!model.in_decompression());
/// ```
pub mod prelude {
    pub use crate::{
        AscentConfig, AscentSummary, Bar, DecoModel, Environment, Error, Gas, GradientFactors,
        Meters, Minutes, Ndl, PlanError, Stop, Variant,
    };
}

#[cfg(kani)]
mod verification;

/// Compiles and runs the Rust examples in the wiki pages under `docs/`, so
/// they cannot drift from the API. Never part of a build.
#[cfg(doctest)]
mod wiki_docs {
    #[doc = include_str!("../README.md")]
    mod readme {}
    #[doc = include_str!("../docs/Home.md")]
    mod home {}
    #[doc = include_str!("../docs/installation.md")]
    mod installation {}
    #[doc = include_str!("../docs/quickstart.md")]
    mod quickstart {}
    #[doc = include_str!("../docs/gradient-factors.md")]
    mod gradient_factors {}
    #[doc = include_str!("../docs/coefficients.md")]
    mod coefficients {}
    #[doc = include_str!("../docs/design.md")]
    mod design {}
    #[doc = include_str!("../docs/deco-model.md")]
    mod deco_model {}
    #[doc = include_str!("../docs/ascent-planning.md")]
    mod ascent_planning {}
    #[doc = include_str!("../docs/gas.md")]
    mod gas {}
    #[doc = include_str!("../docs/environment.md")]
    mod environment {}
    #[doc = include_str!("../docs/units.md")]
    mod units {}
    #[doc = include_str!("../docs/tissues.md")]
    mod tissues {}
    #[doc = include_str!("../docs/oxygen-exposure.md")]
    mod oxygen_exposure {}
    #[doc = include_str!("../docs/rebreather.md")]
    mod rebreather {}
    #[doc = include_str!("../docs/errors.md")]
    mod errors {}
    #[doc = include_str!("../docs/real-time-use.md")]
    mod real_time_use {}
    #[doc = include_str!("../docs/planning-a-dive.md")]
    mod planning_a_dive {}
    #[doc = include_str!("../docs/repetitive-dives.md")]
    mod repetitive_dives {}
    // Its examples serialize snapshots.
    #[cfg(feature = "serde")]
    #[doc = include_str!("../docs/persistence.md")]
    mod persistence {}
}
