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
//! - **No floating point.** Pressures, depths, times and fractions are
//!   integers underneath, so a processor without an FPU needs no soft-float
//!   routines and every target computes the same result.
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
//! | `float` | `from_f64` and `to_f64` on the unit types, for hosts that work in `f64`. The model never uses them. |
//!
//! None of them pulls in `std` or `alloc`. The minimum supported Rust version is
//! 1.85.
//!
//! # Guides
//!
//! Background and worked examples live in [`guide`]:
//!
//! - [Quick start](guide::quickstart)
//! - [The decompression model](guide::model), [gradient factors](guide::gradient_factors)
//!   and [oxygen toxicity](guide::oxygen_toxicity)
//! - [Real-time use](guide::real_time) on a dive computer and
//!   [planning a dive](guide::planning)
//! - [Repetitive dives and altitude](guide::repetitive_dives) and
//!   [persistence](guide::persistence)
//! - [Design](guide::design) guarantees and [validation](guide::validation)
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
//!     GradientFactors::from_percent(40, 85).unwrap(),
//! );
//!
//! model.record(Meters::new(40), Minutes::new(25), Gas::AIR).unwrap();
//!
//! assert!(model.in_decompression());
//!
//! let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
//! let mut stops = [Stop::default(); 16];
//! let plan = model
//!     .plan_ascent(Meters::new(40), &gases, &AscentConfig::default(), &mut stops)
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
mod ceiling;
mod dive;
mod environment;
mod error;
mod fixed;
mod fixed_tables;
mod gas;
mod gradient;
mod model;
mod oxygen;
mod plan;
mod tissue;
mod units;

pub mod tables;

pub use ccr::Rebreather;
pub use dive::{BreathingRates, DiveConfig, DiveSummary, Level, LoopLevel};
pub use environment::{
    Environment, FRESH_WATER_M_PER_BAR, SALT_WATER_M_PER_BAR, atmospheric_pressure,
    meters_per_bar_from_density,
};
pub use error::{Error, Field, GasError, PlanError};
pub use gas::{Gas, Narcotic, gas_used, richest_gas_within_mod};
pub use gradient::GradientFactors;
pub use model::{DecoModel, ModelSnapshot, Ndl};
pub use oxygen::{
    CNS_HALF_TIME, MAX_PPO2_DECO, MAX_PPO2_WORKING, MIN_PPO2, OxygenExposure,
    cns_clock_limit_minutes, cns_daily_limit_minutes, cns_limit_minutes, repex_otu_limit,
};
pub use plan::{
    AscentConfig, AscentPlanner, AscentStep, AscentSummary, AscentTotals, LoopAscentPlanner,
    MAX_PLAN_ITERATIONS, MAX_STOP_DEPTH, MAX_STOP_MINUTES, Stop, next_stop_depth,
};
pub use tables::{COMPARTMENTS, Variant};
pub use tissue::Tissues;
pub use units::{Bar, Fraction, Liters, Meters, Minutes, Scalar};

/// The types most programs need, for a single glob import.
///
/// ```
/// use deco_core::prelude::*;
///
/// let model = DecoModel::new(
///     Environment::SEA_LEVEL_SALT,
///     Variant::C,
///     GradientFactors::from_percent(30, 85).unwrap(),
/// );
/// assert!(!model.in_decompression());
/// ```
pub mod prelude {
    pub use crate::{
        AscentConfig, AscentSummary, Bar, DecoModel, Environment, Error, Fraction, Gas,
        GradientFactors, Meters, Minutes, Ndl, PlanError, Scalar, Stop, Variant,
    };
}

#[cfg(kani)]
mod verification;

#[cfg(any(doc, doctest))]
pub mod guide;

/// Compiles and runs the README example, so it cannot drift from the API.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
