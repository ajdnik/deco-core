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
//! - **No unsafe, no panics.** `#![forbid(unsafe_code)]`. Indexing goes through
//!   checked accessors, division guards its denominators, and NaN falls through
//!   comparisons to a defined branch rather than propagating.
//! - **State is plain data.** [`Tissues`] and [`OxygenExposure`] are `Copy`
//!   with no references, so a computer that loses power mid-dive can restore
//!   them from non-volatile memory. Enable the `serde` feature for that.
//! - **Planning cannot corrupt live state.** [`plan_ascent`] takes the model by
//!   shared reference and works on a copy.
//!
//! # Features
//!
//! | Feature | Effect |
//! |---|---|
//! | *(none)* | `no_std`, allocation-free. The default. |
//! | `std` | Adds `std::error::Error` impls. Nothing else changes. |
//! | `serde` | `Serialize`/`Deserialize` on the persistable state types. |
//!
//! # Example
//!
//! Twenty-five minutes at 40 m on air, then find the way up.
//!
//! ```
//! use deco_core::{
//!     plan_ascent, AscentConfig, DecoModel, Environment, Gas, GradientFactors,
//!     Meters, Minutes, Stop, Variant,
//! };
//!
//! let mut model = DecoModel::new(
//!     Environment::SEA_LEVEL_SALT,
//!     Variant::C,
//!     GradientFactors::new(0.40, 0.85),
//! );
//!
//! model.record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR);
//!
//! assert!(model.in_decompression());
//!
//! let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
//! let mut stops = [Stop::default(); 16];
//! let plan = plan_ascent(
//!     &model,
//!     Meters::new(40.0),
//!     &gases,
//!     &AscentConfig::default(),
//!     &mut stops,
//! )
//! .expect("schedule fits");
//!
//! for stop in &stops[..plan.stop_count] {
//!     println!("{:>4.0} m for {:>3.0} min", stop.depth.get(), stop.duration.get());
//! }
//! println!("time to surface: {:.0} min", plan.time_to_surface.get());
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
#![forbid(unsafe_code)]
#![warn(missing_docs)]
#![warn(clippy::indexing_slicing)]

#[cfg(feature = "std")]
extern crate std;

mod math;

pub mod ccr;
pub mod environment;
pub mod gas;
pub mod gradient;
pub mod model;
pub mod oxygen;
pub mod plan;
pub mod tables;
pub mod tissue;
pub mod units;

pub use ccr::Rebreather;
pub use environment::{
    atmospheric_pressure, meters_per_bar_from_density, Environment, FRESH_WATER_M_PER_BAR,
    SALT_WATER_M_PER_BAR,
};
pub use gas::{best_gas_for_depth, Gas, GasError};
pub use gradient::GradientFactors;
pub use model::DecoModel;
pub use oxygen::{OxygenExposure, MAX_PPO2_DECO, MAX_PPO2_WORKING};
pub use plan::{next_stop_depth, plan_ascent, AscentConfig, AscentSummary, PlanError, Stop};
pub use tables::{GasTable, Variant, COMPARTMENTS};
pub use tissue::Tissues;
pub use units::{Bar, Meters, Minutes};
