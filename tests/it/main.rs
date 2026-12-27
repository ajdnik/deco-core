//! Integration tests, compiled as one binary.

// Panicking on a bad index is the right failure mode in a test.
#![allow(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    clippy::cast_lossless,
    clippy::must_use_candidate,
    // Tests fail by panicking; the library-code rules do not apply here.
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::missing_assert_message,
    clippy::too_many_lines,
    unused_results
)]

mod common;

mod air_breaks;
mod baker;
mod boundaries;
mod closed_circuit;
mod decotengu_parity;
mod dive_gas;
mod dive_plan;
mod environment;
mod float_reference;
mod gas_helpers;
mod long_exposures;
mod no_stop_limits;
mod oxygen;
mod parity;
mod planner;
mod policy;
mod real_time;
mod robustness;
mod stop_ceiling;
mod subsurface_corpus;
mod subsurface_parity;
mod time_to_altitude;
mod tissues;
mod units;
