//! Counts the instructions the main library calls take on a Cortex-M0.
//!
//! QEMU counts instructions, not cycles: real hardware takes more cycles for
//! loads and branches. The numbers compare versions of the library.
#![no_std]
#![no_main]

use core::hint::black_box;
use cortex_m::peripheral::{Peripherals, SYST, syst::SystClkSource};
use cortex_m_rt::entry;
use cortex_m_semihosting::{debug, hprintln};
use deco_core::prelude::*;
use panic_halt as _;

/// QEMU's microbit clocks SysTick at 16 MHz and runs 10^9 instructions a second.
const INSTRUCTIONS_PER_TICK_X2: u64 = 125;
const WRAP: u32 = 0x00ff_ffff;

/// Runs `work` `repeats` times and prints instructions per run. A single
/// measurement may last at most one SysTick wrap, about 10^9 instructions.
fn measure<T>(syst: &mut SYST, name: &str, repeats: u32, mut work: impl FnMut() -> T) {
    syst.set_reload(WRAP);
    syst.clear_current();
    syst.enable_counter();
    let start = SYST::get_current();
    for _ in 0..repeats {
        black_box(work());
    }
    let end = SYST::get_current();
    let wrapped = syst.has_wrapped();
    syst.disable_counter();
    let ticks = u64::from(start.wrapping_sub(end) & WRAP);
    if wrapped {
        hprintln!("{}: too long to measure", name);
    } else {
        let each = ticks * INSTRUCTIONS_PER_TICK_X2 / 2 / u64::from(repeats);
        hprintln!("{}: {} instructions", name, each);
    }
}

fn surface() -> DecoModel {
    DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    )
}

#[entry]
fn main() -> ! {
    let mut syst = Peripherals::take().unwrap().SYST;
    syst.set_clock_source(SystClkSource::Core);

    let mut model = surface();
    model
        .record(Meters::new(40.0), Minutes::new(25.0), Gas::AIR)
        .unwrap();
    let fresh = surface();
    let tick = Minutes::from_secs(2.0);
    let gases = [Gas::AIR, Gas::EAN50, Gas::OXYGEN];
    let config = AscentConfig::default();
    let mut stops = [Stop::default(); 32];

    measure(&mut syst, "record one 2 s sample", 20, || {
        let mut next = *black_box(&model);
        next.record(black_box(Meters::new(40.0)), tick, Gas::AIR)
    });
    measure(&mut syst, "ceiling", 20, || black_box(&model).ceiling());
    measure(&mut syst, "no-decompression limit, 30 m", 1, || {
        black_box(&fresh).no_decompression_limit(Meters::new(30.0), Gas::AIR)
    });
    measure(&mut syst, "plan ascent from 40 m", 1, || {
        black_box(&model)
            .plan_ascent(Meters::new(40.0), &gases, &config, &mut stops)
            .map(|plan| plan.stops.len())
    });

    debug::exit(debug::EXIT_SUCCESS);
    loop {}
}
