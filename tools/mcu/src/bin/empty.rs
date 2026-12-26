//! The runtime with no library in it, to subtract from the size of `bench`.
#![no_std]
#![no_main]

use cortex_m_rt::entry;
use cortex_m_semihosting::{debug, hprintln};
use panic_halt as _;

#[entry]
fn main() -> ! {
    hprintln!("{}", 0u64);
    debug::exit(debug::EXIT_SUCCESS);
    loop {}
}
