//! Puts `memory.x` where the linker script from `cortex-m-rt` looks for it.
fn main() {
    println!("cargo:rustc-link-search={}", env!("CARGO_MANIFEST_DIR"));
    println!("cargo:rerun-if-changed=memory.x");
}
