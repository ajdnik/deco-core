fn main() {
    // check-cfg became stable in Rust 1.80. Avoid warnings on the 1.70 MSRV.
    let rustc = std::env::var_os("RUSTC").expect("Cargo supplies RUSTC");
    let output = std::process::Command::new(rustc)
        .arg("--version")
        .output()
        .expect("rustc version is available");
    let version = String::from_utf8_lossy(&output.stdout);
    let minor = version
        .split('.')
        .nth(1)
        .and_then(|v| v.parse::<u32>().ok());
    if matches!(minor, Some(80..)) {
        println!("cargo:rustc-check-cfg=cfg(kani)");
        println!("cargo:rustc-check-cfg=cfg(kani_expensive)");
    }
}
