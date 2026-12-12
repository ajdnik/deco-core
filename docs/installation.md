# Installation

> Add deco-core to a Rust project

## Requirements

- **Rust 1.85** or newer (edition 2024)
- No operating system, allocator or standard library required

## Add the dependency

deco-core is not yet published on crates.io. Until the first release, depend on
the repository directly:

```toml
[dependencies]
deco-core = { git = "https://github.com/ajdnik/deco-core" }
```

Pin a commit for reproducible builds:

```toml
[dependencies]
deco-core = { git = "https://github.com/ajdnik/deco-core", rev = "<commit sha>" }
```

Once the crate is published this becomes `deco-core = "0.2"`.

## Import

Most programs need only the prelude:

```rust
use deco_core::prelude::*;

fn main() {
    let model = DecoModel::new(
        Environment::SEA_LEVEL_SALT,
        Variant::C,
        GradientFactors::MODERATE,
    );
    assert!(!model.in_decompression());
}
```

The prelude exports `AscentConfig`, `AscentSummary`, `Bar`, `DecoModel`,
`Environment`, `Error`, `Gas`, `GradientFactors`, `Meters`, `Minutes`, `Ndl`,
`PlanError`, `Stop` and `Variant`. Everything else is importable from the crate
root, for example `deco_core::Rebreather`. The raw coefficient tables live in
`deco_core::tables`.

## Features

| Feature | Effect |
|---|---|
| *(none)* | `no_std`, allocation-free. The default. |
| `serde` | `Serialize`/`Deserialize` on the persistable state types. |

```toml
[dependencies]
deco-core = { git = "https://github.com/ajdnik/deco-core", features = ["serde"] }
```

The `serde` feature does not pull in `std` or `alloc`. See
[Persistence](persistence) for what can be serialized and how deserialization
validates its input.

## Embedded targets

The crate is `#![no_std]` unconditionally; there is no `std` feature to turn
off. Its only required dependency is `libm`, which supplies the floating point
transcendentals. To confirm it builds for a bare-metal target:

```sh
rustup target add riscv32imac-unknown-none-elf
cargo build --target riscv32imac-unknown-none-elf --release
```

All arithmetic is `f64`. On a microcontroller without a double-precision FPU
this is software floating point; a ceiling query is under a thousand floating
point operations.

## Next steps

- [Quick Start](quickstart) — record a dive and plan the ascent
- [Design](design) — what the crate guarantees and how
