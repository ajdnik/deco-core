# Cortex-M0 measurements

`bench` runs the main library calls on QEMU's `microbit` machine (Cortex-M0)
and prints how many instructions each takes. `empty` is the same runtime
without the library, to subtract from the flash size.

```sh
rustup target add thumbv6m-none-eabi
cd tools/mcu
cargo run --release --bin bench
```

QEMU counts instructions, not cycles. Real hardware spends extra cycles on
loads, branches and flash wait states, so use these to compare versions, not
to predict timing. Flash is the `text` column of `llvm-size` for `bench` less
that for `empty`.

## Results

Built with `opt-level = "s"` and fat LTO, Rust stable, QEMU 11.1.4.

| | `f64` (0.3.1) | Fixed point | Ratio |
| --- | --- | --- | --- |
| Record one 2 s sample | 2,664,306 | 108,237 | 25x |
| Ceiling | 2,359,759 | 98,893 | 24x |
| No-decompression limit, 30 m | 143,919,500 | 5,103,812 | 28x |
| Plan ascent from 40 m | 169,700,000 | 8,407,687 | 20x |
| Flash, bytes | 32,240 | 26,580 | 1.2x |

## Soft-float check

`check_soft_float.sh` builds the library and `bench` for `thumbv6m-none-eabi`
and fails if either refers to a soft-float or `libm` routine. The library is
checked whole and unoptimised, so functions `bench` never calls are covered
too. It then builds the library with the `float` feature and expects to find
some, so a check that finds nothing cannot pass unnoticed. CI runs it on every
pull request.

```sh
rustup component add llvm-tools
tools/mcu/check_soft_float.sh
```
