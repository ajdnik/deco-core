#!/usr/bin/env bash
# Fails if the library needs a soft-float or libm routine on a Cortex-M0+.
#
# Checks the whole library as compiled, and `bench` as optimised and linked. Then builds the
# library with its `f64` conversions, which do need them, to show that the
# check can fail.
set -euo pipefail

target=thumbv6m-none-eabi
root=$(cd "$(dirname "$0")/../.." && pwd)
nm=$(find "$(rustc --print sysroot)" -name llvm-nm -type f | head -n 1)
if [ -z "$nm" ]; then
    echo "llvm-nm not found: run 'rustup component add llvm-tools'" >&2
    exit 1
fi

# Arm run-time ABI names, then compiler-rt's, then its Rust symbols, then libm.
routines='^__aeabi_(c?[dfh]|u?[il]2)'
routines+='|^__[a-z]*[hsdt]f([hsdt][fi])?[0-9]?$'
routines+='|compiler_builtins.*float'
routines+='|^(pow|exp|exp2|expm1|log|log2|log10|log1p|sqrt|cbrt|fmod|fma|floor|ceil|trunc|rint|round|roundeven|fmin|fmax)f?$'

# Symbol names in a file. Fails if there are none to look at.
symbols() {
    local names
    names=$("$nm" --quiet --format=just-symbols "$1")
    if [ -z "$names" ]; then
        echo "no symbols in $1" >&2
        return 1
    fi
    echo "$names" | sort -u
}

# The library on its own, as `library <directory> <cargo flags>`. An optimised
# build leaves inline functions for the caller's crate and can fold a float
# away, so this one is not optimised, and `link-dead-code` keeps every function
# that is not generic.
library() {
    local dir=$root/target/soft-float/$1
    shift
    RUSTFLAGS='-C link-dead-code' cargo build --quiet --locked --lib --target "$target" \
        --manifest-path "$root/Cargo.toml" --target-dir "$dir" "$@"
    echo "$dir/$target/debug/libdeco_core.rlib"
}

# Prints the soft-float routines among the names given, if any.
soft_float() {
    grep -E "$routines" <<<"$1" || true
}

plain=$(library plain --features serde)
(cd "$root/tools/mcu" && cargo build --quiet --locked --release --bin bench)
bench=$root/tools/mcu/target/$target/release/bench

failed=0
for file in "$plain" "$bench"; do
    names=$(symbols "$file")
    found=$(soft_float "$names")
    if [ -n "$found" ]; then
        echo "soft-float routines in ${file#"$root"/}:" >&2
        echo "$found" >&2
        failed=1
    else
        echo "none in ${file#"$root"/} ($(wc -l <<<"$names" | tr -d ' ') symbols)"
    fi
done

control=$(library control --features float)
names=$(symbols "$control")
found=$(soft_float "$names")
if [ -z "$found" ]; then
    echo "the check missed the routines the float feature needs" >&2
    failed=1
else
    echo "control: found $(wc -l <<<"$found" | tr -d ' ') with the float feature"
fi
exit "$failed"
