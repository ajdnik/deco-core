# Coefficient Tables

> ZH-L16A, ZH-L16C, and the decisions behind the numbers

## Overview

Each compartment's M-value line is defined by two published coefficients per
gas, `a` and `b`, alongside its half-time. Bühlmann published several sets of
nitrogen coefficients and one for helium. This page covers which sets the crate
ships and why.

See [Tissues](tissues) for the API that exposes the raw tables.

## Variants

`Variant` selects the nitrogen coefficient set.

| Variant | Description |
|---|---|
| `Variant::A` | The original set, derived in closed form from the half-times. The least conservative; Bühlmann found it did not hold up in the middle compartments. |
| `Variant::C` | Tightens `a` across compartments 5 through 15. The set Bühlmann intended for real-time dive computers. The `Default`. |

The two share half-times except for the fastest compartment (4.0 minutes in A,
5.0 in C).

Helium has a single table, shared by both variants.

### The closed form

ZH-L16A is reproducible in full from the half-times:

```text
a = 2 * halftime^(-1/3)
b = 1.005 - halftime^(-1/2)
```

The helium table is not. Its `a` column tracks the formula down to compartment
8 and is hand-adjusted below that; its `b` column never matches at any
compartment.

## Decisions pinned by tests

These are deliberate. Each is fixed by a test so it cannot be "corrected" by
accident.

### ZH-L16C compartment 4

Every `b` in the published tables reproduces `b = 1.005 - halftime^(-1/2)` to
four decimal places, with one exception: compartment 4 of the B/C table is
published as `0.7825` where the formula gives `0.7725`.

That digit has propagated through the published tables and every major
implementation, Subsurface included. This crate ships the published value,
because agreeing with the schedules real computers produce matters more here
than agreeing with the regression.

### ZH-L16B is not included

ZH-L16B exists for generating printed tables, where rounding supplies its own
conservatism. It is not the set Bühlmann intended for a computer, and it is the
variant with the least consistent agreement between published sources.

### MOD uses a flat 1 bar, plus a tolerance

Maximum operating depth is conventionally reckoned against 1 bar rather than
the true atmospheric pressure of the site. That alone is not enough to make the
numbers divers actually use come out: it lands oxygen on exactly 6 m only if the
water model is also the conventional 10 m per bar. Feed it a physically derived
seawater density and oxygen's MOD is 5.94 m, which is correct and pushes the
last stop to 3 m.

`AscentConfig::gas_switch_tolerance` closes that last 1%, defaulting to 10% of a
stop increment. Subsurface needs the same allowance and applies it as a
rounding rule.

See [Gas](gas) and [Ascent Planning](ascent-planning).

## Reading the tables

```rust
use deco_core::Variant;
use deco_core::tables::COMPARTMENTS;

fn main() {
    let n2 = Variant::C.nitrogen();
    let he = Variant::C.helium();

    assert_eq!(COMPARTMENTS, 16);
    assert_eq!(n2.half_times[0], 5.0);
    assert_eq!(n2.b[3], 0.7825); // compartment 4, as published

    // Helium is shared across variants.
    assert_eq!(Variant::A.helium(), he);
}
```

## Related

- [The Decompression Model](decompression-model) — how `a` and `b` become a ceiling
- [Validation](validation) — the tests that cross-check the tables
