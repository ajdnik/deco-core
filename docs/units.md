# Units

> Typed pressure, depth and time

## Overview

`Bar`, `Meters` and `Minutes` are newtypes over `f64` for the three quantities
that are easy to confuse when left as bare numbers: absolute pressure, depth of
water, and elapsed time.

Mixing them up is the classic decompression bug. A ceiling is a *pressure*, not
a depth, and converting between the two needs the water density and the surface
pressure of the dive site. Keeping them in separate types means the compiler
catches the conversion you forgot.

| Type | Quantity | Prints as |
|---|---|---|
| `Bar` | Absolute pressure in bar | `1.4 bar` |
| `Meters` | Depth of water in metres, measured down from the surface | `21 m` |
| `Minutes` | Elapsed time in minutes | `12 min` |

`Bar` is *absolute*, not gauge: at sea level a diver on the surface is at
roughly `Bar::new(1.01325)`, not zero.

Half-times are in minutes throughout, so `Minutes` is the natural time unit for
the whole model.

## Construction and access

```rust
use deco_core::{Bar, Meters, Minutes};

fn main() {
    let depth = Meters::new(21.0);
    let time = Minutes::from_secs(90.0);

    assert_eq!(depth.get(), 21.0);
    assert_eq!(time, Minutes::new(1.5));
    assert_eq!(time.as_secs(), 90.0);
    assert_eq!(Bar::ZERO.get(), 0.0);
}
```

All three types share these methods:

| Method | Returns | Description |
|---|---|---|
| `new(value)` | `Self` | Construct a value. `const`. |
| `get()` | `f64` | The underlying number. `const`. |
| `ZERO` | `Self` | Associated constant, zero. |
| `max(other)` | `Self` | The larger of two values. |
| `min(other)` | `Self` | The smaller of two values. |
| `non_negative()` | `Self` | The value clamped at zero. NaN maps to zero. |
| `is_finite()` | `bool` | Whether the value is neither NaN nor infinite. |

`Minutes` adds conversions for the sampling unit a dive computer works in:

| Method | Returns | Description |
|---|---|---|
| `Minutes::from_secs(secs)` | `Minutes` | Construct from seconds. |
| `as_secs()` | `f64` | The value in seconds. |

`Bar` adds two constants:

| Constant | Value | Description |
|---|---|---|
| `Bar::STANDARD_ATMOSPHERE` | 1.01325 bar | One standard atmosphere, the pressure at sea level. |
| `Bar::WATER_VAPOUR` | 0.0627 bar | Water vapour pressure in the lungs at body temperature, the value Bühlmann used. |

## Unvalidated by design

The unit types are unrestricted quantities: `Meters::new(-5.0)` and
`Bar::new(f64::NAN)` construct without complaint. The operations that consume
them validate their domains and return an [error](errors).

## Arithmetic

Like quantities add and subtract. Scaling by a bare `f64` keeps the unit.
Dividing two like quantities gives a dimensionless ratio.

```rust
use deco_core::{Meters, Minutes};

fn main() {
    let depth = Meters::new(30.0) - Meters::new(9.0);
    assert_eq!(depth, Meters::new(21.0));

    let half = depth / 2.0;
    assert_eq!(half, Meters::new(10.5));

    let ratio: f64 = Minutes::new(30.0) / Minutes::new(10.0);
    assert_eq!(ratio, 3.0);

    let mut runtime = Minutes::ZERO;
    runtime += Minutes::new(5.0);
    assert!(runtime > Minutes::ZERO);
}
```

| Operation | Result |
|---|---|
| `a + b`, `a - b`, `a += b`, `a -= b` | Same unit |
| `-a` | Same unit |
| `a * f64`, `a / f64` | Same unit |
| `a / b` | `f64` |
| `==`, `<`, `>` and friends | `bool` (`PartialEq`, `PartialOrd`) |

There is no multiplication of two unit values, and no mixing of units:
`Meters + Bar` does not compile. Converting between depth and pressure goes
through an [`Environment`](environment).

## Formatting

Each type implements `Display`, printing the number followed by its unit
symbol. Width, precision and sign flags apply to the number.

```rust
use deco_core::{Bar, Meters, Minutes};

fn main() {
    assert_eq!(format!("{}", Meters::new(21.0)), "21 m");
    assert_eq!(format!("{:.1}", Bar::new(1.4)), "1.4 bar");
    assert_eq!(format!("{:.0}", Minutes::new(12.4)), "12 min");
}
```

## Serialization

With the `serde` feature each unit serializes as a bare number.

## Related

- [Environment](environment) — converting between depth and pressure
