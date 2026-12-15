"""Sample binary64 arithmetic residuals using exact rational references.

This is a numerical diagnostic for the hypotheses in DecoSpec.Rounding, not a
formal IEEE-754 proof, a Rust execution test, or a libm accuracy certificate.
Only Python's standard library is needed. No files are modified.
"""
from fractions import Fraction as Q
import math
from pathlib import Path
import random
import re
import struct

EPS = Q(1, 2**48)
ARITHMETIC_BUDGET = Q(1, 10**13)
SEED = 734219


def from_bits(bits):
    return struct.unpack(">d", struct.pack(">Q", bits))[0]


def check_interpolation(initial, inspired, decay):
    i, p, d = map(Q, (initial, inspired, decay))
    if decay > 0.5:
        difference = inspired - initial
        complement = 1.0 - decay
        product = difference * complement
        result = initial + product
        es = Q(difference) - (p - i)
        ec = Q(complement) - (1 - d)
        em = Q(product) - Q(difference) * Q(complement)
        ea = Q(result) - (i + Q(product))
        reconstructed = i + (p - i + es) * (1 - d + ec) + em + ea
    else:
        difference = initial - inspired
        product = difference * decay
        result = inspired + product
        es = Q(difference) - (i - p)
        ec = Q(0)
        em = Q(product) - Q(difference) * d
        ea = Q(result) - (p + Q(product))
        reconstructed = p + (i - p + es) * d + em + ea
    assert reconstructed == Q(result)
    assert all(abs(error) <= EPS for error in (es, ec, em, ea)), (initial, inspired, decay)
    exact = p + (i - p) * d
    assert abs(Q(result) - exact) <= ARITHMETIC_BUDGET, (initial, inspired, decay)


def table(source, name, key):
    body = re.search(r"pub static " + name + r": GasTable = GasTable \{(.*?)\n\};", source, re.S)
    assert body, f"Expected the table {name}"
    values = re.search(r"\b" + key + r":\s*\[([0-9.,\s]*)\]", body.group(1))
    return [Q(value.strip()) for value in values.group(1).split(",") if value.strip()]


def check_coefficient_hypotheses(source):
    """The coefficient ranges and per-compartment differences the Lean ceiling
    theorems assume (`fpCeiling_safe_of_close`), for each variant's pair."""
    pairs = [("ZH_L16A_N2", "ZH_L16A_HE"), ("ZH_L16C_N2", "ZH_L16_HE")]
    for nitrogen, helium in pairs:
        a_n, a_he = table(source, nitrogen, "a"), table(source, helium, "a")
        b_n, b_he = table(source, nitrogen, "b"), table(source, helium, "b")
        assert len(a_n) == len(a_he) == len(b_n) == len(b_he) == 16
        for values, lo, hi in [(a_n + a_he, Q(1, 5), Q(9, 5)), (b_n + b_he, Q(21, 50), Q(49, 50))]:
            assert all(lo <= value <= hi for value in values), (nitrogen, helium)
        assert all(abs(x - y) <= Q(1, 2) for x, y in zip(a_he, a_n)), (nitrogen, helium)
        assert all(abs(x - y) <= Q(1, 10) for x, y in zip(b_he, b_n)), (nitrogen, helium)


def main():
    rng = random.Random(SEED)
    pressures = [-0.0, 0.0, from_bits(1), from_bits(0x0010000000000000),
                 1e-20, 0.5, 1.0, math.nextafter(1.0, 0.0),
                 math.nextafter(1.0, 2.0), 8.0, math.nextafter(16.0, 0.0), 16.0]
    decays = [-0.0, 0.0, from_bits(1), from_bits(0x0010000000000000),
              math.nextafter(0.5, 0.0), 0.5, math.nextafter(0.5, 1.0),
              math.nextafter(1.0, 0.0), 1.0]
    count = 0
    for initial in pressures:
        for inspired in pressures:
            for decay in decays:
                check_interpolation(initial, inspired, decay)
                count += 1
    for _ in range(8192):
        check_interpolation(from_bits(rng.randrange(0x4030000000000001)),
                            from_bits(rng.randrange(0x4030000000000001)),
                            from_bits(rng.randrange(0x3FF0000000000001)))
        count += 1

    source = (Path(__file__).resolve().parents[1] / "src/tables.rs").read_text()
    arrays = re.findall(r"half_times:\s*\[\s*([0-9][0-9.,\s]*)\]", source)
    half_times = [float(value) for array in arrays for value in array.split(",") if value.strip()]
    # Nitrogen for ZH-L16A and ZH-L16C, and helium for each.
    assert len(half_times) == 64, "Expected the four published 16-compartment tables"
    durations = [0.0, from_bits(1), from_bits(0x0010000000000000), 1.0, from_bits(0x7FEFFFFFFFFFFFFF)]
    durations += [from_bits(rng.randrange(0x7FF0000000000000)) for _ in range(128)]
    division_count = 0
    for half in half_times:
        for duration in durations:
            actual = -duration / half
            exact = -Q(duration) / Q(half)
            # Standard round-to-nearest bound, including subnormal results.
            budget = Q(1, 2**53) * abs(exact) + Q(1, 2**1075)
            assert math.isfinite(actual) and actual <= 0.0
            assert abs(Q(actual) - exact) <= budget
            division_count += 1
    check_coefficient_hypotheses(source)
    print(f"Checked {count} interpolation cases and {division_count} division cases with exact rationals.")
    print("Sampled contract checks only; no universal Rust/IEEE or libm error proof.")


if __name__ == "__main__":
    main()
