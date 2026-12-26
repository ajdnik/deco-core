"""Check that the Lean fixed-point model and the Rust source agree on their data.

Run from anywhere: python3 verification/check_fixed_model.py

- The constants in `DecoSpec/FixedTables.lean` are the ones in
  `src/fixed_tables.rs`, and the water vapour pressure is the one in `src`.
- The published coefficients meet what the Lean ceiling theorems assume of them:
  `Coefficients` in `DecoSpec/FixedModel.lean`, the difference between a
  compartment's two gases, and the half-times of `SiteOK`.
- Sampled uptakes, computed with the integer operations of the Lean model, are
  within the bounds the theorems state and equal the Rust test vectors to the
  tolerance the Rust tests use.

The samples guard the reading of the theorems. They prove nothing, and they do
not run the Rust code. Only Python's standard library is needed.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from pathlib import Path
import random
import re

getcontext().prec = 80
ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "verification/lean/DecoSpec"
LN2 = D(2).ln()
SEED = 734219
SAMPLES = 4000


def integers(text: str) -> list[int]:
    """Every integer literal, with Rust's digit separators."""
    return [int(t.replace("_", ""), 0) for t in re.findall(r"0x[0-9a-fA-F_]+|\d[\d_]*", text)]


def rust_constant(source: str, name: str) -> list[int]:
    found = re.search(rf"const {name}: (?:u64|\[u64; \d+\]) = (.*?);", source, re.S)
    assert found, f"src/fixed_tables.rs has no {name}"
    return integers(found.group(1))


def lean_constant(source: str, name: str) -> list[int]:
    found = re.search(rf"^def {name} : \S+(?: ℕ)? :=(.*?)\n\n", source, re.S | re.M)
    assert found, f"FixedTables.lean has no {name}"
    return integers(found.group(1))


def check_constants() -> dict[str, list[int]]:
    rust = (ROOT / "src/fixed_tables.rs").read_text()
    lean = (LEAN / "FixedTables.lean").read_text()
    values = {}
    for ours, theirs, length in [("ln2Fx", "LN_2", 1), ("invLn2Fx", "INV_LN_2_FRACTION", 1),
                                 ("nodeUptake", "NODE_UPTAKE", 32),
                                 ("invFactorial", "INV_FACTORIAL", 11)]:
        values[ours] = lean_constant(lean, ours)
        assert len(values[ours]) == length, f"{ours} has {len(values[ours])} entries"
        assert values[ours] == rust_constant(rust, theirs), f"{ours} differs from {theirs}"
    return values


def check_vapour() -> None:
    lean = re.search(r"def vapourFx : ℤ := (\d+)", (LEAN / "FixedPressure.lean").read_text())
    rust = re.search(r"WATER_VAPOUR: Bar = Bar::from_microbar\(([\d_]+)\)",
                     "\n".join(p.read_text() for p in sorted((ROOT / "src").glob("*.rs"))))
    assert lean and rust, "expected one water vapour pressure in each language"
    microbar = int(rust.group(1).replace("_", ""))
    assert int(lean.group(1)) == round(Q(microbar * 2**40, 10**6)), "water vapour differs"


def tables() -> dict[str, tuple[list[int], list[Q], list[Q]]]:
    """Half-times in milliseconds, `a` in bar and `b`, as published."""
    source = (ROOT / "src/tables.rs").read_text()
    found = {}
    for name, body in re.findall(r"pub static (\w+): GasTable = GasTable::published\((.*?)\n\);",
                                 source, re.S):
        rows = [integers(row) for row in re.findall(r"\[(.*?)\]", body, re.S)]
        assert [len(row) for row in rows] == [16, 16, 16], name
        found[name] = ([h * 600 for h in rows[0]], [Q(a, 10**4) for a in rows[1]],
                       [Q(b, 10**4) for b in rows[2]])
    assert len(found) == 4, "expected four published tables"
    return found


def check_coefficients() -> None:
    found = tables()
    for half_times, a, b in found.values():
        assert all(60000 <= h <= 2**26 for h in half_times)
        assert all(Q(1, 5) <= x <= Q(9, 5) for x in a)
        assert all(Q(21, 50) <= x <= Q(49, 50) for x in b)
    for nitrogen, helium in [("ZH_L16A_N2", "ZH_L16A_HE"), ("ZH_L16C_N2", "ZH_L16_HE")]:
        (_, a_n, b_n), (_, a_he, b_he) = found[nitrogen], found[helium]
        assert all(abs(x - y) <= Q(1, 2) for x, y in zip(a_he, a_n)), (nitrogen, helium)
        assert all(abs(x - y) <= Q(1, 10) for x, y in zip(b_he, b_n)), (nitrogen, helium)


class Model:
    """The definitions of FixedUptake.lean and FixedRamp.lean, name for name."""

    def __init__(self, constants: dict[str, list[int]]):
        self.ln2, self.inv_ln2 = constants["ln2Fx"][0], constants["invLn2Fx"][0]
        self.nodes, self.inverses = constants["nodeUptake"], constants["invFactorial"]

    @staticmethod
    def horner(y: int, coefficients: list[int]) -> int:
        tail = 0
        for c in reversed(coefficients):
            assert tail <= c, "a subtraction in the series would wrap"
            tail = y * (c - tail) >> 64
        return tail

    def uptake(self, t: int, h: int) -> int:
        whole, part = divmod(t * ((2**64 - 1) // h), 2**64)
        node = self.nodes[part >> 59]
        y = (part % 2**59) * self.ln2 >> 64
        step = y - (y * self.horner(y, self.inverses[:7]) >> 64)
        within = step if node == 0 else node + ((2**64 - node) * step >> 64)
        return 2**64 - 1 - ((2**64 - 1 - within) >> whole) if whole else within

    def ramp(self, t: int, h: int) -> int:
        count = t * ((2**64 - 1) // h)
        if count < 2**62:
            return self.horner(count * self.ln2 >> 64, self.inverses)
        x = self.uptake(t, h) * h
        lag = x + (x * self.inv_ln2 >> 64)
        shift = max(t.bit_length() - 32, 0)
        return 2**64 - 1 - (lag >> shift) // (t >> shift)


def check_kernels(model: Model) -> int:
    rng = random.Random(SEED)
    half_times = sorted({h for table in tables().values() for h in table[0]})
    cases = [(t, h) for h in half_times for t in (1, 1000, h // 4 - 1, h // 4 + 1, h, 40 * h)]
    cases += [(int(2 ** rng.uniform(0, 40)), rng.choice(half_times)) for _ in range(SAMPLES)]
    for t, h in cases:
        x = LN2 * t / h
        uptake = 1 - (-x).exp()
        one = D(2) ** 64
        assert abs(model.uptake(t, h) - uptake * one) <= t + 8, ("uptake", t, h)
        assert abs(model.ramp(t, h) - (1 - uptake / x) * one) <= 7 * t + 70, ("ramp", t, h)
    return len(cases)


def check_vectors(model: Model) -> int:
    """The Rust unit tests hold the compiled kernels to the same vectors."""
    source = (ROOT / "tests/fixed_vectors/vectors.rs").read_text()
    body = re.search(r"KINETICS: .*? = &?\[(.*?)\n\];", source, re.S)
    assert body, "expected the kinetics vectors"
    rows = [integers(row) for row in re.findall(r"\((.*?)\)", body.group(1), re.S)]
    assert rows and all(len(row) == 4 for row in rows)
    for t, h, uptake, ramp in rows:
        assert abs(model.uptake(t, h) - uptake) <= 64 + (uptake >> 36), ("uptake", t, h)
        assert abs(model.ramp(t, h) - ramp) <= 1 << 28, ("ramp", t, h)
    return len(rows)


def main() -> None:
    model = Model(check_constants())
    check_vapour()
    check_coefficients()
    sampled, vectors = check_kernels(model), check_vectors(model)
    print(f"Lean constants match the Rust source; published coefficients meet the theorems' "
          f"assumptions; {sampled} sampled kernels and {vectors} test vectors are within bounds.")


if __name__ == "__main__":
    main()
