"""Check that the Lean fixed-point model and the Rust source agree on their data.

Run from anywhere: python3 verification/check_fixed_model.py

- The constants in `DecoSpec/FixedTables.lean` are the ones in
  `src/fixed_tables.rs`, and the water vapour pressure is the one in `src`.
- The published coefficients meet what the Lean ceiling theorems assume of them:
  `Coefficients` in `DecoSpec/FixedModel.lean`, the difference between a
  compartment's two gases, and the half-times of `SiteOK`.
- The two oxygen limit tables in `DecoSpec/FixedOxygenLimit.lean` are the ones in
  `src/oxygen.rs`.
- Sampled uptakes, logarithms, powers, oxygen doses and CNS limits, computed with the integer operations of the Lean model, are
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
                                 ("invFactorial", "INV_FACTORIAL", 11),
                                 ("invInteger", "INV_INTEGER", 10),
                                 ("otuExponentFx", "OTU_EXPONENT", 1),
                                 ("cnsFallFx", "CNS_FALL_FRACTION", 1)]:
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


def check_limits() -> dict[str, list[tuple[int, int]]]:
    """The oxygen limit tables, in millibar and minutes."""
    rust = (ROOT / "src/oxygen.rs").read_text()
    lean = (LEAN / "FixedOxygenLimit.lean").read_text()
    found = {}
    for ours, theirs in [("cnsNodes", "CNS_LIMITS"), ("dailyNodes", "DAILY_LIMITS")]:
        a = re.search(rf"^def {ours} : .*? :=(.*?)\n\n", lean, re.S | re.M)
        b = re.search(rf"const {theirs}: .*? = \[(.*?)\];", rust, re.S)
        assert a and b, f"expected {ours} and {theirs}"
        rows = [tuple(map(int, row)) for row in re.findall(r"\((\d+), (\d+)\)", a.group(1))]
        assert rows == [tuple(map(int, row)) for row in
                        re.findall(r"node\((\d+), (\d+)\)", b.group(1))], f"{ours} differs"
        assert len(rows) == 11, f"{ours} has {len(rows)} entries"
        found[ours] = rows
    return found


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
    assert len(found) == 5, "expected five published tables"
    return found


def check_coefficients() -> None:
    found = tables()
    for half_times, a, b in found.values():
        assert all(60000 <= h <= 2**26 for h in half_times)
        assert all(Q(1, 5) <= x <= Q(9, 5) for x in a)
        assert all(Q(21, 50) <= x <= Q(49, 50) for x in b)
    for nitrogen, helium in [("ZH_L16A_N2", "ZH_L16A_HE"), ("ZH_L16B_N2", "ZH_L16_HE"),
                             ("ZH_L16C_N2", "ZH_L16_HE")]:
        (_, a_n, b_n), (_, a_he, b_he) = found[nitrogen], found[helium]
        assert all(abs(x - y) <= Q(1, 2) for x, y in zip(a_he, a_n)), (nitrogen, helium)
        assert all(abs(x - y) <= Q(1, 10) for x, y in zip(b_he, b_n)), (nitrogen, helium)


class Model:
    """The definitions of the Lean kernels, name for name."""

    def __init__(self, constants: dict[str, list[int]]):
        self.ln2, self.inv_ln2 = constants["ln2Fx"][0], constants["invLn2Fx"][0]
        self.nodes, self.inverses = constants["nodeUptake"], constants["invFactorial"]
        self.integers = constants["invInteger"]
        self.otu_exponent, self.fall = constants["otuExponentFx"][0], constants["cnsFallFx"][0]

    @staticmethod
    def horner(y: int, coefficients: list[int]) -> int:
        tail = 0
        for c in reversed(coefficients):
            assert tail <= c, "a subtraction in the series would wrap"
            tail = y * (c - tail) >> 64
        return tail

    def uptake(self, t: int, h: int) -> int:
        whole, part = divmod(t * ((2**64 - 1) // h), 2**64)
        within = self.within(part)
        return 2**64 - 1 - ((2**64 - 1 - within) >> whole) if whole else within

    def within(self, part: int) -> int:
        node = self.nodes[part >> 59]
        y = (part % 2**59) * self.ln2 >> 64
        step = y - (y * self.horner(y, self.inverses[:7]) >> 64)
        return step if node == 0 else node + ((2**64 - node) * step >> 64)

    @staticmethod
    def scale(value: int, fraction: int) -> int:
        magnitude = (abs(value) * fraction + 2**63) >> 64
        return magnitude if value >= 0 else -magnitude

    def log2(self, value: int) -> int:
        size = value.bit_length()
        m = value << (64 - size)
        node, reduced = 0, m
        for bit in (16, 8, 4, 2, 1):
            divided = m * (2**64 - self.nodes[node + bit]) >> 64
            if divided >= 2**63:
                node, reduced = node + bit, divided
        z = 2 * reduced - 2**64
        natural = z - (z * self.horner(z, self.integers) >> 64)
        part = natural + (natural * self.inv_ln2 >> 64)
        return (size - 33) * 2**56 + node * 2**51 + (part >> 8)

    def exp2(self, power: int) -> int:
        above, part = power >> 56, (power % 2**56) << 8
        below = 0
        if part:
            above, below = above + 1, 2**64 - part
        scaled = 2**63 - self.within(below) // 2
        if above > 31:
            return 2 * scaled if above == 32 and below else 2**64 - 1
        return scaled if above == 31 else ((scaled >> (30 - above)) + 1) // 2

    def dose(self, excess: int, t: int) -> int:
        rate = self.exp2(self.scale(self.log2(excess) - 7 * 2**56, self.otu_exponent))
        return min(t * rate * 2**8 // 60000, 2**63 - 1)

    @staticmethod
    def millibar(mb: int) -> int:
        return (mb * 2**40 + 500) // 1000

    def limit(self, nodes: list[tuple[int, int]], p: int) -> int:
        if p <= self.millibar(nodes[0][0]):
            return 60000 * nodes[0][1]
        for (b0, m0), (b1, m1) in zip(nodes, nodes[1:]):
            low, high = self.millibar(b0), self.millibar(b1)
            if p <= high:
                shift = max((high - low).bit_length() - 32, 0)
                share = min((((p - low) << 64) >> shift) // ((high - low) >> shift), 2**64 - 1)
                return 60000 * m0 + self.scale(60000 * (m1 - m0), 2**64 - 1 if p == high else share)
        return 60000 * nodes[-1][1]

    def clock_limit(self, nodes: list[tuple[int, int]], p: int) -> int:
        end = self.millibar(nodes[-1][0])
        if p <= end:
            return self.limit(nodes, p)
        steps = min(p - end, 2 * 2**40) * 2**16
        left = self.exp2(-(steps * 14 + self.scale(steps, self.fall)))
        return max((2700000 * left + 2**31) >> 32, 1000)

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


def real_limit(nodes: list[tuple[int, int]], bar: D) -> D:
    """A limit table in milliseconds, in straight lines between entries."""
    x = bar * 1000
    if x <= nodes[0][0]:
        return D(60000 * nodes[0][1])
    for (b0, m0), (b1, m1) in zip(nodes, nodes[1:]):
        if x <= b1:
            return 60000 * (m0 + (m1 - m0) * (x - b0) / (b1 - b0))
    return D(60000 * nodes[-1][1])


def check_oxygen(model: Model, limits: dict[str, list[tuple[int, int]]]) -> int:
    rng = random.Random(SEED)
    log = lambda x: x.ln() / LN2
    values = [1, 2, 3, 2**32, 2**64 - 1] + [2**32 * 2**k // 2**5 + d for k in (0, 1, 9)
                                            for d in (-1, 1)]
    values += [int(2 ** rng.uniform(0, 64)) for _ in range(SAMPLES // 4)]
    for v in values:
        assert abs(D(model.log2(v)) - log(D(v) / 2**32) * 2**56) <= D(17) / 16, ("log2", v)
    for _ in range(SAMPLES // 4):
        p = rng.randrange(-60 * 2**56, 31 * 2**56)
        real = (D(p) / 2**56 * LN2).exp()
        assert abs(D(model.exp2(p)) / 2**32 - real) <= D(2) ** -33 + real / 2**60, ("exp2", p)
    nodes = limits["cnsNodes"]
    pressures = [model.millibar(mb) + d for mb, _ in nodes for d in (-1, 0, 1)]
    pressures += [2**39 + 1, 2**39 + 2, 16 * 2**40]
    pressures += [rng.randrange(2**39 + 1, 2**42) for _ in range(SAMPLES // 4)]
    end, fall = D(8) / 5, 10 * (D(8) / 3).ln()
    for p in pressures:
        # The real pressure may be off by 2^-38 bar, which is four steps.
        bar = (D(p) + D(rng.uniform(-4, 4))) / 2**40
        for name in limits:
            assert abs(model.limit(limits[name], p) - real_limit(limits[name], bar)) <= D("0.6"), (
                name, p)
        real = real_limit(nodes, bar) if bar <= end else max(
            D(1000), 2700000 * (-(bar - end) * fall).exp())
        assert abs(model.clock_limit(nodes, p) - real) <= 1, ("clock limit", p)
        t = int(2 ** rng.uniform(0, 28))
        minutes, excess = D(t) / 60000, max(bar - D("0.5"), D(0))
        dose = minutes * (2 * excess) ** D("0.83") if excess else D(0)
        assert abs(D(model.dose(p - 2**39, t)) / 2**40 - dose) <= (
            D(2) ** -40 + minutes / 2**30), ("dose", p, t)
    return len(values) + SAMPLES // 4 + len(pressures)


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
    count = len(rows)
    for name, kernel in [("LOG2", model.log2), ("EXP2", model.exp2)]:
        body = re.search(rf"{name}: .*? = &?\[(.*?)\n\];", source, re.S)
        assert body, f"expected the {name} vectors"
        pairs = [tuple(map(int, row)) for row in re.findall(r"\((-?\d+), (-?\d+)\)", body.group(1))]
        assert pairs, f"no {name} vectors"
        for argument, expected in pairs:
            error = abs(kernel(argument) - expected)
            assert error <= (2 if name == "LOG2" else 1 + (expected >> 60)), (name, argument, error)
        count += len(pairs)
    return count


def main() -> None:
    model = Model(check_constants())
    check_vapour()
    check_coefficients()
    limits = check_limits()
    sampled = check_kernels(model) + check_oxygen(model, limits)
    vectors = check_vectors(model)
    print(f"Lean constants and oxygen limits match the Rust source; published coefficients meet "
          f"the theorems' assumptions; {sampled} sampled kernels and {vectors} test vectors are within bounds.")


if __name__ == "__main__":
    main()
