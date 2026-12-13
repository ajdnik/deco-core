#!/usr/bin/env python3
"""Generate the DecoTengu reference fixture for `tests/it/decotengu_parity.rs`.

DecoTengu (https://github.com/wrobell/decotengu, GPLv3+) is an independent
Python implementation of Bühlmann ZH-L16 with gradient factors. This script
runs it over a seeded corpus of dive profiles and records what it computes.
Only the numbers are committed; no DecoTengu code enters this repository, and
DecoTengu is not a dependency of the crate or of its tests.

Run it by hand when the corpus should change, not in CI:

    uv venv .venv && uv pip install --python .venv/bin/python decotengu==0.14.1
    .venv/bin/python -I tools/decotengu/generate.py > tests/it/fixtures/decotengu.json

The output is deterministic for a given seed and DecoTengu version.

# Matching conventions

DecoTengu is configured to use the same physics as deco-core, so that the
comparison measures the decompression algorithm rather than unit conventions:

- Coefficients: DecoTengu's own `ZH_L16C_GF` is the OSTC firmware variant
  (4 min first nitrogen compartment, 1.51 min first helium compartment, as
  deco-core's Variant A has, but with the C `a` column), and its `ZH_L16B_GF`
  uses the B `a` column. Neither matches deco-core. The tables
  below are deco-core's Variant A and Variant C, transcribed from
  `src/tables.rs`, and installed on DecoTengu's model class.
- Initial nitrogen: DecoTengu equilibrates surface tissues with 0.7902 nitrogen;
  deco-core uses the 0.79 fraction of its AIR constant. Set to 0.79.
- Water: DecoTengu's 0.09985 bar/m and 1.01325 bar surface are passed to
  `Environment::new` on the Rust side.
- Water vapour: both use 0.0627 bar.
- Rates: 20 m/min descent, 10 m/min ascent, 3 m stop grid, 3 m last stop.
- Gas switches: deco-core picks the richest gas whose MOD (ppO2 1.6, 1.0 bar
  surface convention, 0.3 m tolerance) covers the depth. DecoTengu takes an
  explicit switch depth, so each decompression gas is given the deepest 3 m
  grid depth deco-core would select it at.
"""

import json
import math
import random
import sys

from decotengu.engine import DecoTable, Engine
from decotengu.error import EngineError
from decotengu.flow import sender
from decotengu.model import DecoModelValidator, ZH_L16_GF

SEED = 20261212
PROFILES_PER_CATEGORY = 250

# Profiles past this runtime are redrawn. They are not dives anyone plans, and
# deco-core deliberately refuses any single stop of 600 minutes or more.
MAX_RUNTIME_MINUTES = 360

METER_TO_BAR = 0.09985
SURFACE_PRESSURE = 1.01325
MAX_PPO2_DECO = 1.6
GAS_SWITCH_TOLERANCE = 0.3
STOP_INTERVAL = 3.0

HE_HALF_TIMES = (
    1.88, 3.02, 4.72, 6.99, 10.21, 14.48, 20.53, 29.11,
    41.20, 55.19, 70.69, 90.34, 115.29, 147.42, 188.24, 240.03,
)
HE_A = (
    1.6189, 1.3830, 1.1919, 1.0458, 0.9220, 0.8205, 0.7305, 0.6502,
    0.5950, 0.5545, 0.5333, 0.5189, 0.5181, 0.5176, 0.5172, 0.5119,
)
HE_B = (
    0.4770, 0.5747, 0.6527, 0.7223, 0.7582, 0.7957, 0.8279, 0.8553,
    0.8757, 0.8903, 0.8997, 0.9073, 0.9122, 0.9171, 0.9217, 0.9267,
)


class DecoCoreA(ZH_L16_GF):
    """deco-core `Variant::A`."""
    START_P_N2 = 0.79
    N2_HALF_LIFE = (
        4.0, 8.0, 12.5, 18.5, 27.0, 38.3, 54.3, 77.0,
        109.0, 146.0, 187.0, 239.0, 305.0, 390.0, 498.0, 635.0,
    )
    N2_A = (
        1.2599, 1.0000, 0.8618, 0.7562, 0.6667, 0.5933, 0.5282, 0.4701,
        0.4187, 0.3798, 0.3497, 0.3223, 0.2971, 0.2737, 0.2523, 0.2327,
    )
    N2_B = (
        0.5050, 0.6514, 0.7222, 0.7725, 0.8125, 0.8434, 0.8693, 0.8910,
        0.9092, 0.9222, 0.9319, 0.9403, 0.9477, 0.9544, 0.9602, 0.9653,
    )
    # Compartment 1: helium goes with the 4.0 minute nitrogen half-time.
    HE_HALF_LIFE = (1.51,) + HE_HALF_TIMES[1:]
    HE_A = (1.7424,) + HE_A[1:]
    HE_B = (0.4245,) + HE_B[1:]


class DecoCoreC(ZH_L16_GF):
    """deco-core `Variant::C`."""
    START_P_N2 = 0.79
    N2_HALF_LIFE = (
        5.0, 8.0, 12.5, 18.5, 27.0, 38.3, 54.3, 77.0,
        109.0, 146.0, 187.0, 239.0, 305.0, 390.0, 498.0, 635.0,
    )
    N2_A = (
        1.1696, 1.0000, 0.8618, 0.7562, 0.6200, 0.5043, 0.4410, 0.4000,
        0.3750, 0.3500, 0.3295, 0.3065, 0.2835, 0.2610, 0.2480, 0.2327,
    )
    N2_B = (
        0.5578, 0.6514, 0.7222, 0.7825, 0.8126, 0.8434, 0.8693, 0.8910,
        0.9092, 0.9222, 0.9319, 0.9403, 0.9477, 0.9544, 0.9602, 0.9653,
    )
    HE_HALF_LIFE = HE_HALF_TIMES
    HE_A = HE_A
    HE_B = HE_B


VARIANTS = {"A": DecoCoreA, "C": DecoCoreC}

DECO_GASES = {
    "EAN50": (50, 0),
    "EAN80": (80, 0),
    "OXYGEN": (100, 0),
    "EAN36": (36, 0),
}


def mod(o2_percent):
    """deco-core's `Gas::max_operating_depth` with its 1.0 bar convention."""
    return (MAX_PPO2_DECO / (o2_percent / 100.0) - 1.0) / METER_TO_BAR


def switch_depth(o2_percent):
    """Deepest stop-grid depth deco-core would select this gas at."""
    limit = mod(o2_percent) + GAS_SWITCH_TOLERANCE + 1e-9
    return int(math.floor(limit / STOP_INTERVAL) * STOP_INTERVAL)


class NonZeroStops(DecoTable):
    """A decompression table that leaves out zero-length stops."""

    def append(self, depth, time):
        if time > 0:
            super().append(depth, time)


class AlignedEngine(Engine):
    """DecoTengu with two conventions changed to match deco-core.

    - DecoTengu holds every stop from the first one down for at least one
      minute. deco-core holds a stop only while the ceiling requires it, so a
      stop the ceiling has already cleared takes no time. Here a stop the diver
      may leave on arrival takes no time either.
    - The depth DecoTengu anchors GF Low to (the first stop of the staged
      ascent) is recorded, so the Rust side can pin its own anchor there.
    """

    def __init__(self):
        super().__init__()
        self.deco_table = NonZeroStops()
        self.gf_anchor = None

    def _deco_stops(self, step, stages):
        self.gf_anchor = self._to_depth(step.abs_p)
        return super()._deco_stops(step, stages)

    def _deco_stop(self, step, next_time, gas, gf):
        if self._can_ascend(step.abs_p, next_time, step.data, gf):
            return step
        return super()._deco_stop(step, next_time, gas, gf)


def make_engine(cls, profile):
    engine = cls()
    model = VARIANTS[profile["variant"]]()
    model.gf_low = profile["gf_low"]
    model.gf_high = profile["gf_high"]
    engine.model = model

    o2, he = profile["bottom_gas"]
    engine.add_gas(0, o2, he)
    for name in profile["deco_gases"]:
        g_o2, g_he = DECO_GASES[name]
        engine.add_gas(switch_depth(g_o2), g_o2, g_he)
    # DecoTengu's own invariant checker, as `decotengu.create()` installs it.
    engine.calculate = sender(engine.calculate, DecoModelValidator(engine))
    return engine


def simulate(engine, profile):
    steps = list(engine.calculate(profile["depth"], profile["bottom_time"]))
    final = steps[-1]
    assert abs(final.abs_p - SURFACE_PRESSURE) < 1e-9, final
    return steps, {
        "stops": [[s.depth, s.time] for s in engine.deco_table],
        "runtime": final.time,
    }


def run(profile):
    native = make_engine(Engine, profile)
    steps, native_schedule = simulate(native, profile)

    bottom = next(s for s in steps if s.phase == "const")
    assert abs(bottom.time - profile["bottom_time"]) < 1e-9, bottom

    aligned = make_engine(AlignedEngine, profile)
    _, aligned_schedule = simulate(aligned, profile)
    aligned_schedule["gf_anchor"] = aligned.gf_anchor

    return {
        "bottom_tissues": {
            "n2": [p_n2 for p_n2, _ in bottom.data.tissues],
            "he": [p_he for _, p_he in bottom.data.tissues],
        },
        "native": native_schedule,
        "aligned": aligned_schedule,
    }


def bottom_gas_for(rng, category, depth):
    if category == "air":
        return (21, 0)
    if category == "nitrox":
        # Richest whole-percent nitrox within ppO2 1.4 at depth, minus a margin.
        best = int(1.4 / (SURFACE_PRESSURE + depth * METER_TO_BAR) * 100)
        return (rng.randint(22, max(22, min(40, best))), 0)
    # Trimix: normoxic or hypoxic, helium chosen for a plausible END.
    o2 = min(21, int(1.3 / (SURFACE_PRESSURE + depth * METER_TO_BAR) * 100))
    o2 = max(10, o2)
    he = rng.randint(20, min(70, 100 - o2 - 10))
    return (o2, he)


def make_profile(rng, index, category):
    variant = rng.choice(["A", "C"])
    gf_low = rng.choice([0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.85, 1.0])
    gf_high = rng.choice([g for g in (0.6, 0.7, 0.75, 0.8, 0.85, 0.9, 1.0) if g >= gf_low])

    if category in ("air", "nitrox"):
        depth = rng.randint(12, 45)
    else:
        depth = rng.randint(40, 90)
    descent = depth / 20.0
    bottom_time = rng.randint(max(5, math.ceil(descent) + 1), 90 if depth < 30 else 50)

    deco_gases = []
    if category == "multigas":
        options = [["EAN50"], ["OXYGEN"], ["EAN50", "OXYGEN"], ["EAN36", "EAN80"],
                   ["EAN36", "EAN50", "OXYGEN"]]
        deco_gases = [g for g in rng.choice(options) if switch_depth(DECO_GASES[g][0]) < depth]

    return {
        "id": f"{category}-{index:03d}",
        "category": category,
        "variant": variant,
        "gf_low": gf_low,
        "gf_high": gf_high,
        "depth": depth,
        "bottom_time": bottom_time,
        "bottom_gas": list(bottom_gas_for(rng, category, depth)),
        "deco_gases": deco_gases,
    }


def main():
    rng = random.Random(SEED)
    cases = []
    rejected = []
    for category in ("air", "nitrox", "trimix", "multigas"):
        for i in range(PROFILES_PER_CATEGORY):
            while True:
                profile = make_profile(rng, i, category)
                try:
                    profile["expected"] = run(profile)
                except EngineError as error:
                    # DecoTengu's validator rejected DecoTengu's own schedule,
                    # so there is no reference answer. Redraw, and keep count.
                    rejected.append({k: profile[k] for k in profile if k != "id"} | {"error": str(error)})
                    continue
                if profile["expected"]["native"]["runtime"] <= MAX_RUNTIME_MINUTES:
                    break
            cases.append(profile)

    json.dump(
        {
            "generator": "tools/decotengu/generate.py",
            "decotengu_version": "0.14.1",
            "seed": SEED,
            "rejected_by_decotengu": rejected,
            "meter_to_bar": METER_TO_BAR,
            "surface_pressure": SURFACE_PRESSURE,
            "descent_rate": 20.0,
            "ascent_rate": 10.0,
            "deco_gas_switch_depths": {
                name: switch_depth(o2) for name, (o2, _) in DECO_GASES.items()
            },
            "cases": cases,
        },
        sys.stdout,
        separators=(",", ":"),
    )
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
