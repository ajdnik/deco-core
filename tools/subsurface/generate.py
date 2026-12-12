#!/usr/bin/env python3
"""Profiles for, and fixture from, the Subsurface cross-check.

Subsurface (https://github.com/subsurface/subsurface, GPL-2.0) is the most
widely used open-source dive planner. `run.sh` builds it in a container and runs
its Bühlmann planner over the profiles this script writes; this script then
turns the results into `tests/it/fixtures/subsurface.json`. Only the numbers are
committed. See `run.sh` for the whole procedure.

    python3 -I tools/subsurface/generate.py profiles > profiles.json
    python3 -I tools/subsurface/generate.py merge profiles.json results.json \
        > tests/it/fixtures/subsurface.json

# Conventions

The harness (`testoracle.cpp`) configures Subsurface to match deco-core where
it can: one 9 m/min ascent rate (Subsurface's default, exactly 150 mm/s), a
3 m last stop, no time spent switching gas, and ppO2 1.6 for decompression
gases. Its seawater (salinity 10300, 9.897 m/bar) and 1013 mbar surface are
reproduced on the Rust side, as in `tests/it/subsurface_parity.rs`. Subsurface
only implements ZH-L16C, so every profile uses Variant C.

The descent is described to Subsurface as a waypoint at 18 m/min, its default
descent rate, rounded down to whole seconds the way its own tests do.
"""

import json
import math
import random
import sys

SEED = 20261213
CANDIDATES_PER_CATEGORY = 420
PROFILES_PER_CATEGORY = 250
MAX_RUNTIME_MINUTES = 360
DESCENT_MM_PER_MIN = 18000

# Seawater as Subsurface computes it, for picking breathable bottom gases.
SURFACE_BAR = 1.013
BAR_PER_M = 10300 * 0.981 / 100000

DECO_GASES = {
    "EAN50": [50, 0],
    "EAN80": [80, 0],
    "OXYGEN": [100, 0],
    "EAN36": [36, 0],
}

# Approximate switch depths, only to leave out gases that could not be used.
SWITCH_DEPTH = {"EAN36": 33, "EAN50": 21, "EAN80": 9, "OXYGEN": 6}


def ambient(depth):
    return SURFACE_BAR + depth * BAR_PER_M


def bottom_gas_for(rng, category, depth):
    if category == "air":
        return [21, 0]
    if category == "nitrox":
        best = int(1.4 / ambient(depth) * 100)
        return [rng.randint(22, max(22, min(40, best))), 0]
    o2 = max(10, min(21, int(1.3 / ambient(depth) * 100)))
    he = rng.randint(20, min(70, 100 - o2 - 10))
    return [o2, he]


def make_profile(rng, index, category):
    gf_low = rng.choice([20, 30, 40, 50, 60, 70, 85, 100])
    gf_high = rng.choice([g for g in (60, 70, 75, 80, 85, 90, 100) if g >= gf_low])
    depth = rng.randint(12, 45) if category in ("air", "nitrox") else rng.randint(40, 90)
    droptime = depth * 1000 * 60 // DESCENT_MM_PER_MIN
    bottom_time = rng.randint(max(5, math.ceil(droptime / 60) + 1), 90 if depth < 30 else 50)

    deco_gases = []
    if category == "multigas":
        options = [["EAN50"], ["OXYGEN"], ["EAN50", "OXYGEN"], ["EAN36", "EAN80"],
                   ["EAN36", "EAN50", "OXYGEN"]]
        deco_gases = [g for g in rng.choice(options) if SWITCH_DEPTH[g] < depth]

    return {
        "id": f"{category}-{index:03d}",
        "category": category,
        "gf_low": gf_low,
        "gf_high": gf_high,
        "depth": depth,
        "droptime_s": droptime,
        "bottom_time": bottom_time,
        "bottom_gas": bottom_gas_for(rng, category, depth),
        "deco_gas_names": deco_gases,
        "deco_gases": [DECO_GASES[g] for g in deco_gases],
    }


def profiles():
    rng = random.Random(SEED)
    out = []
    for category in ("air", "nitrox", "trimix", "multigas"):
        for i in range(CANDIDATES_PER_CATEGORY):
            out.append(make_profile(rng, i, category))
    json.dump(out, sys.stdout, separators=(",", ":"))
    sys.stdout.write("\n")


def merge(profiles_path, results_path):
    with open(profiles_path) as f:
        candidates = json.load(f)
    with open(results_path) as f:
        results = {r["id"]: r for r in json.load(f)}

    cases = []
    for category in ("air", "nitrox", "trimix", "multigas"):
        kept = 0
        for profile in candidates:
            if profile["category"] != category or kept == PROFILES_PER_CATEGORY:
                continue
            result = results[profile["id"]]
            # Planner errors and day-long schedules are not dives anyone plans.
            if result["error"] != 0 or result["runtime_s"] > MAX_RUNTIME_MINUTES * 60:
                continue
            case = dict(profile)
            case["deco_gases"] = case.pop("deco_gas_names")
            case["expected"] = {
                "stops": [[d / 1000.0, s] for d, s in result["stops"]],
                "runtime_s": result["runtime_s"],
                "gf_low_pressure_bar": result["gf_low_pressure_bar"],
            }
            cases.append(case)
            kept += 1
        assert kept == PROFILES_PER_CATEGORY, (category, kept)

    json.dump(
        {
            "generator": "tools/subsurface/generate.py",
            "subsurface_commit": "a156ece900edc21e7d5f78f059e9d3935a29f8b7",
            "seed": SEED,
            "salinity": 10300,
            "surface_pressure_mbar": 1013,
            "ascent_rate_m_per_min": 9.0,
            "cases": cases,
        },
        sys.stdout,
        separators=(",", ":"),
    )
    sys.stdout.write("\n")


if __name__ == "__main__":
    if sys.argv[1:2] == ["profiles"]:
        profiles()
    elif sys.argv[1:2] == ["merge"] and len(sys.argv) == 4:
        merge(sys.argv[2], sys.argv[3])
    else:
        sys.exit(__doc__)
