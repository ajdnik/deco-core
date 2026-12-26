"""Recreate the checked-in seed corpus; no third-party Python packages needed."""

import json
from pathlib import Path
import struct

ROOT = Path(__file__).parent / "seeds"


def seed(target, name, data):
    folder = ROOT / target
    folder.mkdir(parents=True, exist_ok=True)
    (folder / name).write_bytes(data)


def word(value):
    return struct.pack("<H", value)


def model(variant=1, low=40, high=85, altitude=0):
    return bytes([variant, low, high]) + word(altitude)


def command(operation, depth, minutes, gas):
    return bytes([operation]) + word(round(depth * 100)) + word(round(minutes * 100)) + bytes([gas])


# Raw steps, the same three for every type under test: 2^40 to a bar, 10^6 to a
# metre, 1000 to a second and 2^31 to a whole gas.
BAR, METER, SECOND, WHOLE = 1 << 40, 10**6, 1000, 1 << 31


def bar(value):
    return round(value * BAR)


def share(value):
    return round(value * WHOLE)


for name, values in {
    "trimix": (share(0.21), share(0.35), 90 * SECOND),
    "whole-gas": (share(0.25), share(0.75), 0),
    "loaded": (40 * METER, 1500 * SECOND, 132 * SECOND),
    "pressures": (bar(4), bar(1.3), 1500 * SECOND),
    "highest-pressure": (bar(16), bar(16), 60 * SECOND),
    "over-the-highest": (bar(16) + 1, bar(16) + 1, 60 * SECOND),
    "zero": (0, 0, 0),
    "negative": (-1, -1, -1),
    "largest": (2**63 - 1, 2**63 - 1, 2**63 - 1),
    "smallest": (-(2**63), -(2**63), -(2**63)),
    "one-step": (1, 1, 1),
    "vapour": (68_939_379_062, METER, 0),
}.items():
    seed("validation", name, struct.pack("<qqq", *values) + bytes([3]))

seed("dive_sequence", "air-decompression", model() + b"".join([
    command(1, 40, 4, 0), command(0, 40, 25, 0),
    command(4, 0, 0, 0), command(1, 18, 2.2, 0),
    command(0, 18, 5, 1), command(2, 0, 90, 0), command(6, 30, 0, 0),
]))
seed("dive_sequence", "trimix-altitude", model(0, 30, 70, 2400) + b"".join([
    command(1, 79, 6, 3), command(0, 79, 30, 3),
    command(3, 48, 153, 0), command(1, 21, 5.8, 3),
    command(0, 21, 10, 1), command(0, 6, 20, 2),
]))
# Operations 7 to 15: pressure samples, a rebreather loop, time out of the
# water on oxygen and in a cabin, a move to another site, a new day's OTU
# count, and the supersaturation readouts.
seed("dive_sequence", "loop-and-pressure", model(1, 50, 80) + b"".join([
    command(10, 60, 3, 3), command(9, 60, 25, 3),
    command(15, 30, 0, 0), command(10, 21, 4, 3),
    command(8, 9, 1.2, 1), command(7, 6, 10, 2),
    command(11, 0, 30, 2), command(14, 0, 0, 0),
    command(12, 50, 120, 0), command(13, 40, 0, 0),
    command(6, 18, 0, 0), command(0, 18, 30, 0),
]))
seed("dive_sequence", "rejected-update", model() + command(5, 0, 0, 0) + struct.pack("<qq", -1, 60 * SECOND))


def planner(depth, minutes, gas=0, budget=1024, capacity=32, last_stop=None):
    # Header, bottom profile, start-at-bottom flag, budget, five settings,
    # three ascent gases (air/EAN50/oxygen), output capacity.
    settings = bytes([3, 3, 3])
    settings += bytes([3]) if last_stop is None else bytes([0]) + struct.pack("<q", last_stop * METER)
    settings += bytes([3])
    return (model() + word(round(depth * 100)) + word(round(minutes * 100))
            + bytes([gas, 0]) + word(budget) + settings + bytes([3, 0, 1, 2, capacity]))


seed("planner", "air-decompression", planner(40, 25))
seed("planner", "trimix", planner(79, 30, gas=3))
seed("planner", "small-buffer", planner(40, 25, capacity=0))
seed("planner", "short-budget", planner(40, 25, budget=1))
seed("planner", "deep-last-stop", planner(30, 25, last_stop=12))
seed("planner", "direct-ascent", planner(10, 0))


def json_seed(name, value):
    seed("persistence", name + ".json", (json.dumps(value, separators=(",", ":")) + "\n").encode())


json_seed("gas", {"o2": share(0.15), "he": share(0.45)})
json_seed("invalid-gas", {"o2": share(0.8), "he": share(0.8)})
json_seed("gradient", {"low": share(0.4), "high": share(0.85)})
json_seed("invalid-gradient", {"low": WHOLE + 1, "high": share(0.85)})
json_seed("environment", {"surface_pressure": bar(1.01325), "meters_per_bar": 10 * METER})
json_seed("invalid-environment", {"surface_pressure": 0, "meters_per_bar": 10 * METER})
json_seed("rebreather", {"setpoint": bar(1.3), "diluent": {"o2": share(0.15), "he": share(0.45)}})
json_seed("invalid-rebreather", {"setpoint": 0, "diluent": {"o2": share(0.21), "he": 0}})
json_seed("oxygen", {"cns_fraction": bar(0.25), "otu": bar(30)})
json_seed("invalid-oxygen", {"cns_fraction": -1, "otu": 0})
tissues = {"n2": [bar(0.7509345)] * 16, "he": [0] * 16}
json_seed("tissues", tissues)
json_seed("invalid-tissues", {"n2": [-1] * 16, "he": [0] * 16})
snapshot = {
    "version": 2, "tissues": tissues,
    "oxygen": {"cns_fraction": 0, "otu": 0},
    "environment": {"surface_pressure": bar(1.01325), "meters_per_bar": 10 * METER},
    "variant": "C", "gradient_factors": {"low": share(0.4), "high": share(0.85)},
    "gradient_reference": None,
}
json_seed("snapshot", snapshot)
json_seed("unsupported-version", dict(snapshot, version=1))
json_seed("invalid-reference", dict(snapshot, gradient_reference=bar(0.5)))
json_seed("tension-over-range", dict(snapshot, tissues={
    "n2": tissues["n2"], "he": [0] * 9 + [bar(16)] + [0] * 6}))
