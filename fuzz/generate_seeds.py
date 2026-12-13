"""Recreate the checked-in seed corpus; no third-party Python packages needed."""

import json
from pathlib import Path
import struct
import sys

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


# Raw doubles deliberately retain NaNs, infinities and subnormal bit patterns.
for name, values in {
    "trimix": (0.21, 0.35, 1.3),
    "loaded": (40.0, 25.0, 2.2),
    "zero": (0.0, 0.0, 0.0),
    "negative": (-1.0, -0.0, -1.0),
    "nonfinite": (float("nan"), float("inf"), -float("inf")),
    "overflow": (sys.float_info.max, sys.float_info.max, sys.float_info.min),
    "subnormal": (5e-324, 5e-324, 5e-324),
    "vapour": (0.0627, 1.0, 0.0),
}.items():
    seed("validation", name, struct.pack("<ddd", *values) + bytes([3]))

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
seed("dive_sequence", "rejected-update", model() + command(5, 0, 0, 0) + struct.pack("<dd", float("nan"), 1.0))


def planner(depth, minutes, gas=0, budget=1024, capacity=32, last_stop=None):
    # Header, bottom profile, start-at-bottom flag, budget, five settings,
    # three ascent gases (air/EAN50/oxygen), output capacity.
    settings = bytes([3, 3, 3])
    settings += bytes([3]) if last_stop is None else bytes([0]) + struct.pack("<d", last_stop)
    settings += bytes([3])
    return (model() + word(round(depth * 100)) + word(round(minutes * 100))
            + bytes([gas, 0]) + word(budget) + settings + bytes([3, 0, 1, 2, capacity]))


seed("planner", "air-decompression", planner(40, 25))
seed("planner", "trimix", planner(79, 30, gas=3))
seed("planner", "small-buffer", planner(40, 25, capacity=0))
seed("planner", "short-budget", planner(40, 25, budget=1))
seed("planner", "deep-last-stop", planner(30, 25, last_stop=12.0))
seed("planner", "direct-ascent", planner(10, 0))


def json_seed(name, value):
    seed("persistence", name + ".json", (json.dumps(value, separators=(",", ":")) + "\n").encode())


json_seed("gas", {"o2": 0.15, "he": 0.45})
json_seed("invalid-gas", {"o2": 0.8, "he": 0.8})
json_seed("gradient", {"low": 0.4, "high": 0.85})
json_seed("invalid-gradient", {"low": 40, "high": 85})
json_seed("environment", {"surface_pressure": 1.01325, "meters_per_bar": 10.0})
json_seed("invalid-environment", {"surface_pressure": 0.0, "meters_per_bar": 10.0})
json_seed("rebreather", {"setpoint": 1.3, "diluent": {"o2": 0.15, "he": 0.45}})
json_seed("invalid-rebreather", {"setpoint": 0, "diluent": {"o2": 0.21, "he": 0}})
json_seed("oxygen", {"cns_fraction": 0.25, "otu": 30})
json_seed("invalid-oxygen", {"cns_fraction": -1, "otu": 0})
tissues = {"n2": [0.7509345] * 16, "he": [0.0] * 16}
json_seed("tissues", tissues)
json_seed("invalid-tissues", {"n2": [-1.0] * 16, "he": [0.0] * 16})
snapshot = {
    "version": 1, "tissues": tissues,
    "oxygen": {"cns_fraction": 0.0, "otu": 0.0},
    "environment": {"surface_pressure": 1.01325, "meters_per_bar": 10.0},
    "variant": "C", "gradient_factors": {"low": 0.4, "high": 0.85},
    "gradient_reference": None,
}
json_seed("snapshot", snapshot)
json_seed("unsupported-version", dict(snapshot, version=2))
json_seed("invalid-reference", dict(snapshot, gradient_reference=0.5))
