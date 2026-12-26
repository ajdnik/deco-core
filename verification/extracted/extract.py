"""Regenerate the Lean translation of the crate, and repair two known faults in it.

Needs the pinned cargo-hax and rustup's cargo on PATH; hax fetches the other
tools at the versions pinned in hax.toml. Every repair must match, so a tool
upgrade that changes or fixes a fault stops here instead of passing unnoticed.
"""
from pathlib import Path
import re
import subprocess

HAX_VERSION = "0.5.1"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GENERATED = HERE / "DecoModel" / "Extraction"

# A structure with a field called `gas` hides the module of that name from the
# fields after it, so the type is written out in full.
GAS_FIELD = re.compile(r"^(  \w+ : .*?)(?<![\w.])gas\.Gas$", re.M)
# hax's `Ord` structure has no fields for the provided methods, though Aeneas
# fills them in. The calls go to the models in Assumptions/FunsExternal.lean.
ORD_FIELD = re.compile(r"^  (?:max|min|clamp) :=\s+core\.cmp\.Ord\.(?:max|min|clamp)\.default\s+\S+\n", re.M)
# Line numbers would make every edit to src/ show up as a change here.
SOURCE_LINES = re.compile(r"('[^'\n]+\.rs'),\s+lines \d+:\d+-\d+:\d+")


def repair(text, pattern, replacement, what):
    text, count = pattern.subn(replacement, text)
    if not count:
        raise SystemExit(f"Nothing to repair: {what}. Has the fault been fixed upstream?")
    return text


def check_version():
    result = subprocess.run(["cargo", "hax", "--version"], text=True, capture_output=True)
    if result.returncode or HAX_VERSION not in result.stdout:
        raise SystemExit(f"cargo-hax {HAX_VERSION} is needed, found: "
                         f"{(result.stdout or result.stderr).strip()}")


def main():
    check_version()
    subprocess.run(["cargo", "hax", "extract", "--locked", "deco-model"], cwd=ROOT, check=True)
    types, funs = GENERATED / "Types.lean", GENERATED / "Funs.lean"
    types.write_text(repair(types.read_text(), GAS_FIELD, r"\1_root_.deco_core.gas.Gas",
                            "fields of type gas.Gas"))
    funs.write_text(repair(funs.read_text(), ORD_FIELD, "", "provided methods of Ord"))
    for path in sorted(GENERATED.glob("*.lean")):
        path.write_text(SOURCE_LINES.sub(r"\1", path.read_text()))


if __name__ == "__main__":
    main()
