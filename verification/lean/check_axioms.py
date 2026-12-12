"""Check every public specification theorem uses only Lean's standard logical axioms.

Run from this directory after `lake build`: python3 check_axioms.py
"""
from pathlib import Path
import re
import subprocess

expected = {name for source in Path("DecoSpec").glob("*.lean")
            for name in re.findall(r"^theorem (\w+)", source.read_text(), re.M)}
result = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"],
    check=True, text=True, capture_output=True,
)
print(result.stdout, end="")
entries = re.findall(r"'DecoSpec\.(\w+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(entries) != len(expected) or {name for name, _ in entries} != expected:
    raise SystemExit("Axiom audit must cover every public specification theorem exactly.")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in entries:
    extra = {axiom.strip() for axiom in axioms.split(",") if axiom.strip()} - allowed
    if extra:
        raise SystemExit(f"Unexpected axioms in {name}: {sorted(extra)}")
documented = re.search(r"\*\*(\d+) kernel-checked public theorems\*\*", Path("README.md").read_text())
if not documented or int(documented.group(1)) != len(expected):
    raise SystemExit(f"README.md theorem count must equal the {len(expected)} audited theorems.")
print(f"Checked {len(expected)} public theorems; no additional axioms.")
