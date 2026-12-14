"""Check every specification theorem uses only Lean's standard logical axioms.

Run from this directory after `lake build`: python3 check_axioms.py

`Audit.lean` walks the Lean environment itself, so no theorem list is kept by
hand. This script runs it and checks the README's public theorem count.
"""
from pathlib import Path
import re
import subprocess

result = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"],
    text=True, capture_output=True,
)
print(result.stdout, end="")
print(result.stderr, end="")
if result.returncode != 0:
    raise SystemExit("Axiom audit failed.")
summary = re.search(r"Audited (\d+) theorems; (\d+) public\. No additional axioms\.", result.stdout)
if not summary:
    raise SystemExit("Axiom audit produced no summary.")
public = int(summary.group(2))
documented = re.search(r"\*\*(\d+) kernel-checked public theorems\*\*", Path("README.md").read_text())
if not documented or int(documented.group(1)) != public:
    raise SystemExit(f"README.md theorem count must equal the {public} audited public theorems.")
print(f"Checked {summary.group(1)} theorems ({public} public); no additional axioms.")
