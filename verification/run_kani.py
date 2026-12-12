"""Run pinned Kani and fail closed on missing proofs or unsatisfied covers.

No third-party Python packages. Detailed logs and machine-readable audit results
are written below target/verification. --check-log audits an existing regular
output log without claiming it was generated from the current source revision.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = Path(__file__).with_name("inventory.json")
ANSI = re.compile(r"\x1b\[[0-9;]*m")
START = re.compile(r"^Checking harness (\S+)\.\.\.$", re.M)
CHECK = re.compile(r"^Check (\d+): (.+)\n\s+- Status: (\S+)", re.M)


def audit(log, inventory):
    """Return checked per-harness evidence; reject incomplete/ambiguous output."""
    log = ANSI.sub("", log)
    expected = inventory["harnesses"]
    version = re.findall(r"^Kani Rust Verifier (\S+) \(cargo plugin\)$", log, re.M)
    if version != [inventory["kani_version"]]:
        raise ValueError(f"Expected pinned Kani {inventory['kani_version']}, got {version}")
    starts = list(START.finditer(log))
    names = [m[1] for m in starts]
    if len(names) != len(set(names)):
        raise ValueError("Duplicate harness results")
    if set(names) != set(expected):
        raise ValueError(f"Harness inventory mismatch: missing={sorted(set(expected)-set(names))}, "
                         f"unexpected={sorted(set(names)-set(expected))}")
    summary = re.findall(
        r"^Complete - (\d+) successfully verified harnesses, (\d+) failures, (\d+) total\.$",
        log, re.M,
    )
    if summary != [(str(len(expected)), "0", str(len(expected)))]:
        raise ValueError(f"Missing or failing final summary: {summary}")
    evidence = {}
    for i, match in enumerate(starts):
        name = match[1]
        block = log[match.end():starts[i+1].start() if i+1 < len(starts) else len(log)]
        if re.findall(r"^VERIFICATION:- (\S+)$", block, re.M) != ["SUCCESSFUL"]:
            raise ValueError(f"{name}: missing successful verification result")
        checks = CHECK.findall(block)
        headers = re.findall(r"^Check (\d+):", block, re.M)
        if not checks or [c[0] for c in checks] != [str(n) for n in range(1, len(checks)+1)] \
                or headers != [c[0] for c in checks]:
            raise ValueError(f"{name}: missing, malformed or duplicate property records")
        ids = [c[1] for c in checks]
        if len(ids) != len(set(ids)):
            raise ValueError(f"{name}: duplicate property identifiers")
        covers = {key: status for _, key, status in checks if re.search(r"\.cover\.\d+$", key)}
        assertions = {key: status for _, key, status in checks if key not in covers}
        bad = {key: status for key, status in covers.items() if status != "SATISFIED"}
        bad.update({key: status for key, status in assertions.items()
                    if status not in {"SUCCESS", "UNREACHABLE"}})
        if bad:
            raise ValueError(f"{name}: failed proof/reachability checks: {bad}")
        if "SUCCESS" not in assertions.values():
            raise ValueError(f"{name}: no reachable successful safety/assertion checks")
        minimum = expected[name]["minimum_covers"]
        if minimum == 0 and not expected[name].get("no_cover_reason"):
            raise ValueError(f"{name}: zero-cover exemption needs a documented reason")
        if len(covers) < minimum:
            raise ValueError(f"{name}: expected at least {minimum} covers, got {len(covers)}")
        cover_summary = re.findall(r"\*\* (\d+) of (\d+) cover properties satisfied", block)
        if cover_summary != ([(str(len(covers)), str(len(covers)))] if covers else []):
            raise ValueError(f"{name}: cover summary does not match property records")
        proof_summary = re.findall(r"\*\* (\d+) of (\d+) failed", block)
        if proof_summary != [("0", str(len(assertions)))]:
            raise ValueError(f"{name}: assertion summary does not match property records")
        evidence[name] = {
            "checks": len(assertions), "satisfied_covers": list(covers),
            "unreachable_checks": [key for key, status in assertions.items() if status == "UNREACHABLE"],
        }
    return evidence


def source_digest():
    paths = sorted([*ROOT.glob("src/**/*.rs"), *ROOT.glob("verification/*.py"),
                    INVENTORY, ROOT / "Cargo.toml", ROOT / "Cargo.lock", ROOT / "build.rs"])
    digest = hashlib.sha256()
    for path in paths:
        digest.update(str(path.relative_to(ROOT)).encode() + b"\0" + path.read_bytes() + b"\0")
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-log", type=Path, help="audit existing log; do not run Kani")
    args = parser.parse_args()
    inventory = json.loads(INVENTORY.read_text())
    output = ROOT / "target/verification"
    output.mkdir(parents=True, exist_ok=True)
    report_path = output / ("imported-audit.json" if args.check_log else "audit.json")
    report = {"schema_version": 1, "status": "running",
              "origin": "imported_log" if args.check_log else "fresh_run"}
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    try:
        if args.check_log:
            log_path = args.check_log.resolve()
        else:
            before = source_digest()
            log_path = output / "kani.log"
            command = ["cargo", "kani", "-Z", "stubbing", "-Z", "function-contracts", "-Z", "unstable-options",
                       "--harness-timeout", "5m", "--output-format", "regular"]
            report.update(command=command, source_sha256=before)
            env = dict(os.environ, CARGO_TERM_COLOR="never")
            with log_path.open("w") as log:
                with subprocess.Popen(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT, text=True) as process:
                    for line in process.stdout:
                        log.write(line)
                        log.flush()
                        if line.startswith(("Checking harness", "VERIFICATION:", "Complete -")):
                            print(line.rstrip(), flush=True)
                    code = process.wait()
            if code:
                raise ValueError(f"Kani exited with status {code}; see {log_path}")
            if before != source_digest():
                raise ValueError("Source or verification policy changed during the proof run")
        report["log"] = str(log_path.relative_to(ROOT)) if log_path.is_relative_to(ROOT) else str(log_path)
        report["harnesses"] = audit(log_path.read_text(), inventory)
        report["status"] = "passed"
        count = sum(len(h["satisfied_covers"]) for h in report["harnesses"].values())
        print(f"Audited {len(report['harnesses'])} harnesses and {count} satisfied covers.")
        return 0
    except (ValueError, OSError) as error:
        report.update(status="failed", error=str(error))
        print(str(error), file=sys.stderr)
        return 1
    finally:
        report_path.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    sys.exit(main())
