"""Run pinned Kani and fail closed on missing proofs or unsatisfied covers.

No third-party Python packages. Detailed logs and machine-readable audit results
are written below target/verification. --check-log audits an existing regular
output log without claiming it was generated from the current source revision.
--shard I/N proves one cost-balanced slice of the inventory; --merge then
requires the passing shard reports to cover the inventory exactly once.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = Path(__file__).with_name("inventory.json")
# Per-harness limit. Three times the slowest harness on a CI runner:
# cns_limit_domain_and_range is recorded at 286 s there (79 s on an Apple
# Silicon laptop), and under the previous 5m limit it timed out whenever a
# runner was a few percent slow. Keep this at least twice the largest
# ci_seconds in inventory.json. The shard jobs allow 30 minutes in total.
HARNESS_TIMEOUT = "15m"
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


def lockfile_content(text):
    """What a Cargo.lock says, however it is laid out.

    A release bumps only the version in it. The next cargo command without
    --locked, and Kani has no such flag, then puts the packages in another order
    and shortens a dependency's name. Neither changes what is built, so each
    dependency is looked up and the packages are sorted.
    """
    lock = tomllib.loads(text)
    packages = lock.pop("package", [])

    def resolve(dependency):
        name, version, source = (dependency.split(" ", 2) + [None, None])[:3]
        found = [[p["name"], p["version"], p.get("source")] for p in packages
                 if p["name"] == name and version in (None, p["version"])
                 and source in (None, f"({p.get('source')})")]
        return found[0] if len(found) == 1 else dependency

    content = [{**p, "dependencies": [resolve(d) for d in p.get("dependencies", [])]}
               for p in packages]
    return json.dumps([lock, sorted(json.dumps(p, sort_keys=True) for p in content)],
                      sort_keys=True).encode()


def source_digest():
    paths = sorted([*ROOT.glob("src/**/*.rs"), *ROOT.glob("verification/*.py"),
                    INVENTORY, ROOT / "Cargo.toml", ROOT / "Cargo.lock"])
    digest = hashlib.sha256()
    for path in paths:
        content = path.read_bytes()
        if path.name == "Cargo.lock":
            content = lockfile_content(content.decode())
        digest.update(str(path.relative_to(ROOT)).encode() + b"\0" + content + b"\0")
    return digest.hexdigest()


def shard_spec(text):
    """Parse I/N (1-based) for argparse."""
    match = re.fullmatch(r"([1-9]\d*)/([1-9]\d*)", text)
    if not match or int(match[1]) > int(match[2]):
        raise argparse.ArgumentTypeError(f"expected I/N with 1 <= I <= N, got {text!r}")
    return int(match[1]), int(match[2])


def partition(inventory, count):
    """Split harness names into `count` deterministic, cost-balanced shards.

    Longest-processing-time greedy over recorded `ci_seconds`: heaviest harness
    first, onto the least-loaded shard (lowest index on ties). Shard runs and
    the merge step recompute this from the same inventory, so they agree.
    """
    if count < 1:
        raise ValueError(f"Shard count must be positive, got {count}")
    harnesses = inventory["harnesses"]
    if count > len(harnesses):
        raise ValueError(f"{count} shards for {len(harnesses)} harnesses")
    shards = [[] for _ in range(count)]
    loads = [0] * count
    for name in sorted(harnesses, key=lambda n: (-harnesses[n].get("ci_seconds", 1), n)):
        target = min(range(count), key=lambda i: (loads[i], i))
        shards[target].append(name)
        loads[target] += harnesses[name].get("ci_seconds", 1)
    return [sorted(shard) for shard in shards]


def subset(inventory, names):
    """Inventory restricted to `names`; audit() then requires exactly that set."""
    return {**inventory, "harnesses": {name: inventory["harnesses"][name] for name in names}}


def merge(reports, inventory, digest):
    """Combine shard audits; fail unless they jointly and exactly cover the inventory."""
    if not reports:
        raise ValueError("No shard reports to merge")
    counts = {report.get("shard", {}).get("count") for report in reports}
    if len(counts) != 1 or None in counts:
        raise ValueError(f"Shard reports disagree on shard count: {sorted(map(str, counts))}")
    count = counts.pop()
    expected = partition(inventory, count)
    indices = sorted(report["shard"]["index"] for report in reports)
    if indices != list(range(1, count + 1)):
        raise ValueError(f"Expected shards 1..{count} exactly once, got {indices}")
    merged = {}
    for report in sorted(reports, key=lambda r: r["shard"]["index"]):
        index = report["shard"]["index"]
        if report.get("origin") != "fresh_run" or report.get("status") != "passed":
            raise ValueError(f"Shard {index}/{count} did not pass: {report.get('error', report.get('status'))}")
        if report.get("source_sha256") != digest:
            raise ValueError(f"Shard {index}/{count} was proved against different sources or policy")
        names = sorted(report.get("harnesses", {}))
        if names != expected[index - 1] or report["shard"].get("harnesses") != names:
            raise ValueError(f"Shard {index}/{count} harness set does not match the inventory partition")
        overlap = set(names) & set(merged)
        if overlap:
            raise ValueError(f"Harnesses reported by more than one shard: {sorted(overlap)}")
        merged.update(report["harnesses"])
    if set(merged) != set(inventory["harnesses"]):
        raise ValueError("Merged shards do not cover the inventory: "
                         f"missing={sorted(set(inventory['harnesses']) - set(merged))}")
    return merged


def run_kani(log_path, report, names=None):
    """Run pinned Kani, streaming progress, and return its regular-format log."""
    before = source_digest()
    command = ["cargo", "kani", "-Z", "stubbing", "-Z", "function-contracts", "-Z", "unstable-options",
               "--harness-timeout", HARNESS_TIMEOUT, "--output-format", "regular"]
    if names is not None:
        command += ["--exact", *(arg for name in names for arg in ("--harness", name))]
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check-log", type=Path, help="audit existing log; do not run Kani")
    mode.add_argument("--shard", type=shard_spec, metavar="I/N",
                      help="prove and audit only shard I of N (cost-balanced partition)")
    mode.add_argument("--merge", type=Path, metavar="DIR",
                      help="merge shard audit-shard-*.json reports found below DIR; do not run Kani")
    args = parser.parse_args()
    inventory = json.loads(INVENTORY.read_text())
    output = ROOT / "target/verification"
    output.mkdir(parents=True, exist_ok=True)
    if args.check_log:
        origin, suffix = "imported_log", "imported-audit"
    elif args.merge:
        origin, suffix = "merged_shards", "audit"
    elif args.shard:
        origin, suffix = "fresh_run", "audit-shard-{}-of-{}".format(*args.shard)
    else:
        origin, suffix = "fresh_run", "audit"
    report_path = output / f"{suffix}.json"
    report = {"schema_version": 1, "status": "running", "origin": origin}
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    try:
        if args.merge:
            paths = sorted(args.merge.resolve().rglob("audit-shard-*.json"))
            digest = source_digest()
            report.update(source_sha256=digest, shards=[
                str(p.relative_to(ROOT)) if p.is_relative_to(ROOT) else str(p) for p in paths])
            report["harnesses"] = merge([json.loads(p.read_text()) for p in paths], inventory, digest)
        else:
            policy = inventory
            if args.check_log:
                log_path = args.check_log.resolve()
            else:
                names = None
                log_path = output / "kani.log"
                if args.shard:
                    index, count = args.shard
                    names = partition(inventory, count)[index - 1]
                    policy = subset(inventory, names)
                    report["shard"] = {"index": index, "count": count, "harnesses": names}
                    log_path = output / f"kani-shard-{index}-of-{count}.log"
                run_kani(log_path, report, names)
            report["log"] = str(log_path.relative_to(ROOT)) if log_path.is_relative_to(ROOT) else str(log_path)
            report["harnesses"] = audit(log_path.read_text(), policy)
        report["status"] = "passed"
        count = sum(len(h["satisfied_covers"]) for h in report["harnesses"].values())
        print(f"Audited {len(report['harnesses'])} harnesses and {count} satisfied covers.")
        return 0
    except (ValueError, OSError, KeyError, TypeError, json.JSONDecodeError) as error:
        report.update(status="failed", error=f"{type(error).__name__}: {error}")
        print(report["error"], file=sys.stderr)
        return 1
    finally:
        report_path.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    sys.exit(main())
