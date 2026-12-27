"""Regression tests for the CI gate: malformed or partial evidence must fail."""
import copy
import unittest

from run_kani import audit, lockfile_content, merge, partition, subset


LOG = """Kani Rust Verifier 0.66.0 (cargo plugin)
Checking harness verification::example...
RESULTS:
Check 1: verification::example.assertion.1
 - Status: SUCCESS
 - Description: "invariant"
Check 2: verification::example.cover.1
 - Status: SATISFIED
 - Description: "nonempty domain"
SUMMARY:
 ** 0 of 1 failed
 ** 1 of 1 cover properties satisfied
VERIFICATION:- SUCCESSFUL
Manual Harness Summary:
Complete - 1 successfully verified harnesses, 0 failures, 1 total.
"""
POLICY = {"kani_version": "0.66.0", "harnesses": {
    "verification::example": {"minimum_covers": 1},
}}


class AuditTests(unittest.TestCase):
    def test_complete_run(self):
        result = audit(LOG, POLICY)["verification::example"]
        self.assertEqual(result["checks"], 1)
        self.assertEqual(len(result["satisfied_covers"]), 1)

    def test_unreachable_and_unsatisfied_covers_fail_even_with_success_exit_summary(self):
        for status in ("UNSATISFIABLE", "UNSATISFIED", "UNREACHABLE", "UNKNOWN", "FAILURE"):
            with self.subTest(status=status), self.assertRaisesRegex(ValueError, "reachability"):
                audit(LOG.replace("Status: SATISFIED", "Status: " + status), POLICY)

    def test_failed_or_unknown_safety_check(self):
        for status in ("FAILURE", "UNKNOWN", "ERROR"):
            with self.subTest(status=status), self.assertRaisesRegex(ValueError, "failed proof"):
                audit(LOG.replace("Status: SUCCESS", "Status: " + status), POLICY)

    def test_vacuous_assertions(self):
        with self.assertRaisesRegex(ValueError, "no reachable"):
            audit(LOG.replace("Status: SUCCESS", "Status: UNREACHABLE"), POLICY)

    def test_partial_run(self):
        for text in (LOG[:LOG.index("Complete -")], LOG.replace("VERIFICATION:- SUCCESSFUL", "")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                audit(text, POLICY)

    def test_missing_or_unexpected_harness(self):
        policy = copy.deepcopy(POLICY)
        policy["harnesses"]["verification::missing"] = {"minimum_covers": 1}
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            audit(LOG, policy)
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            audit(LOG.replace("Checking harness verification::example", "Checking harness extra"), POLICY)

    def test_duplicate_harness(self):
        with self.assertRaisesRegex(ValueError, "Duplicate harness"):
            audit(LOG + "Checking harness verification::example...\n", POLICY)

    def test_missing_or_malformed_property(self):
        for text in (LOG.replace("Check 2:", "Check 3:"),
                     LOG.replace(" - Status: SATISFIED\n", "")):
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "property records"):
                audit(text, POLICY)

    def test_duplicate_property(self):
        with self.assertRaisesRegex(ValueError, "duplicate property identifiers"):
            audit(LOG.replace("verification::example.cover.1", "verification::example.assertion.1"), POLICY)

    def test_cover_removal(self):
        policy = copy.deepcopy(POLICY)
        policy["harnesses"]["verification::example"]["minimum_covers"] = 2
        with self.assertRaisesRegex(ValueError, "expected at least 2"):
            audit(LOG, policy)

    def test_summary_disagreement(self):
        for text in (LOG.replace("1 of 1 cover", "0 of 1 cover"),
                     LOG.replace("0 of 1 failed", "0 of 2 failed"),
                     LOG.replace("0 failures", "1 failures")):
            with self.subTest(text=text), self.assertRaises(ValueError):
                audit(text, POLICY)

    def test_pinned_version(self):
        with self.assertRaisesRegex(ValueError, "Expected pinned"):
            audit(LOG.replace("0.66.0", "0.67.0"), POLICY)

    def test_color_does_not_hide_status(self):
        self.assertEqual(audit(LOG, POLICY), audit(LOG.replace("SUCCESS", "\x1b[32mSUCCESS\x1b[0m"), POLICY))

    def test_no_cover_exemption_must_be_explicit(self):
        policy = copy.deepcopy(POLICY)
        policy["harnesses"]["verification::example"]["minimum_covers"] = 0
        with self.assertRaisesRegex(ValueError, "exemption"):
            audit(LOG, policy)


INVENTORY = {"kani_version": "0.66.0", "harnesses": {
    "a": {"ci_seconds": 300}, "b": {"ci_seconds": 100}, "c": {"ci_seconds": 90},
    "d": {"ci_seconds": 80}, "e": {"ci_seconds": 10}, "f": {},
}}


REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
OURS = """[[package]]
name = "deco-core"
version = "0.4.0"
dependencies = [
 "{old}",
 "libm",
]
"""
THEIRS = f"""[[package]]
name = "deco-core"
version = "0.3.1"
source = "{REGISTRY}"
checksum = "0ecd"
"""
LIBM = f"""[[package]]
name = "libm"
version = "0.2.0"
source = "{REGISTRY}"
"""


class LockfileTests(unittest.TestCase):
    """The lockfile as a release leaves it, and as cargo then writes it."""
    released = "version = 4\n" + OURS.format(old=f"deco-core 0.3.1 ({REGISTRY})") + THEIRS + LIBM
    rewritten = "version = 4\n" + THEIRS + OURS.format(old="deco-core 0.3.1") + LIBM

    def test_layout_does_not_matter(self):
        self.assertNotEqual(self.released, self.rewritten)
        self.assertEqual(lockfile_content(self.released), lockfile_content(self.rewritten))

    def test_any_other_change_does(self):
        for old, new in [("0ecd", "0ece"), ('"0.2.0"', '"0.2.1"'), (' "libm",\n', ""),
                         ("0.3.1", "0.3.0"), ("version = 4", "version = 5"), (LIBM, ""),
                         ("github.com", "example.com")]:
            with self.subTest(old=old):
                changed = self.rewritten.replace(old, new)
                self.assertNotEqual(changed, self.rewritten)
                self.assertNotEqual(lockfile_content(changed), lockfile_content(self.rewritten))

    def test_an_ambiguous_dependency_is_kept_as_written(self):
        same = self.released.replace('"0.4.0"', '"0.3.1"')
        self.assertNotEqual(lockfile_content(same.replace(f" ({REGISTRY})", "")),
                            lockfile_content(same))


def shard_reports(inventory, count, digest="sha"):
    return [{"origin": "fresh_run", "status": "passed", "source_sha256": digest,
             "shard": {"index": i, "count": count, "harnesses": names},
             "harnesses": {name: {"checks": 1} for name in names}}
            for i, names in enumerate(partition(inventory, count), start=1)]


class ShardTests(unittest.TestCase):
    def test_partition_is_exact_disjoint_and_balanced(self):
        for count in range(1, 7):
            with self.subTest(count=count):
                shards = partition(INVENTORY, count)
                self.assertEqual(len(shards), count)
                names = [name for shard in shards for name in shard]
                self.assertEqual(sorted(names), sorted(INVENTORY["harnesses"]))
                self.assertTrue(all(shards))
        self.assertEqual(partition(INVENTORY, 2), [["a"], ["b", "c", "d", "e", "f"]])

    def test_partition_is_independent_of_key_order(self):
        reordered = {**INVENTORY, "harnesses": dict(reversed(INVENTORY["harnesses"].items()))}
        self.assertEqual(partition(INVENTORY, 3), partition(reordered, 3))

    def test_partition_rejects_bad_counts(self):
        for count in (0, 7):
            with self.subTest(count=count), self.assertRaises(ValueError):
                partition(INVENTORY, count)

    def test_shard_audit_requires_exactly_its_subset(self):
        self.assertIn("verification::example", audit(LOG, subset(POLICY, ["verification::example"])))
        policy = copy.deepcopy(POLICY)
        policy["harnesses"]["verification::other"] = {"minimum_covers": 1}
        self.assertEqual(list(subset(policy, ["verification::example"])["harnesses"]),
                         ["verification::example"])
        with self.assertRaisesRegex(ValueError, "inventory mismatch"):
            audit(LOG, policy)

    def test_merge_complete(self):
        merged = merge(shard_reports(INVENTORY, 3), INVENTORY, "sha")
        self.assertEqual(sorted(merged), sorted(INVENTORY["harnesses"]))

    def test_merge_rejects_missing_or_duplicate_shard(self):
        reports = shard_reports(INVENTORY, 3)
        for broken in (reports[:2], reports + [reports[0]], [reports[0]] * 3):
            with self.subTest(broken=len(broken)), self.assertRaisesRegex(ValueError, "exactly once"):
                merge(broken, INVENTORY, "sha")
        with self.assertRaisesRegex(ValueError, "No shard"):
            merge([], INVENTORY, "sha")

    def test_merge_rejects_failed_stale_or_imported_shard(self):
        for key, value, message in (("status", "failed", "did not pass"),
                                    ("origin", "imported_log", "did not pass"),
                                    ("source_sha256", "other", "different sources")):
            reports = shard_reports(INVENTORY, 2)
            reports[1][key] = value
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, message):
                merge(reports, INVENTORY, "sha")

    def test_merge_rejects_mixed_shard_counts(self):
        reports = shard_reports(INVENTORY, 2)
        reports[1]["shard"]["count"] = 3
        with self.assertRaisesRegex(ValueError, "disagree"):
            merge(reports, INVENTORY, "sha")

    def test_merge_rejects_wrong_harness_set(self):
        reports = shard_reports(INVENTORY, 2)
        dropped = reports[1]["harnesses"].pop("f")
        with self.assertRaisesRegex(ValueError, "partition"):
            merge(reports, INVENTORY, "sha")
        reports[1]["harnesses"]["f"] = dropped
        reports[0]["harnesses"]["f"] = dropped
        with self.assertRaisesRegex(ValueError, "partition"):
            merge(reports, INVENTORY, "sha")

    def test_merge_rejects_inventory_grown_after_proof(self):
        grown = copy.deepcopy(INVENTORY)
        grown["harnesses"]["g"] = {"ci_seconds": 5}
        with self.assertRaises(ValueError):
            merge(shard_reports(INVENTORY, 2), grown, "sha")


if __name__ == "__main__":
    unittest.main()
