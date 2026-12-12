"""Regression tests for the CI gate: malformed or partial evidence must fail."""
import copy
import unittest

from run_kani import audit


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


if __name__ == "__main__":
    unittest.main()
