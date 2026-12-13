"""Negative controls for the manuscript-to-Lean correspondence audit."""
import re
import unittest

from tools import audit_claims as audit


class ReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.guide = audit.read("VERIFICATION.md")
        cls.paper = audit.read("manuscript/manuscript.tex")
        cls.reports = set(re.findall(r"^#print axioms (\S+)", audit.read("ChemProofs.lean"), re.M))
        cls.links = {m[1]: m[0] for m in audit.PROOF.finditer(cls.guide)}

    def reject(self, line, change):
        row = next(s for s in self.guide.splitlines()
                   if (m := audit.ROW.fullmatch(s)) and int(m[1]) == line)
        proofs = audit.ROW.fullmatch(row)[5]
        mutated = row.replace(proofs, change(proofs))
        self.assertNotEqual(mutated, row)
        with self.assertRaisesRegex(SystemExit, f"Missing reviewed evidence for {line}\\."):
            audit.check_index(self.guide.replace(row, mutated), self.paper, self.reports)

    def test_unrelated_valid_theorem(self):
        self.reject(494, lambda links: self.links["recover_nine"])

    def test_incomplete_evidence_in_mixed_paragraph(self):
        for line, name in [(494, "half_root_algebraic"), (156, "octic_either_zero"),
                           (329, "incidence_root_bound"), (529, "pair_root_bound"),
                           (329, "shape_of_root_and_key"), (329, "distinct_exponents_distinct_poles"),
                           (476, "order_positive_on_lower_interval"), (476, "physical_ratio"),
                           (476, "lower_reciprocal_identity"), (509, "gap_products"),
                           (509, "second_strict_chain"), (518, "secant_coefficients"),
                           (516, "secant_controls"), (356, "selected_bounds"),
                           (356, "fixed_pair_weights"), (491, "endpoint_sign_tests"),
                           (181, "Layout.distinct_extras"), (186, "reversed_comparison"),
                           (252, "allocation_secants"), (284, "strip_inputs"),
                           (358, "pure_endpoint_values")]:
            with self.subTest(name=name):
                self.reject(line, lambda links: ", ".join(
                    link for link in links.split(", ") if link != self.links[name]))


if __name__ == "__main__":
    unittest.main()
