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

    def test_every_reviewed_link_is_required(self):
        """Delete each passage-to-theorem link in isolation, including single-line passages."""
        block = self.guide.split(audit.START)[1].split(audit.END)[0]
        bindings = {int(m[1]): set(m[5].split(", ")) for row in block.splitlines()
                    if (m := audit.ROW.fullmatch(row)) and m[5] != "Context"}
        self.assertTrue(bindings)
        for line, links in bindings.items():
            for link in sorted(links):
                with self.subTest(line=line, link=link):
                    changed = dict(bindings)
                    changed[line] = links - {link}
                    with self.assertRaisesRegex(SystemExit, rf"Missing reviewed evidence for {line}\."):
                        audit.check_review(self.guide, changed)

    def test_specific_implications(self):
        """Protect the direction, hypotheses and scope of previously mismatched references."""
        rows = {f"{m[1]}.{m[2]}": {ref[1] for ref in audit.PROOF.finditer(m[5])}
                for row in audit.read("CLAIMS.md").splitlines() if (m := audit.ITEM.fullmatch(row))}
        for key, names in {
            "329.4": {"shape_of_root_and_key"},
            "339.2": {"weak_pair_alignment"},
            "376.4": {"residue_weight", "cancellation_interpolation"},
            "376.6": {"count_traces", "global_optimum"},
            "476.7": {"order_positive_on_lower_interval"},
            "509.5": {"gap_products"},
        }.items():
            with self.subTest(key=key):
                self.assertTrue(names <= rows[key], (key, names - rows[key]))

    def test_incomplete_evidence_in_mixed_paragraph(self):
        for line, name in [(494, "half_root_algebraic"), (156, "octic_either_zero"),
                           (329, "incidence_root_bound"), (529, "pair_root_bound"),
                           (339, "weak_pair_alignment"), (376, "global_optimum")]:
            with self.subTest(name=name):
                self.reject(line, lambda links: ", ".join(
                    link for link in links.split(", ") if link != self.links[name]))


if __name__ == "__main__":
    unittest.main()
