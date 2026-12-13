"""Check #print axioms for the declarations selected in ChemProofs.lean."""
import re
import sys
from pathlib import Path

source = Path("ChemProofs.lean").read_text(encoding="utf8")
expected = set(re.findall(r"(?m)^#print axioms (\S+)", source))
allowed = {"propext", "Classical.choice", "Quot.sound"}
log = Path(sys.argv[1]).read_text(encoding="utf8")
checked = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
for name, names in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
    extra = {a.strip() for a in names.split(",")} - allowed
    if extra:
        sys.exit(f"Unexpected dependencies for {name}: {sorted(extra)}")
    checked.add(name)
if not expected or expected - checked:
    sys.exit(f"Missing axiom reports: {sorted(expected - checked)}")
print(f"Verified the axiom dependencies of {len(expected)} declarations.")
