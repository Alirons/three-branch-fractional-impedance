"""Check project coverage and the Lean kernel's axiom reports for this checkout."""
import re
import sys
from pathlib import Path

if __package__:
    from .audit_claims import audit_claims
else:
    from audit_claims import audit_claims

ROOT = Path(__file__).resolve().parents[1]
ENTRY = ROOT / "ChemProofs.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^#print axioms (\S+)", re.MULTILINE)
IMPORT = re.compile(r"^(?:public )?import (ChemProofs\.[\w.]+)", re.MULTILINE)


def declarations():
    """Ensure no proof module or existing module-level report is left out."""
    files = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts): path
        for path in (ROOT / "ChemProofs").rglob("*.lean")
    }
    source = ENTRY.read_text(encoding="utf-8")
    expected = REPORT.findall(source)
    if not expected or len(set(expected)) != len(expected):
        sys.exit("The entry point must select a nonempty list of distinct declarations.")
    pending = set(IMPORT.findall(source))
    seen = set()
    internal = set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        if module not in files:
            sys.exit(f"Unknown local module: {module}")
        source = files[module].read_text(encoding="utf-8")
        pending.update(IMPORT.findall(source))
        internal.update(REPORT.findall(source))
    if unseen := files.keys() - seen:
        sys.exit(f"Modules missing from the build: {sorted(unseen)}")
    if missing := internal - set(expected):
        sys.exit(f"Module reports missing from the entry point: {sorted(missing)}")
    guide = (ROOT / "VERIFICATION.md").read_text(encoding="utf-8")
    audit_claims(guide, set(expected))
    links = set(re.findall(r"\]\((ChemProofs/[\w/]+\.lean)(?:#L\d+)?\)", guide))
    if not links:
        sys.exit("No Lean source links found in the verification guide.")
    if broken := links - {p.relative_to(ROOT).as_posix() for p in files.values()}:
        sys.exit(f"Broken proof links in VERIFICATION.md: {sorted(broken)}")
    print(f"Verified {len(links)} distinct Lean module links in the guide.")
    print(f"Verified reachability of {len(seen)} project modules.")
    return set(expected), len(seen)


def audit(log, selection):
    expected, modules = selection
    full = re.findall(
        r"Checked axiom dependencies of (\d+) theorems in (\d+) project modules\.", log
    )
    if len(full) != 1 or int(full[0][1]) != modules or int(full[0][0]) < len(expected):
        sys.exit(f"Incomplete project-wide theorem audit: {full}, expected {modules} modules")
    print(f"Verified the project-wide audit of {full[0][0]} theorem declarations.")
    checked = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
    for name, names in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
        extra = {a.strip() for a in names.split(",")} - ALLOWED
        if extra:
            sys.exit(f"Unexpected dependencies for {name}: {sorted(extra)}")
        checked.add(name)
    if missing := expected - checked:
        sys.exit(f"Missing axiom reports: {sorted(missing)}")
    print(f"Verified the axiom dependencies of {len(expected)} declarations.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 tools/audit_axioms.py AXIOM_LOG")
    audit(Path(sys.argv[1]).read_text(encoding="utf-8"), declarations())
