"""Validate the correspondence index. Lean checks proofs. Humans assess wording."""
import csv
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
START = "<!-- claim-index-start -->"
END = "<!-- claim-index-end -->"
CONTEXT = {(1, 33), (37, 39), (43, 47), (393, 404)}
ROW = re.compile(
    r"\| \[(\d+)(?:–(\d+))?\]\(manuscript/manuscript\.tex#(L\d+(?:-L\d+)?)\)"
    r" \| ([^|]+) \| ([^|]+) \|"
)
PROOF = re.compile(r"\[\x60([\w.']+)\x60\]\((ChemProofs/[\w/]+\.lean)#L(\d+)\)")
DECL = re.compile(
    r"^(?:@\[.*?\] )?(?:protected )?(?:noncomputable )?(?:theorem|lemma) ([\w.']+)"
)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def proof_locations(path):
    """Index explicit top-level theorem declarations in the project's module style."""
    stack = []
    result = {}
    for number, line in enumerate(read(path).splitlines(), 1):
        if match := re.match(r"^(namespace|noncomputable section|section)\b\s*([\w.]+)?", line):
            stack.append(match[2] if match[1] == "namespace" else "")
        elif re.match(r"^end\b", line) and stack:
            stack.pop()
        elif match := DECL.match(line):
            result[number] = ".".join(s for s in [*stack, match[1]] if s)
    return result


ITEM = re.compile(
    r"\| \[(\d+)\.(\d+)\]\(manuscript/manuscript\.tex#L(\d+)\) \| ([^|]+) \| ([^|]+) \|"
)


def check_review(guide, bindings):
    """Check the named evidence agreed in the statement-by-statement review."""
    review = read("CLAIMS.md")
    digest = hashlib.sha256(review.encode("utf-8")).hexdigest()
    require(f"Review SHA-256 (LF) \x60{digest}\x60" in guide,
            "The review changed. Check its correspondence before updating the digest.")
    used, total, last, item = {}, 0, 0, 0
    for line in review.splitlines():
        if not line.startswith("| ["):
            continue
        m = ITEM.fullmatch(line)
        require(m, f"Malformed statement row: {line[:80]}")
        start, number, target, assertion, references = m.groups()
        key = int(start)
        item = item + 1 if key == last else 1
        require(key >= last and key in bindings and key == int(target) and int(number) == item,
                f"Invalid statement number or manuscript anchor at {start}.{number}")
        require(assertion.strip(), f"Missing statement at {start}.{number}")
        total += 1
        last = key
        for link in references.split(", "):
            require(link in bindings[key],
                    f"Missing reviewed evidence for {start}.{number}: {link}")
            used.setdefault(key, set()).add(link)
    require(used == bindings, "The review must account for all linked passages and evidence.")
    print(f"Matched {total} reviewed assertions and calculations to {len(bindings)} passages.")


def check_index(guide, paper, reports):
    digest = hashlib.sha256(paper.encode("utf-8")).hexdigest()
    require(f"Manuscript SHA-256 (LF) \x60{digest}\x60" in guide,
            "The indexed manuscript changed. Review the claim correspondence before updating the digest.")
    require(guide.count(START) == guide.count(END) == 1, "Missing or duplicate claim index.")
    block = guide.split(START)[1].split(END)[0]
    body, marker, _ = paper.partition(r"\begin{thebibliography}")
    require(marker, "Cannot locate the bibliography.")
    lines = {i for i, line in enumerate(body.splitlines(), 1) if line.strip()}
    seen, contexts, selected = set(), set(), set()
    sources, bindings = {}, {}
    last = rows = claims = 0
    for line in block.splitlines():
        if not line.startswith("| ["):
            continue
        match = ROW.fullmatch(line)
        require(match, f"Malformed claim row: {line[:80]}")
        a, b, anchor, summary, references = match.groups()
        lo, hi = int(a), int(b or a)
        require(last < lo <= hi and lo in lines and hi in lines and summary.strip(),
                f"Invalid manuscript range {lo}–{hi}")
        require(anchor == (f"L{lo}" if lo == hi else f"L{lo}-L{hi}"),
                f"Incorrect manuscript link at line {lo}")
        seen.update(range(lo, hi + 1))
        last = hi
        rows += 1
        if references == "Context":
            contexts.add((lo, hi))
            continue
        claims += 1
        bindings[lo] = set(references.split(", "))
        require(len(bindings[lo]) == len(references.split(", ")), f"Duplicate evidence at {lo}.")
        for link in references.split(", "):
            match = PROOF.fullmatch(link)
            require(match, f"Invalid proof link for manuscript line {lo}: {link}")
            label, path, number = match.groups()
            if path not in sources:
                sources[path] = proof_locations(path)
            name = sources[path].get(int(number))
            matches = {s for s in reports if s.endswith("." + label)}
            require(name in reports and matches == {name},
                    f"Missing, stale or ambiguous declaration at {path}:{number} for {label}")
            selected.add(name)
    require(contexts == CONTEXT, "The set of context-only passages changed.")
    require(not (lines - seen), f"Unindexed manuscript lines: {sorted(lines - seen)}")
    check_review(guide, bindings)
    print(f"Verified the manuscript digest and {rows} passages covering {len(lines)} nonblank lines.")
    print(f"Verified {claims} mathematical passages linked to {len(selected)} named Lean theorems.")


def check_cover_inputs():
    """Relate the four block ranges counted in Lean to the checked tile applications."""
    folder = ROOT / "ChemProofs"
    matches = []
    for part in folder.glob("CPEOcticCoverPart*.lean"):
        matches.extend(re.findall(
            r"theorem checkedTile(\d+) : Covered [^\n]+\n  Covered\.tree "
            r"\(depth := 46\) \(code := tileCode (\d+)\) \(by decide \+kernel\)",
            part.read_text(encoding="utf-8"),
        ))
    require(sorted((int(i), int(j)) for i, j in matches) == [(i, i) for i in range(342)],
            "The checked tiles and their codes disagree.")
    groups = re.split(r"^theorem (\w+)_cover ", read("ChemProofs/CPEOcticGlobalChecks.lean"),
                      flags=re.MULTILINE)
    order = ["exterior", "continuation", "lower", "upper"]
    require(groups[1::2] == order, "The four cover theorems changed.")
    sizes = read("ChemProofs/CPECoverSizes.lean")
    blocks = [(0, 266, 2288), (266, 64, 128), (330, 6, 26), (336, 6, 23)]
    for title, part, (first, count, leaves) in zip(order, groups[2::2], blocks):
        tiles = [int(n) for n in re.findall(r"checkedTile(\d+)", part)]
        require(tiles == list(range(first, first + count)), f"Unexpected tiles for {title}.")
        require(f"countBlock {first} {count}=({leaves},true)" in sizes,
                f"Leaf count mismatch for {title}.")
    print("Verified that the four forests counted by Lean use the 342 checked tiles in order.")


def check_reproduction_sizes():
    with (ROOT / "data" / "curves.csv").open(encoding="utf-8", newline="") as stream:
        require(sum(1 for _ in csv.DictReader(stream)) == 221, "Expected 221 plotted sections.")
    require(re.search(r"^CELLS = 1250$", read("tools/check_cpe_octic_family.py"), re.MULTILINE),
            "The independent narrow-band subdivision changed.")
    print("Verified the figure sample count and the independent checker grid setting.")


def audit_claims(guide, reports):
    check_index(guide, read("manuscript/manuscript.tex"), reports)
    check_cover_inputs()
    check_reproduction_sizes()


if __name__ == "__main__":
    reports = set(re.findall(r"^#print axioms (\S+)", read("ChemProofs.lean"), re.MULTILINE))
    audit_claims(read("VERIFICATION.md"), reports)
