"""Compare the CSVs with the circuit equations and check the literature register."""
import csv
from math import isclose
from pathlib import Path
import re
from make_figures import example, section

ROOT = Path(__file__).resolve().parents[1]


def rows(path):
    with path.open(encoding="utf-8", newline="") as file:
        return list(csv.DictReader(file))


def close(a, b):
    return isclose(float(a), float(b), rel_tol=2e-10, abs_tol=3e-12)


def check_curves():
    records = rows(ROOT / "data/curves.csv")
    assert len(records) == 221
    lo, hi = (float(records[i]["c"]) for i in (0, -1))
    assert 0.47891873586 < lo < 0.47891873588
    assert 0.58833153 < hi < 0.58833156
    for index, raw in enumerate(records):
        row = {k: float(v) for k, v in raw.items()}
        c = lo + index * (hi - lo) / (len(records) - 1)
        expected = section(c)
        assert set(row) == set(expected)
        assert all(close(row[k], expected[k]) for k in row), index
        assert abs(row["residual"]) < 2e-12
        if 0 < index < len(records) - 1:
            assert row["g"] < row["x"] < c < row["y"]
            assert 0 < row["t"] < row["m"] < row["n"] and 0 < row["q"] < row["p"]
    table = rows(ROOT / "data/half-order.csv")
    expected_table = example()
    assert len(table) == len(expected_table) == 4
    for row, reference in zip(table, expected_table):
        assert set(row) == set(reference)
        for key, value in reference.items():
            if key in ("circuit", "branch"):
                assert row[key] == value
            else:
                assert close(row[key], value), (row["circuit"], key)


def check_references():
    archived = rows(ROOT / "literature/survey.csv")
    audit = rows(ROOT / "literature/work-audit.csv")
    tex = (ROOT / "manuscript/manuscript.tex").read_text(encoding="utf-8")
    entries = re.findall(r"\\bibitem\{([^}]+)\}.*?\\href\{(https://[^}]+)\}", tex)
    sections = {}
    for line in tex.splitlines():
        heading = re.match(r"\\section\*\{(\d+)\.", line)
        if heading:
            number = heading[1]
        for group in re.findall(r"\\cite\{([^}]+)\}", line):
            for key in group.split(","):
                places = sections.setdefault(key, [])
                if number not in places:
                    places.append(number)
    old_numbers = {r["DOI"].lower(): r["Reference number"] for r in archived}
    origin = {r["Canonical DOI"].lower(): r["Former reference number"] for r in audit
              if r["Original batch"] == "Initial 64"}
    assert len(old_numbers) == len(archived) == 64 and origin == old_numbers
    assert sum(r["Original batch"] == "Supplement 11" for r in audit) == 11
    identifiers = [(r["Canonical DOI"] or r["Evidence URL"]).strip().casefold() for r in audit]
    assert all(identifiers) and len(audit) == len(set(identifiers))
    assert len(audit) == len({r["Work ID"] for r in audit})
    decisions = {(True, True): "Retained", (True, False): "Removed from manuscript",
                 (False, True): "Added", (False, False): "Screened only"}
    for row in audit:
        former = bool(row["Former reference number"])
        current = bool(row["Revised reference number"])
        assert row["Citation decision"] == decisions[former, current], row["Work ID"]
        assert bool(row["Revised sections"]) == current, row["Work ID"]
    cited = sorted((r for r in audit if r["Revised reference number"]),
                   key=lambda r: int(r["Revised reference number"]))
    assert len(cited) == len(entries) == len(sections) and cited
    assert list(sections) == [key for key, _ in entries]
    for n, ((key, locator), row) in enumerate(zip(entries, cited), 1):
        expected = row["Canonical DOI"] or row["Evidence URL"]
        assert int(row["Revised reference number"]) == n and expected.casefold() == locator.casefold()
        assert row["Revised sections"] == ", ".join(sections[key])
    return len(cited), len(audit)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_curves()
    citations, records = check_references()
    print(f"Verified 221 sections, four branch-parameter rows, and all {citations} citations in {records} study records.")
