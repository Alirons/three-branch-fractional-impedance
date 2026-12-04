"""Compile the paper with LuaLaTeX, check its output, and pack the TeX sources."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "manuscript"


def build():
    tex_path = PAPER / "manuscript.tex"
    source = tex_path.read_text(encoding="utf-8")
    figures = re.findall(r"\\includegraphics(?:\[[^]]*\])?\{([^}]+)\}", source)
    assert len(figures) == len(set(figures)) == 5
    if shutil.which("latexmk") is None or shutil.which("lualatex") is None:
        raise SystemExit("Install latexmk and LuaLaTeX (TeX Live) to build the paper.")
    with TemporaryDirectory(prefix="tex-", dir=PAPER) as temp:
        work = Path(temp)
        command = ["latexmk", "-lualatex", "-interaction=nonstopmode", "-halt-on-error",
                   "-file-line-error", f"-outdir={work.name}", tex_path.name]
        subprocess.run(command, cwd=PAPER, check=True)
        log = (work / "manuscript.log").read_text(encoding="utf-8", errors="replace")
        problems = [r"Missing character:", r"There were undefined (?:references|citations)",
                    r"LaTeX Warning: (?:Reference|Citation) .+ undefined",
                    r"Label\(s\) may have changed", r"multiply[- ]defined"]
        for pattern in problems:
            if re.search(pattern, log, flags=re.IGNORECASE):
                raise RuntimeError(f"Unresolved LaTeX output: {pattern}")
        references = re.findall(r"\\bibitem\{([^}]+)\}", source)
        aux = (work / "manuscript.aux").read_text(encoding="utf-8")
        citations = [key for group in re.findall(r"\\cite\{([^}]+)\}", source)
                     for key in group.split(",")]
        compiled = re.findall(r"\\bibcite\{([^}]+)\}\{(\d+)\}", aux)
        expected = [(key, str(number)) for number, key in enumerate(references, start=1)]
        if (not references or len(references) != len(set(references))
                or set(citations) != set(references) or compiled != expected):
            raise RuntimeError("Citations, bibliography entries and compiled labels disagree.")
        pdf = work / "manuscript.pdf"
        output = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"])
        plain = " ".join(output.decode("utf-8").split())
        for phrase in ("Liangan Liu", "Hongkai Wang", "Yiru Zhang", "Xuequn Cheng",
                       "chengxuequn@ustb.edu.cn", "Introduction", "Conclusions",
                       *(f"Figure {i}" for i in range(1, len(figures) + 1)), "Table 1", "Table 2",
                       f"[{len(references)}]"):
            if phrase not in plain:
                raise RuntimeError(f"Missing in typeset PDF: {phrase}")
        if "??" in plain or "[?]" in plain:
            raise RuntimeError("Unresolved cross-reference in the PDF.")
        print(subprocess.check_output(["pdfinfo", str(pdf)], text=True))
        for line in log.splitlines():
            if "Overfull " in line:
                print(line)
        out = ROOT / "build"
        out.mkdir(exist_ok=True)
        shutil.copyfile(work / "manuscript.log", out / "manuscript.log")
        # Keep an existing good PDF until the new one has passed the checks.
        pdf.replace(PAPER / "manuscript.pdf")
        with ZipFile(out / "latex-source.zip", "w", ZIP_DEFLATED) as target:
            for name in [tex_path.name, *figures]:
                target.write(PAPER / name, arcname=name)


if __name__ == "__main__":
    build()
