#!/usr/bin/env python3
"""Build the flat Hexagon LaTeX source package anthony-2026-hexagon.zip."""
import re
import shutil
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "arxiv.tex"
OUT_DIR = ROOT / "hexagon"
MAIN = "anthony-2026.tex"
ZIP = ROOT / "anthony-2026-hexagon.zip"

FIG_RE = re.compile(r"(\\includegraphics(?:\[[^\]]*\])?\{)figures/([^}]+\.png)\}")


def main() -> int:
    if not TEX.is_file():
        sys.exit("arxiv.tex not found; run python3 scripts/generate_writeup.py first")
    tex = TEX.read_text(encoding="utf-8")
    figs: list[str] = []

    def fig(m: re.Match) -> str:
        if m.group(2) not in figs:
            figs.append(m.group(2))
        return m.group(1) + m.group(2) + "}"

    tex, n_fig = FIG_RE.subn(fig, tex)
    for bad in ("figures/", "\\lstinputlisting", "\\input{", "\\include{"):
        if bad in tex:
            sys.exit(f"unresolved external reference left in tex: {bad}")

    if OUT_DIR.exists():
        shutil.rmtree(OUT_DIR)
    OUT_DIR.mkdir()
    (OUT_DIR / MAIN).write_text(tex, encoding="utf-8")
    for f in figs:
        shutil.copy2(ROOT / "figures" / f, OUT_DIR / f)
    shutil.copy2(ROOT / "references.bib", OUT_DIR / "references.bib")

    if ZIP.exists():
        ZIP.unlink()
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as zf:
        for p in sorted(OUT_DIR.iterdir()):
            zf.write(p, arcname=p.name)

    print(f"Built {ZIP.name} ({ZIP.stat().st_size} bytes, {len(list(OUT_DIR.iterdir()))} files, {n_fig} figure refs)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
