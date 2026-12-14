#!/usr/bin/env python3
"""Build the TLCA 4 paper from LaTeX or check the repository PDF byte for byte."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / "paper/tlca-4.tex"
BIB = ROOT / "paper/references.bib"
PDF = ROOT / "output/pdf/tlca-4.pdf"
WORK = ROOT / "work"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare without replacing the PDF")
    parser.add_argument("--only-cached", action="store_true", help="Use cached TeX packages only")
    args = parser.parse_args()

    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK, prefix="paper-") as folder:
        tmp = Path(folder)
        for source in (SOURCE, BIB):
            shutil.copyfile(source, tmp / source.name)
        # Fix the PDF timestamp and keep the input filename independent of the checkout.
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797206400", RAYON_NUM_THREADS="1", TMPDIR=folder)
        env.setdefault("TECTONIC_CACHE_DIR", str(WORK / "tectonic-cache"))
        cmd = ["tectonic", "--untrusted", "--keep-logs"]
        if args.only_cached:
            cmd.append("--only-cached")
        subprocess.run(cmd + [SOURCE.name], cwd=tmp, env=env, timeout=180, check=True)

        problems = []
        for ext in (".log", ".blg"):
            log = (tmp / SOURCE.with_suffix(ext).name).read_text(errors="replace")
            for line in log.splitlines():
                if line.startswith(("Overfull ", "Missing character:", "Warning--")) or " Warning:" in line:
                    problems.append(line)
        if problems:
            raise SystemExit("\n".join(problems))

        built = tmp / PDF.name
        if args.check:
            if not PDF.is_file() or built.read_bytes() != PDF.read_bytes():
                raise SystemExit("PDF mismatch. Check the toolchain and rebuild with scripts/render.py")
            print("PASS: clean LaTeX build matches the repository PDF byte for byte")
        else:
            PDF.parent.mkdir(parents=True, exist_ok=True)
            built.replace(PDF)
            print(f"Wrote {PDF.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
