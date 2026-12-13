#!/usr/bin/env python3
"""Check the LaTeX bundle, tracked file manifest and portable ZIP. Use --write to rebuild."""
import argparse
import hashlib
from pathlib import Path
import subprocess
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = "CHECKSUMS.sha256"
ARCHIVE = "output/tlca-4-local.zip"
SOURCE = "output/tlca-4-source.zip"
PREFIX = "TLCA-4-fixed-points-b-omega/"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def check_archive(name, files, write):
    path = ROOT / name
    if write:
        with ZipFile(path, "w") as z:
            for entry, data in files.items():
                info = ZipInfo(entry)
                info.external_attr = 0o100644 << 16
                z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(path) as z:
        require(sorted(z.namelist()) == sorted(files), f"Unexpected ZIP contents: {name}")
        for entry, data in files.items():
            require(z.read(entry) == data, f"ZIP mismatch: {name}, {entry}")


def main(write):
    require((ROOT / ".git").exists(), "Run from a Git checkout of the TLCA 4 project")
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    names = set(filter(None, tracked))
    require({ARCHIVE, SOURCE, MANIFEST} <= names, "Missing tracked archive or manifest")
    for name in names:
        path = ROOT / name
        require(path.resolve() == path and not name.startswith("work/"),
                f"Unexpected path: {name}")
        if name not in (ARCHIVE, SOURCE, MANIFEST):
            require(path.is_file(), f"Missing tracked file: {name}")

    sources = {name: (ROOT / "paper" / name).read_bytes()
               for name in ("tlca-4.tex", "references.bib")}
    require(all("paper/" + name in names for name in sources), "Track the manuscript inputs first")
    check_archive(SOURCE, sources, write)

    # The small source archive is itself covered by the manifest and the full ZIP.
    files = {name: (ROOT / name).read_bytes()
             for name in sorted(names - {MANIFEST, ARCHIVE})}
    sums = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                   for name, data in files.items()).encode()
    if write:
        (ROOT / MANIFEST).write_bytes(sums)
    require((ROOT / MANIFEST).read_bytes() == sums, "File list or SHA-256 mismatch")
    files[MANIFEST] = sums
    check_archive(ARCHIVE, {PREFIX + name: data for name, data in files.items()}, write)
    print(f"PASS: {len(files) - 1} file hashes and {len(files)} ZIP entries "
          f"plus {len(sources)} standalone LaTeX inputs")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="Refresh both ZIPs and the manifest")
    main(cli.parse_args().write)
