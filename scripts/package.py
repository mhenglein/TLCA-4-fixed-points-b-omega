#!/usr/bin/env python3
"""Check the tracked file manifest and the portable project ZIP. Use --write to rebuild."""
import argparse
import hashlib
from pathlib import Path
import subprocess
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = "CHECKSUMS.sha256"
ARCHIVE = "output/tlca-4-local.zip"
PREFIX = "TLCA-4-fixed-points-b-omega/"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main(write):
    require((ROOT / ".git").exists(), "Run from a Git checkout of the TLCA 4 project")
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")
    names = set(filter(None, tracked))
    require({ARCHIVE, MANIFEST} <= names, "Missing tracked archive or manifest")
    files = {}
    for name in sorted(names):
        path = ROOT / name
        require(path.is_file() and path.resolve() == path and not name.startswith("work/"),
                f"Unexpected path: {name}")
        if name not in (MANIFEST, ARCHIVE):
            files[name] = path.read_bytes()
    sums = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n"
                   for name, data in files.items()).encode()
    files[MANIFEST] = sums
    if write:
        with ZipFile(ROOT / ARCHIVE, "w") as z:
            for name, data in files.items():
                info = ZipInfo(PREFIX + name)
                info.external_attr = 0o100644 << 16
                z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
        (ROOT / MANIFEST).write_bytes(sums)

    require((ROOT / MANIFEST).read_bytes() == sums, "File list or SHA-256 mismatch")
    with ZipFile(ROOT / ARCHIVE) as z:
        require(sorted(z.namelist()) == sorted(PREFIX + name for name in files),
                "Unexpected ZIP contents")
        for name, data in files.items():
            require(z.read(PREFIX + name) == data, f"ZIP mismatch: {name}")
    print(f"PASS: {len(files) - 1} file hashes and {len(files)} ZIP entries")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="Refresh the manifest and ZIP")
    main(cli.parse_args().write)
