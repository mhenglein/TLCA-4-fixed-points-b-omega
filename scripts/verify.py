#!/usr/bin/env python3
"""Rebuild TLCA 4 and replay an import root in an empty Lean kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent.parent
WORK = ROOT / "work"
SRC = ROOT / "sources"
DM = SRC / "deepmind"
ARCHIVE = SRC / "min2_final5.tar.gz"
CHEN_HASH = "70d869915b1294807708ba0835bc73cc8ffa9dc35ed74276a53dcadf2443acab"
VERSIONS = {"standalone": ("4.33.1", "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"),
            "integrated": ("4.36.0", "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9")}
REWRITE = "PaperLib/Logic/ProofTheory/Rewriting.lean"
REWRITE_BLOB = "1cb6e093c36ed66db1cb7150dbc1edbd19f263ae"
CHECKS = ["Prefix", "Compare", "Boehm", "Statman", "Bindings", "CheckStandalone"]
MORE = ["Bridge", "Weak", "Words", "CheckIntegrated"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXCEPTIONS = {
    "TBeta.church_rosser": {"propext", "Quot.sound"},
    "TBeta.G2.sigma_zero_control": {"propext", "Quot.sound"},
    "Papers.arxiv_2609_21765.nonuniformFix_reflTransGen_iterApp": {"propext", "Quot.sound"},
    "TLCA4.Weak.simulate": {"propext"},
    "TLCA4.Weak.weak_to_beta": {"propext"},
    "TLCA4.Weak.beta_to_betaEta": set(),
    "TLCA4.Boehm.unary_depth": set(),
}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|run_tac|run_elab)\b")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(source, output):
    names = re.findall(r"^#print axioms (\S+)$", source.read_text(), re.M)
    require(names and len(names) == len(set(names)), f"Missing or duplicate checks in {source}")
    actual = {}
    for line in output.splitlines():
        m = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        if m:
            name, value = m.groups()
            require(name not in actual, f"Duplicate output: {name}")
            actual[name] = sorted(value.split(", ")) if value else []
    require(set(names) == set(actual), f"Wrong audit coverage: {set(names) ^ set(actual)}")
    for name, values in actual.items():
        require(values == sorted(EXCEPTIONS.get(name, AXIOMS)), f"Unexpected axioms: {name} {values}")
    return actual


def compare_receipts(actual, expected):
    """Require identical evidence, allowing the platform triple alone to change."""
    def normalized(receipt):
        version, commit = VERSIONS[receipt["mode"]]
        header = f"Lean (version {version}, "
        footer = f", commit {commit}, Release)"
        build = receipt["lean"]
        require(build.startswith(header) and build.endswith(footer), "Unexpected Lean build")
        target = build[len(header):-len(footer)]
        require(re.fullmatch(r"[A-Za-z0-9_.-]+", target), "Unexpected Lean target")
        return {**receipt, "lean": header + "<platform>" + footer}

    a, b = normalized(actual), normalized(expected)
    differences = sorted(key for key in a.keys() | b.keys() if key not in a or key not in b
                         or a[key] != b[key])
    require(not differences, f"Replay differs from the recorded receipt: {differences}")


def run(mode, record, compare):
    full = mode == "integrated"
    version, commit = VERSIONS[mode]
    WORK.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=mode + "-", dir=WORK))
    print(f"{mode} in {out.relative_to(ROOT)}", flush=True)
    env = dict(os.environ, TMPDIR=str(out), MATHLIB_CACHE_DIR=str(WORK / "cache"),
               GIT_TERMINAL_PROMPT="0", LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "2"))
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_TOOLCHAIN"):
        env.pop(key, None)
    key = "LEAN_" + version.replace(".", "_") + "_BIN"
    folder = Path(os.environ.get(key, Path.home() / ".local/share/lean" / version / "bin"))
    if folder.is_dir():
        env["PATH"] = str(folder) + os.pathsep + env["PATH"]
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v" + version
    log = out / "run.log"

    def cmd(*args, cwd=out):
        p = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        with log.open("a") as f:
            print("$", *args, file=f)
            f.write(p.stdout)
        require(p.returncode == 0, f"{args} failed. See {log}\n{p.stdout[-2500:]}")
        return p.stdout.strip()

    lean = cmd("lean", "--version")
    require(f"version {version}," in lean and commit in lean, f"Check {key}. Found {lean}")
    require("+" + commit[:7] in cmd("lake", "--version"), "Lake revision mismatch")
    require(sha(ARCHIVE) == CHEN_HASH, "Wrong Chen archive")
    with tarfile.open(ARCHIVE) as tar:
        for entry in tar:
            path = Path(entry.name)
            require(path.parts[0] == "min2" and ".." not in path.parts and
                    (entry.isfile() or entry.isdir()), "Unexpected archive entry")
            if entry.isfile():
                (out / path).parent.mkdir(parents=True, exist_ok=True)
                (out / path).write_bytes(tar.extractfile(entry).read())
    chen = out / "min2"
    require((chen / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "Chen pin")
    inputs = [ROOT / "formal" / (n + ".lean") for n in CHECKS + (MORE if full else [])]
    if full:
        require(set(inputs) == set((ROOT / "formal").glob("*.lean")), "Local proof module list")
    pins = [ARCHIVE, Path(__file__).resolve()]
    external = list((chen / "TBeta").glob("*.lean")) + list((chen / "LeanJudge").glob("*.lean"))
    require(len(external) == 12, "Chen module count")
    paths = [out, chen / ".lake/build/lib/lean"]
    deps = {}
    if full:
        pins.append(SRC / "deepmind.sha256")
        for line in pins[-1].read_text().splitlines():
            digest, name = line.split()
            require(sha(ROOT / name) == digest, f"Wrong input: {name}")
        upstream = out / "imamura"
        shutil.copytree(DM, upstream)
        files = list((upstream / "Papers").rglob("*.lean"))
        require(len(files) == 7, "Imamura module count")
        external += files
        packages = WORK / "upstream/.lake/packages"
        packages.mkdir(parents=True, exist_ok=True)
        (upstream / ".lake").mkdir()
        (upstream / ".lake/packages").symlink_to(packages, target_is_directory=True)
        for p in json.loads((DM / "lake-manifest.json").read_text())["packages"]:
            name = p["name"].strip("«»")
            repo = packages / name
            rev = deps[name] = p["rev"]
            if not repo.exists():
                print(f"Fetching {name} at {rev[:12]}", flush=True)
                cmd("git", "init", "-q", repo)
                cmd("git", "remote", "add", "origin", p["url"], cwd=repo)
                cmd("git", "fetch", "--depth=1", "origin", rev, cwd=repo)
                if name == "PaperLib":
                    cmd("git", "sparse-checkout", "set", "--no-cone", "/lake*",
                        "/lean-toolchain", "/LICENSE", "/" + REWRITE, cwd=repo)
                cmd("git", "checkout", "--detach", rev, cwd=repo)
            require(cmd("git", "rev-parse", "HEAD", cwd=repo) == rev, f"Wrong revision of {name}")
            require(not cmd("git", "status", "--porcelain", "--untracked-files=all", cwd=repo),
                    f"Tracked or untracked changes in dependency {name}")
            if name == "PaperLib":
                require(cmd("git", "hash-object", REWRITE, cwd=repo) == REWRITE_BLOB, "Rewriting blob")
            paths.append(repo / ".lake/build/lib/lean")
        print("Building the seven Imamura modules", flush=True)
        cmd("lake", "build", cwd=upstream)
        for file in files:
            require((upstream / ".lake/build/lib/lean" / file.relative_to(upstream)
                     .with_suffix(".olean")).exists(), f"Missing build of {file}")
        paths.append(upstream / ".lake/build/lib/lean")
    for f in external + inputs:
        require(not FORBIDDEN.search(f.read_text()), f"Check proof source: {f}")
    hashes = {str(p.relative_to(ROOT)): sha(p) for p in pins + inputs}
    print("Building Chen and checking the upstream signatures", flush=True)
    cmd("lake", "build", cwd=chen)
    chen_audit = audit(chen / "Audit.lean", cmd("lake", "env", "lean", "Audit.lean", cwd=chen))
    require(len(chen_audit) == 10, "Chen audit count")
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in paths if p.is_dir())
    checks = {}
    for f in inputs:
        print(f"Checking {f.name}", flush=True)
        output = cmd("lean", "-DwarningAsError=true", "-R", f.parent, "-o", out / (f.stem + ".olean"), f)
        if f.stem.startswith("Check"):
            checks.update(audit(f, output))
    require(len(checks) == (53 if full else 23), "Local audit count")
    target = inputs[-1].stem
    print(f"Replaying {target} with all imports in a fresh Lean kernel", flush=True)
    replay = cmd("leanchecker", "--fresh", "--verbose", target)
    require(f"replaying {target} with --fresh" in replay, "No fresh replay report")
    require(all(sha(ROOT / name) == h for name, h in hashes.items()), "Input changed during check")
    receipt = {"mode": mode, "lean": lean, "sha256": hashes, "packages": deps,
               "scanned_modules": len(external + inputs), "chen_audit": chen_audit,
               "axioms": checks, "fresh_replay": target, "exit_code": 0}
    result = out / "receipt.json"
    result.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    reference = ROOT / "results" / (mode + ".json")
    if compare:
        compare_receipts(receipt, json.loads(reference.read_text()))
        print(f"Matched results/{mode}.json including axiom sets and input hashes", flush=True)
    if record:
        reference.parent.mkdir(exist_ok=True)
        shutil.copyfile(result, reference)
    print(f"PASS {mode}: {len(checks)} local axiom reports, 10 upstream, fresh {target}", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=["standalone", "integrated", "all"], default="all", nargs="?")
    output = cli.add_mutually_exclusive_group()
    output.add_argument("--record", action="store_true", help="Replace receipts only after passing")
    output.add_argument("--compare", action="store_true", help="Check against recorded receipts")
    args = cli.parse_args()
    for m in VERSIONS if args.mode == "all" else [args.mode]:
        run(m, args.record, args.compare)
