#!/usr/bin/env python3
"""Check the source manifest or replay a stock Lean build in fresh output."""
import argparse
import graphlib
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
GRAPH = "FormalConjecturesForMathlib.Combinatorics.SimpleGraph."
OFFICIAL = {
    GRAPH + "EdgeColouring": "3cfb94cb7964f8a6b39398e0ccd20c73eb77461f666f4e40a3c72b791669c1eb",
    GRAPH + "Ramsey": "6e52e0b8c4bb54f0a6dc53035577f48d4866008c7c23151f0ded8f17d4a82a91",
}
FOCUS = ['AuditOffDiagTrilogy']
COUNT = 14
TOTAL = 143
LIBS = {"Mathlib", "Lean", "Init", "Std", "Aesop", "Batteries", "Qq"}
AXIOM_LINE = re.compile(r"'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def inventory(name, prefix):
    result = {}
    for line in (HERE / name).read_text(encoding="utf-8").splitlines():
        sha, relative = line.split("  ")
        require(re.fullmatch(re.escape(prefix) + r"[\w]+\.lean", relative)
                and relative not in result, f"Invalid source entry {relative}")
        result[relative] = sha
    return result


def sources(tmp):
    files = {}
    def add(path, sha):
        require(path.stem not in files and not path.is_symlink(), f"Duplicate or link: {path}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == sha, f"Hash mismatch: {path}")
        files[path.stem] = path
    for path, sha in inventory("SOURCES_SHA256.txt", "src/").items():
        add(HERE / path, sha)
    require(set(files.values()) == set((HERE / "src").rglob("*.lean")), "Source inventory mismatch")
    if (HERE / "Companion.tar").exists():
        extra = inventory("COMPANION_SHA256.txt", "")
        with tarfile.open(HERE / "Companion.tar", "r:") as archive:
            for entry in archive:
                require(entry.isfile() and entry.name in extra, f"Unexpected member {entry.name}")
                path = tmp / entry.name
                with archive.extractfile(entry) as incoming, path.open("xb") as out:
                    shutil.copyfileobj(incoming, out)
                add(path, extra.pop(entry.name))
        require(not extra, "Missing companion source")
    require(len(files) == TOTAL, "Unexpected number of source files")
    deps = {}
    for name, f in sorted(files.items()):
        imports = re.findall(r"^[ \t]*(?:public )?import[ \t]+(?:all[ \t]+)?([\w.]+)",
                             f.read_text(encoding="utf-8"), re.MULTILINE)
        deps[name] = [x for x in imports if x.split(".")[0] not in LIBS and x not in OFFICIAL]
        require(set(deps[name]) <= files.keys(), f"Missing dependency for {name}")
    order = list(graphlib.TopologicalSorter(deps).static_order())
    return [(name, files[name]) for name in order]


def build(tmp, modules, expected):
    root = Path(os.environ["FORMAL_CONJECTURES_DIR"]).expanduser().resolve(strict=True)
    compiler = shutil.which(os.environ.get("LEAN_BIN", "lean"))
    require(compiler, "Set LEAN_BIN to a stock Lean 4.33.1 executable")
    obj = tmp / "lib"
    obj.mkdir()
    libraries = sorted((root / ".lake/packages").glob("*/.lake/build/lib/lean"))
    require(any((d / "Mathlib.olean").is_file() for d in libraries), "Prepare Mathlib first")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *libraries]))
    version = subprocess.check_output([compiler, "--version"], env=env, text=True)
    require(version.startswith("Lean (version 4.33.1,") and "819816b2e" in version, version)
    queue = []
    for mod, sha in OFFICIAL.items():
        f = root / (mod.replace(".", "/") + ".lean")
        require(hashlib.sha256(f.read_bytes()).hexdigest() == sha, f"Upstream mismatch: {mod}")
        queue.append((mod, f))
    seen = set()
    for name, f in queue + modules:
        dest = obj / (name.replace(".", "/") + ".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        print(name, flush=True)
        base = root if name in OFFICIAL else f.parent
        result = subprocess.run([compiler, "-t0", "-j2", "-DwarningAsError=true",
                                 f"--root={base}", "-o", dest, f], cwd=tmp,
                                env=env, capture_output=True, text=True)
        output = result.stdout + result.stderr
        require(result.returncode == 0 and dest.is_file(), output or name)
        if name in FOCUS:
            lines = [l for l in output.splitlines() if "depends on axioms:" in l]
            for line in lines:
                require(AXIOM_LINE.fullmatch(line) and line in expected and line not in seen,
                        f"Unexpected audit line: {line}")
                seen.add(line)
                print(line, flush=True)
    require(seen == expected, f"Missing audit lines: {expected - seen}")
    print(f"PASS: {len(modules)} local modules and {len(seen)} audited declarations")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sources-only", action="store_true", help="check files and import order without compilation")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        tmp = Path(folder)
        modules = sources(tmp)
        receipt = (HERE / "KERNEL_AUDIT_RECEIPT.txt").read_text(encoding="utf-8")
        lines = [l for l in receipt.splitlines() if "depends on axioms:" in l]
        require(len(set(lines)) == len(lines) == COUNT and all(map(AXIOM_LINE.fullmatch, lines)),
                "Invalid receipt")
        print(f"Source hashes, local import order and {COUNT} recorded axiom lists checked.")
        if not args.sources_only:
            build(tmp, modules, set(lines))


if __name__ == "__main__":
    main()
