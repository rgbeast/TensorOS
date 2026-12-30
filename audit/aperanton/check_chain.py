"""Reproduce the selected mathematical dependency chain of Aperanton.

Supply a pinned checkout, codeload archive or --remote. The generated
files go into a new directory under the work area, never into a checkout
of Aperanton. Without --prepare-only this requires Linux, bubblewrap,
Lean 4.35.0 and a prepared Mathlib. See README.md for scope.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_history import HERE, REV, TARGET, blob, closure, require, sources, table_digest

ROOT = HERE.parent.parent
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
MATH = re.compile(r"Mathlib(?:\.[A-Za-z0-9_]+)+")
MATH_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
LEAN_REV = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
FLAGS = ["-j2", "-Dbackward.privateInPublic=true", "-Dbackward.privateInPublic.warn=false",
         "-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false", "-Dlinter.all=false",
         "-DmaxSynthPendingDepth=3"]
AXIOMS = "[propext, Classical.choice, Quot.sound]"
REFLECTION = {"OSBorchersPositivityAndWightmanTarget4D", TARGET}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def project(src: Path, modules: dict[str, bytes]) -> list[str]:
    """Build import headers and retain literal lines at the recorded locations."""
    with (HERE / "history.tsv").open() as inp:
        latest = list(csv.DictReader(inp, delimiter="\t"))[-1]
    require(latest["commit"] == REV and latest["module_list_sha256"] ==
            table_digest({n: blob(b) for n, b in modules.items()}), "pinned module list")
    support = closure(modules, TARGET)
    require(len(support) == 550, "unexpected transitive imports")
    dest = src / "Aperanton"
    dest.mkdir()
    math = (HERE / "mathlib.txt").read_text().split()
    require(all(MATH.fullmatch(n) for n in math), "Mathlib list")
    (dest / "OSPrelude.lean").write_text(
        "module\n\n" + "".join(f"public import {n}\n" for n in math))
    opens = {}
    for line in (HERE / "opens.txt").read_text().splitlines():
        n, num, *words = line.split()
        key = (n, int(num))
        require(key not in opens and words, "duplicate or empty open")
        opens[key] = words
    with (HERE / "chain.tsv").open() as inp:
        records = list(csv.DictReader(inp, delimiter="\t"))
    graph = {}
    total = 0
    for row in records:
        name = row["module"]
        require(NAME.fullmatch(name) and name in support and name not in graph, name)
        data = modules[name]
        require(digest(data) == row["source_sha256"], f"source hash {name}")
        orig = data.decode("utf-8").splitlines()
        result = [""] * len(orig)
        for item in row["ranges"].split(","):
            first, _, end = item.partition("-")
            a, b = int(first), int(end or first)
            require(1 <= a <= b <= len(orig) and not any(result[a - 1:b]), item)
            result[a - 1:b] = orig[a - 1:b]
            total += b - a + 1
        for stem, num in list(opens):
            if stem != name:
                continue
            words = opens.pop((stem, num))
            pos = num - 1
            require(not result[pos] and orig[pos].startswith("open ") and
                    set(words) <= set(orig[pos].split()[1:]), f"open {name}:{num}")
            result[pos] = "open " + " ".join(words)
        # Lift only original transitive imports. Extra Mathlib imports replace
        # the broad upstream environment. No TensorOS proofs are accessible.
        deps = row["imports"].split()
        graph[name] = [d for d in deps if not MATH.fullmatch(d)]
        require(set(graph[name]) <= closure(modules, name) - {name}
                and all(d in graph for d in graph[name]), f"imports {name}")
        head = ["module", "public import Aperanton.OSPrelude"]
        head.extend("public import " + (d if MATH.fullmatch(d) else "Aperanton." + d)
                    for d in deps)
        head.append("@[expose] public section")
        if name in REFLECTION:
            # Private simp attributes from a legacy file are not exported
            # by its modular version. Restore one original rfl lemma locally.
            q = modules["ClayMillenniumSpec4D"].decode("utf-8").splitlines()
            head.extend(["section"] + q[51:58] + q[63:66] +
                        ["end", "end Aperanton.ClayMillenniumSpec4D", "end"])
        require(not any(result[:len(head)]), f"header too long {name}")
        result[:len(head)] = head
        encoded = ("\n".join(result).rstrip() + "\n").encode("utf-8")
        require(digest(encoded) == row["slice_sha256"], f"projected hash {name}")
        (dest / f"{name}.lean").write_bytes(encoded)
    require(not opens and len(graph) == 91 and total == 52_467, "projection totals")
    reached = {TARGET}
    for n in reversed(graph):
        if n in reached:
            reached.update(graph[n])
    require(reached == set(graph), "unused source modules")
    shutil.copyfile(HERE / "Composition.lean", src / "Composition.lean")
    shutil.copyfile(ROOT / "verification/Replay.lean", src / "Replay.lean")
    print(f"Matched {len(graph)} source and projection hashes, {total} selected lines", flush=True)
    return ["OSPrelude", *graph]


def sandbox(work: Path, env: Path, libraries: tuple[Path, ...] = ()) -> list[str]:
    toolchain, math = env / "toolchain", env / "mathlib4"
    require(shutil.which("bwrap"), "bubblewrap required to run external Lean sources")
    require((toolchain / "bin/lean").is_file(), "expected toolchain/bin/lean under --lean-env")
    head = subprocess.check_output(["git", "-C", math, "rev-parse", "HEAD"], text=True).strip()
    require(head == MATH_REV, f"unexpected Mathlib revision {head}")
    src, out = work / "src", work / "out"
    for sub in ("home", "logs", "tmp", "lib/lean/Aperanton"):
        (out / sub).mkdir(parents=True)
    packages = math / ".lake/packages"
    libs = ["/home/check/out/lib/lean", "/mathlib4/.lake/build/lib/lean"]
    libs.extend(f"/mathlib4/.lake/packages/{p.name}/.lake/build/lib/lean"
                for p in sorted(packages.iterdir()) if (p / ".lake/build/lib/lean").is_dir())
    mounts = []
    for i, lib in enumerate(libraries):
        require(lib.is_dir(), f"Missing verified library {lib}")
        target = f"/libraries/{i}"
        libs.insert(0, target)
        mounts.extend(["--ro-bind", str(lib.resolve()), target])
    cmd = ["bwrap", "--die-with-parent", "--unshare-net", "--unshare-pid", "--unshare-ipc",
           "--new-session", "--ro-bind", "/usr", "/usr", "--symlink", "usr/lib", "/lib",
           "--symlink", "usr/lib64", "/lib64", "--symlink", "usr/bin", "/bin",
           "--ro-bind", "/etc/ld.so.cache", "/etc/ld.so.cache",
           "--ro-bind", str(toolchain.resolve()), "/toolchain",
           "--ro-bind", str(math.resolve()), "/mathlib4",
           "--dev", "/dev", "--proc", "/proc", *mounts, "--ro-bind", str(src), "/home/check/src",
           "--bind", str(out), "/home/check/out", "--chdir", "/home/check/src", "--clearenv",
           "--setenv", "PATH", "/toolchain/bin:/usr/bin:/bin",
           "--setenv", "HOME", "/home/check/out/home", "--setenv", "LANG", "C.UTF-8",
           "--setenv", "LEAN_NUM_THREADS", "2", "--setenv", "LEAN_PATH", ":".join(libs)]
    for key in ("TMPDIR", "TEMP", "TMP"):
        cmd.extend(["--setenv", key, "/home/check/out/tmp"])
    cmd.append("lean")
    version = subprocess.check_output(cmd + ["--version"], text=True).strip()
    require("version 4.35.0," in version and LEAN_REV in version, version)
    return cmd


def execute(work: Path, env: Path, names: list[str]) -> None:
    cmd = sandbox(work, env)
    out = work / "out"

    def run(label: str, args: list[str]) -> str:
        log = out / "logs" / (label + ".log")
        with log.open("wb") as dest:
            status = subprocess.run(cmd + args, stdout=dest, stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf-8")
        require(status.returncode == 0 and "declaration uses 'sorry'" not in text,
                f"Failed {label}, see {log}\n{text[-1500:]}")
        return text

    def compile_one(name: str, stem: str) -> str:
        path = f"lib/lean/{stem}.olean"
        text = run(name, [*FLAGS, "-o", f"../out/{path}", f"{stem}.lean"])
        require((out / path).is_file(), f"missing {path}")
        return text

    for k, name in enumerate(names, 1):
        print(f"{k}/{len(names)} {name}", flush=True)
        compile_one(name, "Aperanton/" + name)
    print("Checking the composition and its dependencies", flush=True)
    report = compile_one("Composition", "Composition")
    client = (work / "src/Composition.lean").read_text()
    expected = [n if "." in n else "AperantonAudit." + n
                for n in re.findall(r"^#print axioms ([\w.]+)$", client, re.M)]
    require(len(expected) == len(set(expected)) == 29, "unexpected number of probes")
    canonical = "".join(f"'{n}' depends on axioms: {AXIOMS}\n" for n in expected)
    require(report.split() == canonical.split(), "unexpected #print axioms report")
    print("Rechecking the reachable proofs in the kernel", flush=True)
    replay = run("Replay", ["-j2", "--run", "Replay.lean", "Composition", "--support",
                           *("Aperanton." + n for n in names)])
    require(replay.endswith("TensorOS kernel replay passed\n") and
            "Axioms in the full closure " + AXIOMS in replay, "replay report")
    result = f"Revision {REV}\nLean {LEAN_REV}\nMathlib {MATH_REV}\n" + canonical + replay
    (out / "checks.txt").write_text(result)
    print(replay, end="")
    require(result == (HERE / "checks.txt").read_text(), "report differs from checks.txt")
    print("Matched all recorded chain checks")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("--source", type=Path, help="local source tree or codeload tar.gz")
    src.add_argument("--remote", action="store_true", help="fetch the pinned tar.gz")
    parser.add_argument("--work", type=Path, default=ROOT / ".work/aperanton-review",
                        help="parent for a new working directory")
    parser.add_argument("--prepare-only", action="store_true", help="stop after source verification")
    parser.add_argument("--lean-env", type=Path, default=os.environ.get("LEAN_ENV"),
                        help="prepared toolchain and Mathlib root")
    args = parser.parse_args()
    if not args.prepare_only and not args.lean_env:
        parser.error("provide --lean-env or LEAN_ENV for proof checking")
    args.work.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(dir=args.work.resolve(), prefix="chain-"))
    print(f"Isolated work directory {work}", flush=True)
    (work / "src").mkdir()
    names = project(work / "src", sources(args.source))
    if not args.prepare_only:
        execute(work, args.lean_env.resolve(), names)


if __name__ == "__main__":
    main()
