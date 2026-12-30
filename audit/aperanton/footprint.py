"""Trace proof dependencies in the isolated build and replay all safe declarations."""
from __future__ import annotations

import argparse
import csv
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_chain import AXIOMS, HERE, LEAN_REV, MATH_REV, REV, ROOT, digest, require, sandbox


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chain", required=True, type=Path, help="completed check_chain.py run")
    parser.add_argument("--lean-env", type=Path, default=os.environ.get("LEAN_ENV"))
    parser.add_argument("--inventory-only", action="store_true", help="omit the wider kernel replay")
    parser.add_argument("--save", action="store_true", help="record a successful complete run")
    args = parser.parse_args()
    if not args.lean_env:
        parser.error("provide --lean-env or LEAN_ENV")
    if args.save and args.inventory_only:
        parser.error("a report requires replay")

    chain = args.chain.resolve()
    checks = (HERE / "checks.txt").read_text()
    require((chain / "out/checks.txt").read_text() == checks, "check_chain.py must pass first")
    require((chain / "src/Composition.lean").read_bytes() == (HERE / "Composition.lean").read_bytes(),
            "composition client changed")
    with (HERE / "chain.tsv").open() as inp:
        rows = list(csv.DictReader(inp, delimiter="\t"))
    modules = ["Composition", "Aperanton.OSPrelude"]
    late = set()
    for row in rows:
        name = row["module"]
        path = chain / "src/Aperanton" / f"{name}.lean"
        require(digest(path.read_bytes()) == row["slice_sha256"], f"changed file {name}")
        modules.append("Aperanton." + name)
        if row["in_zip"] == "0":
            late.add(modules[-1])
    roots = re.findall(r"^'([\w.]+)' depends on axioms:", checks, re.M)
    require(len(modules) == len(set(modules)) == 93 and len(late) == 12 and len(roots) == 29,
            "unexpected inventory")
    work = Path(tempfile.mkdtemp(dir=chain.parent, prefix="footprint-"))
    print(f"Isolated inventory directory {work}", flush=True)
    src, out = work / "src", work / "out"
    src.mkdir()
    shutil.copyfile(ROOT / "verification/Replay.lean", src / "Replay.lean")
    shutil.copyfile(HERE / "Footprint.lean", src / "Footprint.lean")
    (src / "modules.txt").write_text("\n".join(modules) + "\n")
    (src / "roots.txt").write_text("\n".join(roots) + "\n")
    if args.inventory_only:
        (src / "inventory-only").touch()
    cmd = sandbox(work, args.lean_env.resolve(), (chain / "out/lib/lean",))

    def run(log: str, args: list[str]) -> str:
        path = out / "logs" / (log + ".log")
        with path.open("wb") as dest:
            status = subprocess.run(cmd + ["-j2", *args], stdout=dest, stderr=subprocess.STDOUT)
        text = path.read_text()
        require(status.returncode == 0, f"Failed {log}, see {path}\n{text[-1800:]}")
        return text

    require(not run("compile", ["-o", "../out/lib/lean/Replay.olean", "Replay.lean"]),
            "Replay.lean emitted diagnostics")
    lines = run("inventory", ["Footprint.lean"]).splitlines()
    totals, proofs, live, extra = {}, {}, {}, {}
    omitted = []
    if not args.inventory_only:
        report = lines[-2:]
        lines = lines[:-2]
    for line in lines:
        kind, key, *values = line.split("\t")
        if kind == "generated":
            require(len(values) == 3 and key in modules, f"bad unsafe entry {key}")
            require(values[0].endswith("._unsafe_rec") and values[1:] == ["false", "true"],
                    f"unexpected generated declaration {line}")
            omitted.append((key, " ".join(values)))
        elif kind == "module":
            require(key not in totals, "duplicate file")
            totals[key], proofs[key], extra[key] = map(int, values)
        else:
            require(kind == "live" and key not in live and len(values) == len(modules),
                    f"bad inventory line {line}")
            live[key] = dict(zip(modules, map(int, values)))
    require(list(totals) == modules and list(live) == ["Composition", *roots], "unexpected list")
    require(totals["Aperanton.OSPrelude"] == 0 and all(totals[m] > 0 for m in modules[2:]),
            "empty source or nonempty prelude")
    for m in modules:
        require(sum(1 for key, _ in omitted if key == m) == extra[m], f"unsafe inventory {m}")
    require(len(omitted) == 8, "unexpected helper count")
    for name, counts in live.items():
        require(all(0 <= counts[m] <= totals[m] for m in modules), f"invalid counts for {name}")
    require(live["Composition"]["Composition"] == totals["Composition"], "partial composition")
    require(all(live["Composition"][m] for m in modules[2:]), "unused projection")
    require(all(live[name][m] for m in late for name in roots[:6]), "early ZIP dependency")
    used = sum(live["Composition"][m] for m in modules[2:])
    require(f"Additional external dependencies selected for replay {used}\n" in checks,
            "composition dependency count differs")
    result = f"Revision {REV}\nLean {LEAN_REV}\nMathlib {MATH_REV}\n"
    result += "Root, external modules, external declarations, modules absent from early ZIP\n"
    table = ["\t".join(["module", "in_zip", "safe", "theorems", "unsafe_or_partial", *live.keys()])]
    for m in modules:
        tag = str(int(m not in late)) if m in modules[2:] else "-"
        table.append("\t".join([m, tag, str(totals[m]), str(proofs[m]), str(extra[m]),
                                *(str(v[m]) for v in live.values())]))
    for name, counts in live.items():
        hit = {m for m in modules[2:] if counts[m]}
        result += f"{name}, {len(hit)}, {sum(counts[m] for m in hit)}, {len(hit & late)}\n"
    counts = "\n".join(table) + "\n"
    (out / "footprint.tsv").write_text(counts)
    print(result, end="", flush=True)
    if args.inventory_only:
        return
    require(report == [f"Axioms in the full closure {AXIOMS}",
                       f"Replayed every safe declaration in the selection and client ({sum(totals.values())})"],
            "inconsistent replay")
    summary = f"Safe declarations {sum(totals.values())}, theorem declarations {sum(proofs.values())}\n"
    summary += f"Unsafe or partial declarations outside the proof closure {len(omitted)}\n"
    summary += "Module, declaration, unsafe flag, partial flag\n"
    for key, name in omitted:
        summary += f"{key} {name}\n"
    summary += "\n".join(report) + "\n"
    print(summary, end="", flush=True)
    result += summary
    (out / "footprint.txt").write_text(result)
    for path, value in ((HERE / "footprint.tsv", counts), (HERE / "footprint.txt", result)):
        if args.save:
            path.write_text(value)
        require(path.read_text() == value, f"different report {path.name}")
    print("Matched all recorded footprint checks")


if __name__ == "__main__":
    main()
