#!/usr/bin/env python3
"""Check the source witnesses in history.tsv without building or installing third-party code.

Use --source with a local checkout, --first-zip with a saved ZIP and
--trees with the directory of saved GitHub tree JSON files. With
--remote, the corresponding public sources are retrieved in memory.
"""
from __future__ import annotations

import argparse
import csv
from functools import lru_cache
import hashlib
import io
import json
from pathlib import Path
import re
import tarfile
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
REPO = "edwinboston1-svg/Clay-Complete-Yang-Mills-III"
REV = "ecfd02bb316d5c9abec0ad3da2c6ea2a5952bf52b9373dbe080f7411e0563957"
FIRST = "a78876abeea9789dc6d1d569c75edcfffbf5eeeaad467d41c7a05b94cf80a2f8"
UNPACKED = "021377b4d3f6c2a15e143dddee14ce48701ff7ef99a5f75c7f034b29b2d7c2e2"
ALL = "4c211eaf46b6c32b4f26ab940fb1336c7a897eaf85c850a9c0d8b7d2a23b7598"
ZIP_NAME = "clay_master_assembly_4d.zip"
ZIP_DIGEST = "3a42099be846734106877986204d2746450a0a817860343d1468d6492f540c2f"
TARGET = "MultiChannelGlaserBoostAndOPE4D"
ROOTS = (TARGET, "MultiChannelOSReconstruction4D", "MultiChannelContinuumDischarges4D",
         "MultiChannelTubeBoundO3WeylAndLoopNorm4D")
API = f"https://api.github.com/repos/{REPO}"
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta) +)*import[ \t]+(?:all )?"
                    r"Aperanton\.([A-Za-z0-9_]+)[ \t]*(?:--.*)?$")
MODULE = re.compile(r"Aperanton/([A-Za-z0-9_]+)\.lean")


def require(ok: bool, msg: str):
    if not ok:
        raise SystemExit(msg)


def blob(data: bytes) -> str:
    return hashlib.sha256(b"blob %d\0" % len(data) + data).hexdigest()


def read_url(url: str, limit: int = 12_000_000) -> bytes:
    request = urllib.request.Request(url, headers={"User-Agent": "TensorOS-source-comparison"})
    with urllib.request.urlopen(request, timeout=130) as response:
        body = response.read(limit + 1)
    require(len(body) <= limit, f"Oversized response for {url}")
    return body


@lru_cache(maxsize=2048)
def imports(data: bytes):
    # This fixed data set uses ordinary one-line Aperanton imports.
    text = data.decode("utf-8")
    clean = re.sub(r'/-.*?-/|--[^\n]*|"(?:[^"\\]+|\\.)*"', '', text, flags=re.S)
    edges = IMPORT.findall(clean)
    require(edges == IMPORT.findall(text), "ambiguous import spelling")
    return edges


def closure(modules: dict[str, bytes], target: str):
    remaining = [target]
    found = set()
    while remaining:
        name = remaining.pop()
        if name in found:
            continue
        found.add(name)
        remaining.extend(imports(modules[name]))
    return found


def zip_witness(data: bytes) -> dict[str, bytes]:
    require(hashlib.sha256(data).hexdigest() == ZIP_DIGEST, "early archive digest")
    result = {}
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for name in z.namelist():
            path = name.removeprefix("clay_master_assembly_4d/")
            if match := MODULE.fullmatch(path):
                require(match[1] not in result, f"duplicate member {name}")
                result[match[1]] = z.read(name)
    require(len(result) == 1011, "early module count")
    return result


def unpack(data: bytes) -> dict[str, bytes]:
    result = {}
    total = 0
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
        for entry in tar:
            path = entry.name.partition("/")[2]
            if not entry.isfile() or not (match := MODULE.fullmatch(path)):
                continue
            total += entry.size
            require(total <= 500_000_000, "oversized source")
            require(match[1] not in result, f"duplicate member {path}")
            result[match[1]] = tar.extractfile(entry).read()
    return result


def table_digest(table: dict[str, str]) -> str:
    payload = "".join(f"{key}\t{table[key]}\n" for key in sorted(table))
    return hashlib.sha256(payload.encode("ascii")).hexdigest()


def tree_info(record: dict):
    require(record.get("truncated") is False, "truncated tree")
    table = {}
    for row in record["tree"]:
        if m := MODULE.fullmatch(row["path"]):
            require(row["type"] == "blob", "unexpected object")
            table[m[1]] = row["sha"]
    return table


def sources(path: Path | None) -> dict[str, bytes]:
    if path and path.is_dir():
        modules = {file.stem: file.read_bytes()
                   for file in (path / "Aperanton").glob("*.lean")}
    elif path:
        modules = unpack(path.read_bytes())
    else:
        modules = unpack(read_url(f"https://codeload.github.com/{REPO}/tar.gz/{REV}", 120_000_000))
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="checkout or codeload tar.gz at REV")
    parser.add_argument("--first-zip", type=Path)
    parser.add_argument("--trees", type=Path)
    parser.add_argument("--remote", action="store_true", help="retrieve missing inputs from GitHub")
    args = parser.parse_args()
    if not args.remote and not (args.source and args.first_zip and args.trees):
        parser.error("supply the three inputs or select --remote")
    modules = sources(args.source)
    with (HERE / "history.tsv").open() as src:
        records = list(csv.DictReader(src, delimiter="\t"))
    latest = {key: blob(data) for key, data in modules.items()}
    require(table_digest(latest) == records[-1]["module_list_sha256"], "current source list")
    cone = closure(modules, TARGET)
    require(len(cone) == 550, "unexpected import count")
    print(f"{len(modules)} modules, {len(cone)} in the chosen import closure")
    archive = (args.first_zip.read_bytes() if args.first_zip else
               read_url(f"https://raw.githubusercontent.com/{REPO}/{FIRST}/{ZIP_NAME}", 20_000_000))
    early = zip_witness(archive)
    early_list = {key: blob(data) for key, data in early.items()}
    require(all(early[key] == modules[key] for key in ROOTS), "key file mismatch")
    require(all(imports(early[k]) == imports(modules[k]) for k in cone & early.keys()),
            "imports differ in an early file")
    with (HERE / "chain.tsv").open() as manifest:
        selected = list(csv.DictReader(manifest, delimiter="\t"))
    slices = {row["module"] for row in selected}
    require(len(selected) == len(slices) == 91 and slices <= cone, "chain modules")
    for row in selected:
        name = row["module"]
        require(str(int(name in early)) == row["in_zip"], f"ZIP presence {name}")
        if name in early:
            require(early[name] == modules[name], f"changed ZIP source {name}")
    require(len(slices & early.keys()) == 79, "unexpected ZIP coverage")
    print(f"Early ZIP contains {len(slices & early.keys())} of {len(slices)} selected sources")
    if args.trees:
        stamps = json.loads((args.trees / "history.json").read_text())
        dates = {item["sha"]: item["committer"] for item in stamps}
    else:
        stamps = json.loads(read_url(f"{API}/commits?sha={REV}&per_page=100"))
        dates = {row["sha"]: row["commit"]["committer"]["date"] for row in stamps}
    require(len(records) == 30 and dates == {r["commit"]: r["committer_utc"] for r in records},
            "commit list")
    first_full = first_selection = None
    for row in records:
        rev = row["commit"]
        data = (json.loads((args.trees / f"tree-{rev[:9]}.json").read_text())
                if args.trees else
                json.loads(read_url(f"{API}/git/trees/{rev}?recursive=1")))
        table = tree_info(data)
        require(data["sha"] == rev and len(table) == int(row["lean_modules"])
                and table_digest(table) == row["module_list_sha256"], f"tree {rev}")
        if rev == FIRST:
            require(any(x["path"] == ZIP_NAME and x["sha"] == blob(archive)
                        for x in data["tree"]), "ZIP blob")
        if rev == UNPACKED:
            require(early_list == table, "ZIP vs unpacked module list")
        count = sum(table.get(name) == latest[name] for name in ROOTS)
        missing = len(cone - table.keys())
        changed = sum(table[name] != latest[name] for name in cone & table.keys())
        require([count, missing, changed] == [int(row[k]) for k in
                ("key_files_identical", "closure_missing", "closure_changed")], f"totals {rev}")
        if first_selection is None and all(table.get(k) == latest[k] for k in slices):
            first_selection = rev
        if not missing and not changed and first_full is None:
            first_full = rev
    require(first_selection == first_full == ALL, "unexpected first complete tree")
    print(f"Checked {len(records)} commit trees and the early ZIP against {REV[:12]}")
    print(f"First tree with identical import closure in this comparison: {first_full}")


if __name__ == "__main__":
    main()
