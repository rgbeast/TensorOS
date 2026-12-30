#!/usr/bin/env python3
"""Rebuild TensorOS with shared dependency objects and replay its proofs.

Uses the pinned TensorWightman release's environment and graph checks.
All writes other than an optional report stay under .build/verify.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from urllib.request import urlopen

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".build/verify"
COMP = ROOT / "comparison"
APP = ROOT / "applications"
PC = "0f2fcd39f77b20be953110fc6179cd248b6613f0"
PC_DIGEST = "9267290a755a0e881bf45f675a45f07654ca99eeb935994dfcf4768a46ebafd6"
TW = "29dc10e95a256338594ace80c7468d945cf5fea1"
TW_HELPER = "de3153910a8f27282ff0b88acf0401e1e90766ee535d503fb8cbe77f3b98e2c1"
OS = "cf0904e34a7c146a9f312f601e3707dca4a87697"
GAUSS = "e28a381288f0c6cdd275f9fd84cfb1b20feea957"
CORE = "OSReconstruction.Wightman.Reconstruction.Core"
CORE_FIXED = "23897e2566d23fcdd197d21332170e1edbeebc5acc98eff8e637134d44dab987"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(cond, message):
    if not cond:
        raise SystemExit(message)


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def log(text):
    print(text, flush=True)


def options():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean-env", type=Path, default=os.getenv("LEAN_ENV"),
                     help="prepared Lean installation with toolchain/ and mathlib4/")
    cli.add_argument("--tensor", type=Path, default=ROOT / ".lake/packages/tensorWightman",
                     help="existing checkout at TensorWightman v1.0.0")
    cli.add_argument("--reuse-tensor", action="store_true",
                     help="read the dependency's verified checkpoints without rebuilding it")
    cli.add_argument("--scalar", choices=["none", "comparator", "production"], default="none",
                     help="also check the selected scalar interfaces")
    cli.add_argument("--pc141", type=Path, help="include the separate PC-141 client at v0.1.0")
    cli.add_argument("--pc-cache", type=Path,
                     help="read-only PC-141 .build/ with verified checkpoints, requires --pc141")
    cli.add_argument("--sources", type=Path, help="optional directory of module-relative sources")
    cli.add_argument("--upstream", type=Path, help="optional os-reconstruction/ source directory")
    cli.add_argument("--fetch", action="store_true", help="fetch missing pinned scalar sources")
    cli.add_argument("--resume", action="store_true", help="reuse matching trusted local objects")
    stage = cli.add_mutually_exclusive_group()
    stage.add_argument("--plan", action="store_true", help="check inputs only")
    stage.add_argument("--compile-only", action="store_true", help="omit kernel replay")
    record = cli.add_mutually_exclusive_group()
    record.add_argument("--save", action="store_true", help="save the report in verification/")
    record.add_argument("--match", action="store_true", help="compare with the saved report")
    args = cli.parse_args()
    if not args.lean_env:
        cli.error("set LEAN_ENV or use --lean-env")
    if (args.save or args.match) and (args.plan or args.compile_only or
                                     args.scalar == "comparator" or
                                     (args.pc141 and args.scalar != "production")):
        cli.error("--save and --match require a full core or production run")
    if args.pc_cache and not args.pc141:
        cli.error("--pc-cache requires --pc141")
    args.tensor = args.tensor.resolve()
    args.lake_deps = False
    return args


def environment(args):
    tmp = OUT / "tmp"
    tmp.mkdir(parents=True, exist_ok=True)
    os.environ.update(TMPDIR=str(tmp), TEMP=str(tmp), TMP=str(tmp), GIT_OPTIONAL_LOCKS="0",
                      PYTHONDONTWRITEBYTECODE="1", XDG_CACHE_HOME=str(OUT / "cache"))
    t = args.tensor
    require((t / ".git").exists(), f"Missing pinned TensorWightman checkout at {t}")

    def git(*command):
        return subprocess.check_output(["git", *command], cwd=t, text=True).strip()

    require(git("rev-parse", "HEAD") == TW and
            not git("status", "--porcelain", "--untracked-files=no"), f"Check {t} at {TW}")
    helper = t / "verification/build.py"
    require(sha(helper) == TW_HELPER, "Wrong dependency build helper")
    spec = importlib.util.spec_from_file_location("tensor_build", helper)
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    # Only the helper's temporary directory uses this global.
    api.TENSOR_OUT = OUT
    inst = api.Installation(args)
    require((ROOT / "lean-toolchain").read_bytes() == (t / "lean-toolchain").read_bytes(),
            "Different Lean toolchains")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    require({p["name"]: p["rev"] for p in manifest} == dict(inst.pins, tensorWightman=TW)
            and all(p["type"] == "git" for p in manifest), "Incorrect dependency pins")
    modules, graph = api.tensor_sources()
    digest = api.fingerprint(t, api.tensor_inputs(modules))
    require((t / "verification/checks.txt").read_text().endswith(digest + "\n"),
            "Dependency sources differ from the verified release")
    return api, inst, modules, graph, digest


def tensor_objects(args, api, inst, modules, graph):
    if not args.reuse_tensor:
        return api.build(inst, args.tensor, OUT / "tensor", modules, graph, args.resume)
    return cached_objects(api, inst, args.tensor / ".lake/verify", modules, graph)


def cached_objects(api, inst, folder, modules, graph, prior=""):
    lib = folder / "lib/lean"
    expected = {api.parts(lib, m)[0] for m in modules}
    require(set(lib.rglob("*.olean")) == expected, f"Unexpected or missing files at {lib}")
    keys = {}
    for name, deps in graph.items():
        files = api.parts(lib, name)
        record = folder / "checkpoints" / (name + ".json")
        require(record.is_file() and all(p.is_file() for p in files), f"No checkpoint for {name}")
        data = json.loads(record.read_text())
        inputs = api.key([inst.id, prior, name, sha(modules[name]), [keys[d] for d in deps]])
        require(data["inputs"] == inputs and data["outputs"] == api.fingerprint(lib, files),
                f"Invalid dependency checkpoint at {name}")
        keys[name] = api.key(data)
    log(f"Read-only dependency checkpoints validated for {len(keys)} modules")
    return lib, api.key(keys)


def pc_sources(root):
    layers = sorted((root / "upstream").rglob("*.lean"))
    clients = sorted(root.glob("PC141*.lean"))
    for folder in ["limits", "free", "probe", "examples"]:
        clients += sorted((root / folder).glob("PC141*.lean"))
    clients.append(root / "probe/StressRows.lean")
    applications = {p.stem: p for p in [*layers, *clients]}
    observations = {p.stem: p for p in sorted((root / "observations").glob("PC141*.lean"))}
    require((len(layers), len(clients), len(applications), len(observations)) == (587, 23, 610, 11)
            and not applications.keys() & observations.keys(), "Incorrect PC-141 module inventory")
    return applications, observations


def pc_graph(args, api, tw):
    if not args.pc141:
        return None
    root = args.pc141.resolve()
    pc, obs = pc_sources(root)
    require(not tw.keys() & (pc.keys() | obs.keys()), "Overlapping PC-141 and tensor sources")
    digest = api.fingerprint(root, [*pc.values(), *obs.values(), *(root / c for c in api.CONFIG)])
    require(digest == PC_DIGEST, f"Unexpected PC-141 inputs, use the sources at {PC}")
    ag = api.order(pc, allowed=set(tw))
    og = api.order(obs, allowed=tw.keys() | pc.keys())
    return root, pc, ag, obs, og


def pc_objects(args, api, inst, graph, tlib, tid):
    root, pc, ag, obs, og = graph
    if args.pc_cache:
        cache = args.pc_cache.resolve()
        cl, cid = cached_objects(api, inst, cache / "verify", pc, ag, tid)
        ol, oid = cached_objects(api, inst, cache / "observations", obs, og, cid)
    else:
        cl, cid = api.build(inst, root, OUT / "pc141", pc, ag, args.resume,
                            libs=[tlib], prior=tid)
        ol, oid = api.build(inst, root, OUT / "observations", obs, og, args.resume,
                            libs=[cl, tlib], prior=cid)
    return [ol, cl], oid


def pc_client(api, mods, tw, graph):
    modules = {"PC141OS": APP / "PC141OS.lean"}
    api.order(modules, allowed=tw.keys() | mods.keys() | graph[1].keys() | graph[3].keys())
    files = [*modules.values(), APP / "Checks.lean"]
    for path in files:
        require(not re.search(r"(?m)^\s*(?:unsafe|partial|axiom|opaque|sorry|admit)\b",
                              path.read_text()), f"Unexpected declaration or placeholder in {path}")
    return {m: (APP, path) for m, path in modules.items()}, api.fingerprint(ROOT, files)


def inventory(args):
    if args.scalar == "none":
        return {}
    rows = {}
    for f in [args.tensor / "comparison/sources.tsv", COMP / "sources.tsv"]:
        for line in f.read_text().splitlines():
            m, url, digest = line.split("\t")
            require(m not in rows and re.fullmatch(r"\w+(?:\.\w+)*", m) and
                    re.fullmatch("[a-f0-9]{64}", digest), f"Bad manifest entry for {m}")
            prefixes = (f"https://raw.githubusercontent.com/xiyin137/OSreconstruction/{OS}/",
                        f"https://raw.githubusercontent.com/mrdouglasny/gaussian-field/{GAUSS}/")
            require(url.startswith(prefixes) and url.endswith("/" + m.replace(".", "/") + ".lean"),
                    f"Invalid pinned URL for {m}")
            rows[m] = (url, digest)
    require(len(rows) == 54 and "Definitions" in rows, "Incomplete upstream manifest")
    return rows if args.scalar == "production" else {"Definitions": rows["Definitions"]}


def inputs(args, entries):
    root = OUT / "sources"
    paths = {}
    for m, (url, expected) in entries.items():
        rel = Path(m.replace(".", "/") + ".lean")
        path = root / rel
        candidates = []
        if args.sources:
            candidates.append(args.sources / rel)
        if args.upstream and "/os-reconstruction/" in url:
            candidates.append(args.upstream / url.split("/os-reconstruction/", 1)[1])
        cache = OUT / "original" / rel
        candidates.append(cache)
        source = next((p for p in candidates if p.is_file()), None)
        if source is None and args.fetch:
            log(f"Fetching {m}")
            with urlopen(url, timeout=60) as stream:
                data = stream.read()
            require(sha256(data).hexdigest() == expected, f"Download mismatch at {m}")
            cache.parent.mkdir(exist_ok=True, parents=True)
            cache.write_bytes(data)
            source = cache
        require(source, f"Missing {m}. Supply --sources, --upstream or --fetch.")
        data = source.read_bytes()
        require(sha256(data).hexdigest() == expected, f"Incorrect upstream source for {m}")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
        if m == CORE:
            # Apply only to the verified scratch copy, never to the supplied source tree.
            subprocess.run(["patch", "--batch", "--fuzz=0", "--no-backup-if-mismatch",
                            "--input", str(COMP / "lean435.patch"), str(path)],
                           cwd=root, check=True)
            require(sha(path) == CORE_FIXED, "Unexpected patched Core.lean")
        paths[m] = path
    return paths


def project(api, tw, args):
    library = {"TensorOS": ROOT / "TensorOS.lean"}
    # Replay checks the root as a support module because it has no proofs.
    # Keep all project declarations in the client set, including private ones.
    require(re.fullmatch(r"module\s+(?:public import TensorOS\.\w+\s*)+",
                         library["TensorOS"].read_text()), "Expected an imports-only library root")
    library.update({".".join(p.relative_to(ROOT).with_suffix("").parts): p
                    for p in sorted((ROOT / "TensorOS").rglob("*.lean"))})
    graph = api.order(library, tw)
    seen, todo = set(), ["TensorOS"]
    while todo:
        m = todo.pop()
        if m not in seen:
            seen.add(m)
            todo.extend(graph[m])
    require(seen == library.keys(), f"Unreachable modules {sorted(library.keys() - seen)}")
    clients = {}
    if args.scalar != "none":
        clients = {p.stem: p for p in sorted(COMP.glob("Scalar*.lean"))
                   if p.stem != "ScalarProduction" or args.scalar == "production"}
        require("ScalarQuantitative" in clients, "Missing scalar client")
    allowed = set(library) | set(tw) | {"OSComparison", "OSBoundary", "Definitions"}
    if args.scalar == "production":
        allowed.add("OSBridge")
    client_graph = api.order(clients, allowed)
    order = [*graph, *client_graph]
    modules = dict(library, **clients)
    files = [*modules.values(), ROOT / "verification/verify.py", ROOT / "verification/Replay.lean",
             ROOT / "verification/Checks.lean", *(ROOT / f for f in api.CONFIG)]
    if clients:
        files.extend([COMP / "sources.tsv", COMP / "lean435.patch"])
    for f in modules.values():
        require(not re.search(r"(?m)^\s*(?:unsafe|partial|axiom|opaque|sorry|admit)\b",
                              f.read_text()), f"Unexpected declaration or placeholder in {f}")
    return modules, order, api.fingerprint(ROOT, files)


def reports(path, messages):
    total = len(re.findall(r"^#print axioms ", path.read_text(), re.MULTILINE))
    if not messages and total == 0:
        return 0
    names = set()
    for line in messages.splitlines():
        hit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        require(hit and set(hit[2].split(", ")) <= AXIOMS, f"Unexpected output in {path}\n{line}")
        names.add(hit[1])
    require(total == len(names) == len(messages.splitlines()), f"Incomplete reports in {path}")
    return total


def compile_group(args, api, inst, group, plan, libs, seed, upstream=False):
    folder = OUT / group
    lib, state = folder / "lib/lean", folder / "logs"
    lib.mkdir(exist_ok=True, parents=True)
    state.mkdir(exist_ok=True, parents=True)
    expected = {api.parts(lib, m)[0] for m in plan}
    extra = set(lib.rglob("*.olean")) - expected
    require(not extra, f"Unlisted objects {extra}")
    warnings = 0
    checked = []
    chained, resumed = seed, 0
    for k, (m, (root, path)) in enumerate(plan.items(), 1):
        obj = api.parts(lib, m)[0]
        files = api.parts(lib, m) if path.read_text().lstrip().startswith("module\n") else [obj]
        source = sha(path)
        inputs = api.key([inst.id, chained, m, source])
        log_path = state / (m + ".txt")
        record = state / (m + ".json")
        obj.parent.mkdir(parents=True, exist_ok=True)

        def checkpoint():
            outputs = [f for f in obj.parent.glob(obj.stem + ".*") if f.is_file()]
            return {"inputs": inputs, "outputs": api.fingerprint(lib, outputs), "log": sha(log_path)}

        if (args.resume and record.is_file() and log_path.is_file() and
                all(f.is_file() for f in files) and json.loads(record.read_text()) == checkpoint()):
            resumed += 1
            messages = log_path.read_text()
        else:
            log(f"[{group} {k}/{len(plan)}] {m}")
            record.unlink(missing_ok=True)
            command = ["--root=" + str(root), "-o", str(obj), str(path.relative_to(root))]
            messages = inst.command(command, [lib, *libs], cwd=root, capture=True)
            log_path.write_text(messages)
            require(sha(path) == source and all(f.is_file() for f in files),
                    f"Source changed or incomplete build for {m}")
        if upstream:
            require("sorryAx" not in messages and "declaration uses 'sorry'" not in messages,
                    f"Unexpected placeholder in {m}")
            # Linter hints can themselves end in "this warning:".
            # Count only the diagnostic headers emitted by the pinned Lean CLI.
            warnings += len(re.findall(r"^.*?\.lean:\d+:\d+: warning:", messages, re.MULTILINE))
        elif reports(path, messages):
            checked.extend(messages.splitlines())
        data = checkpoint()
        if not record.is_file():
            fresh = record.with_suffix(".new")
            fresh.write_text(json.dumps(data, sort_keys=True) + "\n")
            fresh.replace(record)
        chained = api.key(data)
    log(f"{group} completed, {resumed} cached, {len(plan)-resumed} built")
    return lib, chained, warnings, checked


def main():
    args = options()
    api, inst, tw, twgraph, dependency = environment(args)
    log(inst.version)
    sources, order, digest = project(api, tw, args)
    graph = pc_graph(args, api, tw)
    if graph:
        log("Application input SHA-256 " + pc_client(api, sources, tw, graph)[1])
    ext = inputs(args, inventory(args))
    log(f"Checking {len(sources)} project modules and {len(ext)} scalar sources")
    log("Project input SHA-256 " + digest)
    if args.plan and not args.reuse_tensor:
        return
    tlib, tid = tensor_objects(args, api, inst, tw, twgraph)
    if graph and (not args.plan or args.pc_cache):
        pl = pc_objects(args, api, inst, graph, tlib, tid)
    if args.plan:
        return
    record = [inst.toolchain, "Mathlib " + inst.pins["mathlib"], "TensorWightman " + TW,
              "TensorWightman input SHA-256 " + dependency, "TensorOS input SHA-256 " + digest]
    libs = [tlib]
    seed = tid
    aux = ["TensorOS", *twgraph]
    checked = []
    if ext:
        plan = {m: (OUT / "sources", path) for m, path in ext.items()}
        xl, xid, warnings, _ = compile_group(args, api, inst, args.scalar, plan, [], inst.id, True)
        record.extend([f"Scalar interfaces {args.scalar}, upstream files {len(ext)}, "
                       f"upstream warnings {warnings}", "OSReconstruction " + OS,
                       "Dependency manifest SHA-256 " + sha(args.tensor / "comparison/sources.tsv"),
                       "Supplement SHA-256 " + sha(COMP / "sources.tsv")])
        if args.scalar == "production":
            record.append("Lean 4.35 Core.lean SHA-256 " + CORE_FIXED)
        path = args.tensor / "comparison"
        adapters = {m: (path, path / (m + ".lean")) for m in ("OSComparison", "OSBoundary")}
        bl, bid, _, checked = compile_group(args, api, inst, "adapters-" + args.scalar, adapters,
                                             [xl, tlib], api.key([xid, tid]))
        libs = [bl, xl, tlib]
        seed = bid
        aux.extend([*ext, *adapters])
    local = {m: (ROOT, sources[m]) for m in order if m == "TensorOS" or m.startswith("TensorOS.")}
    client = {m: (COMP, sources[m]) for m in order if m not in local}
    lib, lid, _, _ = compile_group(args, api, inst, "project", local, [tlib], tid)
    libs.insert(0, lib)
    checks = ROOT / "verification/Checks.lean"
    result = inst.command([str(checks)], [lib, tlib], cwd=ROOT, capture=True)
    reports(checks, result)
    checked.extend(result.splitlines())
    if client:
        cl, _, _, lines = compile_group(args, api, inst, "clients-" + args.scalar, client, libs,
                                        api.key([seed, lid]))
        libs.insert(0, cl)
        checked.extend(lines)
    applications = []
    if graph:
        pc_libs, pid = pl
        clients, digest_pc = pc_client(api, sources, tw, graph)
        record += ["pc141-tensor " + PC, "pc141-tensor input SHA-256 " + PC_DIGEST,
                   "Application input SHA-256 " + digest_pc]
        applications = list(clients)
        aux.extend([*graph[1], *graph[3]])
        al, _, _, lines = compile_group(args, api, inst, "application", clients,
                                       [lib, *pc_libs, tlib], api.key([lid, pid]))
        result = inst.command([str(APP / "Checks.lean")], [al, lib, *pc_libs, tlib],
                              cwd=ROOT, capture=True)
        reports(APP / "Checks.lean", result)
        checked.extend([*lines, *result.splitlines()])
        libs[:0] = [al, *pc_libs]
    named = "\n".join(checked) + "\n"
    (OUT / "axioms.txt").write_text(named)
    record += [f"Named axiom reports {len(checked)}, no local warnings",
               "Axiom reports SHA-256 " + sha256(named.encode()).hexdigest()]
    require(digest == project(api, tw, args)[2], "Project files changed during build")
    if args.compile_only:
        return
    log("Replaying project modules and their transitive library dependencies")
    clients = [m for m in order if m != "TensorOS"] + applications
    replay = inst.command(["--run", "verification/Replay.lean", *clients, "--support", *aux],
                          libs, cwd=ROOT, capture=True)
    api.check_result(replay, "TensorOS kernel replay passed")
    require(digest == project(api, tw, args)[2] and
            dependency == api.fingerprint(args.tensor, api.tensor_inputs(tw)),
            "Inputs changed during replay")
    if graph:
        require(digest_pc == pc_client(api, sources, tw, pc_graph(args, api, tw))[1],
                "Application changed during verification")
    record.append(replay)
    log("\n".join(record))
    name = ("core-checks.txt" if not ext else
            "combined-checks.txt" if graph else "checks.txt")
    api.finish_report(ROOT / "verification" / name, record, args)


if __name__ == "__main__":
    main()
