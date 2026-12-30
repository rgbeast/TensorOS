"""Compile and replay the cross-project clients against two completed builds.

Run the two verifiers first. Refer to README.md for the meaning and limits of
these checks. This command also checks every entry in the comparison report.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_chain import AXIOMS, HERE, LEAN_REV, MATH_REV, REV, ROOT, require, sandbox


CLIENTS = (
    "Comparison", "CoreInput", "SlabComparison", "SectorActions", "Transfer", "StateSpace",
    "NamedBasis", "NamedInput", "NamedRotation", "NamedBoundary", "NamedSpace",
    "NamedDynamics", "Exclusion", "LiftBasis", "LiftActions", "LiftParity", "LiftData",
    "LiftEuclidean", "LiftPositive", "LiftRotation", "LiftTheorem", "LiftReflection",
    "LiftModel", "LiftGram", "LiftSharp", "LiftSkew", "LiftComplex", "LiftProjection",
    "LiftDynamics", "AllRotations", "AllInput", "AllPairing", "AllSpace", "AllDynamics",
    "AllWords", "AllKernels", "AllBoundary", "AllProjection", "AllTwist", "AllForms",
    "AllCanonical", "AllReadings", "AllUniqueness", "AllCut", "AllSigns", "AllIntrinsic",
    "AllLinks", "AllReconstruction", "ChannelCost", "ArityCost",
    "GNSPair", "GNSExpansion", "GNSGram", "GNSSpace", "GNSTranslations",
    "GNSSystem", "GNSSpectral", "GNSTime", "GNSDynamics", "GNSCoordinates",
    "GNSRaw", "GNSZero", "GNSBumps", "GNSTests", "GNSPoint",
    "GNSTotal", "GNSSpatial", "GNSUnitary", "GNSFunctional", "GNSTrace",
    "GNSEquality", "GNSSquare", "GNSAction", "GNSOrbit", "GNSRows",
    "GNSBorchers", "GNSFrame", "GNSActionBasis", "GNSPoincare", "GNSProduct",
    "GNSContinuity", "GNSTopology", "GNSInsertion", "GNSFields", "GNSAppend",
    "GNSOperators", "GNSIntertwine", "GNSReadback", "GNSCommon", "GNSAgreement",
)

SHORT_AXIOMS = {
    "select_read": "[propext]",
    "AllSectors.GNS.after_append": "[propext, Quot.sound]",
    "AllSectors.GNS.update_first": "[propext, Quot.sound]",
}


def modules(folder: Path, stem: str) -> list[str]:
    paths = sorted(folder.rglob("*.olean"))
    names = [".".join(p.relative_to(folder).with_suffix("").parts) for p in paths]
    require(names and all(re.fullmatch(stem, n) and not p.is_symlink()
                          for p, n in zip(paths, names)), f"unexpected modules at {folder}")
    return names


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chain", type=Path, required=True,
                        help="isolated work directory from check_chain.py")
    parser.add_argument("--tensor-cache", type=Path, default=ROOT / ".build/verify/tensor",
                        help="use .lake/verify of the reused tensor checkout")
    parser.add_argument("--project", type=Path, default=ROOT / ".build/verify/project",
                        help="TensorOS verification directory with lib/lean")
    parser.add_argument("--lean-env", type=Path, default=os.environ.get("LEAN_ENV"))
    parser.add_argument("--save", action="store_true", help="record a new successful report")
    args = parser.parse_args()
    if not args.lean_env:
        parser.error("provide --lean-env or LEAN_ENV")
    chain = args.chain.resolve()
    require((chain / "out/checks.txt").read_bytes() == (HERE / "checks.txt").read_bytes(),
            "check_chain.py must pass first")
    require((chain / "src/Composition.lean").read_bytes() ==
            (HERE / "Composition.lean").read_bytes(), "composition client has changed")
    libs = (chain / "out/lib/lean", args.project / "lib/lean", args.tensor_cache / "lib/lean")
    deps = (modules(libs[0], r"Composition|Aperanton\.\w+") +
            modules(libs[1], r"TensorOS(?:\.\w+)*") +
            modules(libs[2], r"TensorWightman(?:\.\w+)*"))
    work = Path(tempfile.mkdtemp(dir=chain.parent, prefix="comparison-"))
    print(f"Isolated comparison directory {work}", flush=True)
    src, out = work / "src", work / "out"
    src.mkdir()
    for name in CLIENTS:
        shutil.copyfile(HERE / f"{name}.lean", src / f"{name}.lean")
    shutil.copyfile(ROOT / "verification/Replay.lean", src / "Replay.lean")
    cmd = sandbox(work, args.lean_env.resolve(), libs)

    def run(label: str, args: list[str]) -> str:
        log = out / "logs" / (label + ".log")
        with log.open("wb") as dest:
            status = subprocess.run(cmd + args, stdout=dest, stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf-8")
        require(status.returncode == 0, f"Failed {label}, see {log}\n{text[-1500:]}")
        return text

    probes, canonical = set(), ""
    for client in CLIENTS:
        report = run(client, ["-j2", "-o", f"../out/lib/lean/{client}.olean", f"{client}.lean"])
        code = (src / f"{client}.lean").read_text(encoding="utf-8")
        names = re.findall(r"^#print axioms ([\w.]+)$", code, re.M)
        require(names and not probes.intersection(names) and len(names) == len(set(names)),
                f"missing or duplicate probes in {client}")
        probes.update(names)
        expected = "".join(f"'AperantonAudit.{n}' depends on axioms: "
                           f"{SHORT_AXIOMS.get(n, AXIOMS)}\n" for n in names)
        require(report.split() == expected.split(), f"diagnostics or unexpected axioms in {client}")
        canonical += f"{client}\n" + expected
        print(f"Checked {client} with {len(names)} probes", flush=True)
    require(len(probes) == 446, "unexpected number of comparison probes")
    print("Replaying both dependency chains", flush=True)
    replay = run("Replay", ["-j2", "--run", "Replay.lean", *CLIENTS, "--support", *deps])
    require(replay.endswith("TensorOS kernel replay passed\n") and
            "Axioms in the full closure " + AXIOMS in replay, "incomplete comparison replay")
    result = f"Revision {REV}\nLean {LEAN_REV}\nMathlib {MATH_REV}\n" + canonical + replay
    (out / "comparison.txt").write_text(result)
    print(replay, end="")
    if args.save:
        (HERE / "comparison.txt").write_text(result)
    require(result == (HERE / "comparison.txt").read_text(), "different comparison report")
    print("Matched all recorded comparison checks")


if __name__ == "__main__":
    main()
