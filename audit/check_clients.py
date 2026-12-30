"""Run independent import-only checks against a completed local verification."""
from __future__ import annotations

import argparse
import json
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / ".build/verify"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scalar", action="store_true", help="include the production interface")
    parser.add_argument("--application", action="store_true", help="include PC-141")
    parser.add_argument("--tensor-cache", type=Path, default=OUT / "tensor",
                        help="use the directory .lake/verify of the reused tensor checkout")
    parser.add_argument("--pc-cache", type=Path, help="reuse the verified application build")
    args = parser.parse_args()
    if "LEAN_ENV" not in os.environ:
        parser.error("Set LEAN_ENV as in verification/README.md")
    installation = Path(os.environ["LEAN_ENV"]).resolve()
    lean = installation / "toolchain/bin/lean"
    mathlib = installation / "mathlib4"
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    dependencies = [mathlib / ".lake/build/lib/lean"]
    for item in manifest["packages"]:
        if item["name"] in {"tensorWightman", "mathlib"}:
            continue
        lib = mathlib / ".lake/packages" / item["name"] / ".lake/build/lib/lean"
        if lib.is_dir():
            dependencies.append(lib)
    common = [OUT / "project", args.tensor_cache.resolve()]
    clients = {"Conventions": [], "Endpoints": []}
    if args.application:
        pc = args.pc_cache.resolve() if args.pc_cache else OUT
        clients["Application"] = [OUT / "application", pc / "observations",
                                  pc / ("verify" if args.pc_cache else "pc141")]
    if args.scalar:
        clients["Production"] = [OUT / name for name in
                                 ("clients-production", "adapters-production", "production")]
    scratch = OUT / "tmp"
    scratch.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, TMP=str(scratch), TEMP=str(scratch), TMPDIR=str(scratch))
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR", "LEAN_GITHASH"):
        env.pop(name, None)
    for client, extra in clients.items():
        dirs = [base / "lib/lean" for base in [*extra, *common]] + dependencies
        for lib in dirs:
            if not lib.is_dir():
                parser.error(f"No library at {lib}. Complete the corresponding verification first.")
        env["LEAN_PATH"] = os.pathsep.join(map(str, dirs))
        path = Path("audit") / (client + ".lean")
        run = subprocess.run([lean, "-j2", path], env=env, cwd=ROOT, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if run.returncode or run.stdout:
            raise SystemExit(f"{path} failed or emitted diagnostics\n{run.stdout}")
        print(f"{path} OK", flush=True)


if __name__ == "__main__":
    main()
