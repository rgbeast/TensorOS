#!/usr/bin/env python3
"""Check manuscript references and derive the source index from this tree."""
from pathlib import Path
import argparse
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "paper"
DECL = re.compile(
    r"^(?:@\[[^\n]*?\]\s*)?(?:(?:noncomputable|protected|private|public|scoped)\s+)*"
    r"(?:lemma|theorem|def|abbrev|structure|inductive|class)\s+([^\s:({\[]+)", re.M
)
REF = re.compile(r"\\lean\{(\w+)\}\{([A-Za-z0-9_.']+)\}")


def resolve(module: str, name: str) -> tuple[Path, int]:
    hits = []
    for directory in ("TensorOS", "comparison", "applications", "audit/aperanton"):
        path = ROOT / directory / (module + ".lean")
        if not path.is_file():
            continue
        source = path.read_text(encoding="utf-8")
        for found in DECL.finditer(source):
            if found[1] == name:
                hits.append((path.relative_to(ROOT), 1 + source.count("\n", 0, found.start())))
            elif module == "TimeIntertwining" and name == "Physical.heat_intertwines":
                # Both namespaces have a declaration with the same short name.
                if found[1] == "heat_intertwines" and "namespace TensorOS.Physical" in source[:found.start()]:
                    hits.append((path.relative_to(ROOT), 1 + source.count("\n", 0, found.start())))
    if len(hits) != 1:
        raise ValueError(f"{module}.{name} has {len(hits)} exact source matches")
    return hits[0]


def replay_rows() -> list[str]:
    """Typeset the saved verifier outputs. This does not run Lean."""
    reports = {
        "coreCounts": "verification/core-checks.txt",
        "scalarCounts": "verification/checks.txt",
        "fullCounts": "verification/combined-checks.txt",
        "externalCounts": "audit/aperanton/checks.txt",
        "jointCounts": "audit/aperanton/comparison.txt",
    }
    rows = []
    for macro, name in reports.items():
        text = (ROOT / name).read_text(encoding="utf-8")
        header = re.findall(r"^Client modules (\d+), safe declarations (\d+), "
                            r"theorem declarations (\d+)$", text, re.M)
        extra = re.findall(r"^Additional external dependencies selected for replay (\d+)$", text, re.M)
        if len(header) != 1 or len(extra) != 1 or not text.endswith("TensorOS kernel replay passed\n"):
            raise ValueError(f"Missing or malformed replay report {name}")
        cells = " & ".join(f"{int(n):,}" for n in (*header[0], extra[0]))
        rows.append("\\newcommand{\\" + macro + "}{" + cells + "}")
    return rows


def main() -> int:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out", type=Path, help="directory for generated tables")
    args = cli.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    main = (PAPER / "main.tex").read_text(encoding="utf-8")
    parts = re.findall(r"\\input\{([a-z]+)\}", main)
    text = "\n".join((PAPER / (p + ".tex")).read_text(encoding="utf-8") for p in parts)
    errors = []
    first_cites = list(dict.fromkeys(
        key.strip() for arg in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", text)
        for key in arg.split(",")))
    cites = set(first_cites)
    items = re.findall(r"\\bibitem\{([^}]+)\}", text)
    if set(items) != cites:
        errors.append(f"Unused items {sorted(set(items)-cites)}, missing items {sorted(cites-set(items))}")
    if len(items) != len(set(items)):
        errors.append("Duplicate bibliography item")
    if items != first_cites:
        errors.append("Place bibliography entries in first-citation order: " + ", ".join(first_cites))
    references = REF.findall(text)
    if len(references) != text.count(r"\lean{"):
        errors.append("Malformed Lean reference")
    if not references:
        errors.append("Missing Lean references")
    order = sorted(set(references), key=lambda pair: (pair[1].lower(), pair[0]))
    targets, table = replay_rows(), []
    md = ["# Source index for the manuscript", "",
          "The links give declaration lines in the included sources. "
          "Rebuild the index with `paper/build.sh`.", "",
          "| Lean name as declared | File | Line |",
          "|---|---|---:|"]
    for i, (module, name) in enumerate(order, start=1):
        try:
            path, line = resolve(module, name)
        except ValueError as exc:
            errors.append(str(exc))
            continue
        targets.append(rf"\expandafter\def\csname loc:{module}:{name}\endcsname{{{i}}}")
        table.append(rf"\entry{{{i}}}{{{name}}}{{{module}}}{{{line}}}")
        md.append(f"| `{name}` | [`{path}`](../{path}#L{line}) | {line} |")
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    for file, lines in [("targets.tex", targets), ("declarations.tex", table), ("map.md", md)]:
        (args.out / file).write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Checked {len(cites)} bibliography entries and {len(references)} links "
          f"to {len(order)} distinct Lean declarations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
