#!/usr/bin/env python3
"""Validate the built PDF links, bibliography, source map and page references offline."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys
from urllib.parse import urlsplit

from pypdf import PdfReader

from references import ROOT, PAPER, REF, resolve


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def check(path: Path) -> None:
    reader = PdfReader(path)
    n = len(reader.pages)
    dest = reader.named_destinations
    pages = {name: reader.get_destination_page_number(point) + 1 for name, point in dest.items()}
    require(not reader.is_encrypted and n > 0, "Missing pages or encrypted PDF")
    uses, uris = Counter(), set()
    citations, cited_on = defaultdict(set), defaultdict(list)
    # The bibliography is a single column. An item begins at its PDF
    # destination and runs up to the destination of the following item.
    starts = sorted((pages[label], -float(point.top), label[5:])
                    for label, point in dest.items() if label.startswith("cite."))
    for number, p in enumerate(reader.pages, start=1):
        for ref in p.get("/Annots", []):
            item = ref.get_object()
            require(item.get("/Subtype") == "/Link", f"Unexpected annotation on page {number}")
            action = item["/A"]
            if action["/S"] == "/URI":
                url = str(action["/URI"])
                parsed = urlsplit(url)
                require(parsed.scheme == "https" and bool(parsed.netloc)
                        and not re.search(r"\s", url), f"Unexpected URL {url}")
                uris.add(url)
            else:
                require(action["/S"] == "/GoTo", f"Unexpected action on page {number}")
                label = str(action["/D"])
                require(1 <= pages.get(label, 0) <= n, f"Missing destination {label} on page {number}")
                uses[label] += 1
                if label.startswith("cite."):
                    citations[label[5:]].add(number)
                if re.fullmatch(r"page\.\d+", label) and pages["references"] <= number < pages["sources"]:
                    y = (float(item["/Rect"][1]) + float(item["/Rect"][3])) / 2
                    previous = [key for page, top, key in starts if (page, top) <= (number, -y)]
                    require(bool(previous), f"Orphan page link {label}")
                    require(int(label[5:]) == pages[label], f"Incorrect page target {label}")
                    cited_on[previous[-1]].append(pages[label])
                if re.fullmatch(r"use\d+", label):
                    require(number == pages.get("src" + label[3:]), f"Wrong index return {label}")
                if re.fullmatch(r"src\d+", label):
                    require(number >= pages.get("use" + label[3:], n + 1), f"Wrong first use {label}")
    for name in ("roadmap", "references", "sources"):
        require(uses[name] and name in pages, f"Missing navigation link {name}")
    main = (PAPER / "main.tex").read_text(encoding="utf-8")
    source = "\n".join((PAPER / f"{p}.tex").read_text(encoding="utf-8")
                       for p in re.findall(r"\\input\{([a-z]+)\}", main))
    items = re.findall(r"\\bibitem\{([^}]+)\}", source)
    require(items == list(citations), "PDF citations differ from first-use order in the bibliography")
    require(items == [key for _, _, key in starts], "PDF bibliography destinations out of order")
    require(set(cited_on) == set(items), "Missing page links in the bibliography")
    for key in items:
        require(cited_on[key] == sorted(citations[key]),
                f"Backlinks for {key} point to {cited_on[key]}, expected {sorted(citations[key])}")
    link_sources = set(re.findall(r"\\href\{([^}]+)\}", source))
    declared = {u.replace(r"\#", "#").replace(r"\%", "%") for u in link_sources}
    require(declared == uris, f"External links differ from source {declared ^ uris}")
    refs = Counter(REF.findall(source))
    order = sorted(refs, key=lambda pair: (pair[1].lower(), pair[0]))
    rows = [s for s in (PAPER / "map.md").read_text(encoding="utf-8").splitlines()
            if s.startswith("| `")]
    require(len(rows) == len(order) > 0, "Source index has incorrect size")
    for i, key in enumerate(order, 1):
        mod, name = key
        file, line = resolve(mod, name)
        require(uses[f"use{i}"] == 1 and uses[f"src{i}"] >= refs[key], f"Broken pair {mod}.{name}")
        require(rows[i-1] == f"| `{name}` | [`{file}`](../{file}#L{line}) | {line} |",
                f"Stale line reference for {mod}.{name}")
    print(f"{n} pages, {sum(uses.values())} internal links, {len(uris)} distinct HTTPS targets")
    print(f"{len(items)} sources in first-use order, {sum(map(len, cited_on.values()))} page links back to citations")
    print(f"{len(order)} two-way Lean references with line numbers")


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "paper.pdf")
