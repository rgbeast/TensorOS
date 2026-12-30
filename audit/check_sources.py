"""Check the pinned public texts for the comparison. No downloaded code runs."""
from __future__ import annotations

import csv
import hashlib
import re
import sys
import time
import urllib.request
from pathlib import Path

INDEX = Path(__file__).with_name("sources.tsv")


def main() -> int:
    failures = 0
    with INDEX.open(encoding="utf-8", newline="") as file:
        for entry in csv.DictReader(file, delimiter="\t"):
            key, digest, url = (entry[name] for name in ("key", "sha256", "permalink"))
            match = re.fullmatch(
                r"https://github\.com/([\w.-]+/[\w.-]+)/blob/([0-9a-f]{40}|[0-9a-f]{64})/(.+)",
                url,
            )
            if not match or not re.fullmatch(r"[0-9a-f]{64}", digest):
                print(key, "invalid entry")
                failures += 1
                continue
            raw = "https://raw.githubusercontent.com/" + "/".join(match.groups())
            for attempt in range(3):
                try:
                    with urllib.request.urlopen(raw, timeout=25) as response:
                        actual = hashlib.sha256(response.read()).hexdigest()
                    if actual == digest:
                        print(key, "OK")
                    else:
                        print(key, "unexpected digest", actual)
                        failures += 1
                    break
                except OSError as error:
                    if attempt == 2:
                        print(key, "unavailable", error)
                        failures += 1
                    else:
                        time.sleep(2**attempt)
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
