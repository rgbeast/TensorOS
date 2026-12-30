"""Check the chronology of pushes relative to the pinned trees.

With no flags, check the included excerpts for internal consistency only.
Use --remote to look for the same operations in two expiring GitHub feeds,
or --activity FILE --events FILE to compare saved API replies.
"""

import argparse
import csv
from datetime import datetime
import json
from pathlib import Path

from check_history import ALL, API, FIRST, HERE, REPO, REV, UNPACKED, read_url, require

BRANCH = "refs/heads/main"
REPOSITORY_ID = 1494634140


def stamp(t: str) -> datetime:
    return datetime.strptime(t, "%Y-%m-%dT%H:%M:%SZ")


def table(name):
    with (HERE / name).open(encoding="utf-8") as source:
        return list(csv.DictReader(source, delimiter="\t"))


def check_rows(rows):
    commits = {r["commit"]: r for r in table("history.tsv")}
    seen = set()
    previous = "0" * 64
    updates, events = [], []
    for i, r in enumerate(rows):
        rev = r["after"]
        require(rev in commits and rev not in seen, "unknown or repeated revision")
        require(r["before"] == previous, f"previous head at {rev}")
        require(r["activity_type"] == ("push" if i else "branch_creation"), "activity type")
        when = stamp(r["timestamp"])
        require(stamp(commits[rev]["committer_utc"]) <= when, "push predates commit")
        if i:
            require(stamp(rows[i-1]["timestamp"]) < when, "activity order")
        complete = all(commits[rev][k] == "0" for k in ("closure_missing", "closure_changed"))
        if complete:
            updates.append(r)
        if r["public_event_id"] != "-":
            require(r["public_event_id"].isdigit() and i and
                    abs((stamp(r["event_utc"]) - when).total_seconds()) <= 2, "event time")
            if complete:
                events.append(r)
        else:
            require(r["event_utc"] == "-", "unmatched event date")
        seen.add(rev)
        previous = rev
    require(len(rows) == len({r["activity_id"] for r in rows}) == 29 and previous == REV,
            "branch history")
    require(set(commits) - seen == {UNPACKED}, "intermediate commit")
    require(rows[1]["after"] == FIRST and rows[1]["public_event_id"] == "30066053480",
            "archive event")
    require(updates[0]["after"] == ALL and events[0]["before"] == ALL and
            events[0]["public_event_id"] == "30737377027", "closure events")
    print("First complete branch update in the table", updates[0]["timestamp"], ALL)
    print("First matching public push for a complete tree in the table",
          events[0]["event_utc"], events[0]["after"])


def check_feeds(rows, activity, events):
    acts = {str(a["id"]): a for a in activity}
    public = {str(e["id"]): e for e in events}
    count = 0
    for r in rows:
        a = acts.get(r["activity_id"])
        require(a, f"activity absent from feed (may have expired): {r['activity_id']}")
        require(a["ref"] == BRANCH and all(
            a[k] == r[k] for k in ("activity_type", "timestamp", "before", "after")),
            "inconsistent activity")
        if r["public_event_id"] == "-":
            continue
        e = public.get(r["public_event_id"])
        require(e, f"event absent from feed (may have expired): {r['public_event_id']}")
        require(e["type"] == "PushEvent" and e["public"] is True and
                e["created_at"] == r["event_utc"] and e["repo"]["id"] == REPOSITORY_ID and
                e["repo"]["name"] == REPO, "inconsistent public event")
        p = e["payload"]
        require(p["ref"] == BRANCH and str(p["push_id"]) == r["activity_id"] and
                p["before"] == r["before"] and p["head"] == r["after"], "different push")
        count += 1
    require(count == 14, "public event count")
    print(f"Matched {len(rows)} branch updates and {count} public push events")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", action="store_true")
    parser.add_argument("--activity", type=Path)
    parser.add_argument("--events", type=Path)
    args = parser.parse_args()
    rows = table("activity.tsv")
    check_rows(rows)
    if args.remote:
        if args.activity or args.events:
            parser.error("use either --remote or a pair of local files")
        check_feeds(rows, json.loads(read_url(f"{API}/activity?per_page=100")),
                    json.loads(read_url(f"{API}/events?per_page=100")))
    elif args.activity and args.events:
        check_feeds(rows, json.loads(args.activity.read_bytes()), json.loads(args.events.read_bytes()))
    elif args.activity or args.events:
        parser.error("provide both --activity and --events")
    else:
        print("Table consistency only. No external witnesses consulted.")


if __name__ == "__main__":
    main()
