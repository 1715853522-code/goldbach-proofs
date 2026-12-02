#!/usr/bin/env python3
"""Report whether a task ID is already proved, using only the local checkout.

``verified-imports.json`` does not list every module that exists on ``main``, so
the trusted-import index cannot be used to decide whether a task is still open.
The checkout can: a task counts as solved exactly when its assigned module file
is present.

* a named task (``L-goldbach-...``) is solved when the ``file`` recorded for it
  in ``research/gaps.json`` exists;
* a cut-generated task (``L-<problem>-cut-<24 hex>``) is content addressed, so
  its module is ``Conjectures.Cuts.Task<24 hex>`` and it is solved when
  ``lean/Conjectures/Cuts/Task<24 hex>.lean`` exists (``Cut<24 hex>.lean`` is the
  reduction that introduced it).

Usage
-----
    python tools/check_task_status.py L-goldbach-cut-<id> L-goldbach-<id>
    python tools/check_task_status.py --from-tasks tasks.json --json open.json
    python tools/check_task_status.py --from-tasks tasks.json --only-open

``--from-tasks`` reads a saved ``python tools/goldbach.py tasks`` payload (an
object with a ``tasks`` array).  Nothing here touches the network.

The exit code is 1 when at least one requested task is already solved, so a
caller can filter a candidate list and re-ask.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys

CUT_ID = re.compile(r"^L-(?P<problem>[a-z][a-z0-9]*(?:-[a-z0-9]+)*)-cut-(?P<key>[0-9a-f]{24})$")

DEFAULT_REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_registry(repo: str, problem: str) -> dict:
    """Return ``{task id: task}`` for the given desk, read from the checkout."""
    if problem == "goldbach":
        path = os.path.join(repo, "research", "gaps.json")
        with open(path, encoding="utf-8") as stream:
            payload = json.load(stream)
        gaps = payload["gaps"] if isinstance(payload, dict) else payload
    else:
        path = os.path.join(repo, "research", "problems.json")
        with open(path, encoding="utf-8") as stream:
            payload = json.load(stream)
        gaps = payload[problem]["gaps"]
    return {gap["id"]: gap for gap in gaps}


def cut_module_paths(repo: str, key: str):
    base = os.path.join(repo, "lean", "Conjectures", "Cuts")
    return [os.path.join(base, kind + key + ".lean") for kind in ("Task", "Cut")]


def task_status(repo: str, ident: str, registry: dict) -> dict:
    """Decide whether ``ident`` is already solved in this checkout."""
    match = CUT_ID.match(ident)
    if match:
        key = match.group("key")
        task_file, cut_file = cut_module_paths(repo, key)
        if os.path.isfile(task_file):
            return {"id": ident, "solved": True, "file": task_file,
                    "module": "Conjectures.Cuts.Task" + key,
                    "reason": "proof module present"}
        if os.path.isfile(cut_file):
            return {"id": ident, "solved": False, "file": cut_file,
                    "module": "Conjectures.Cuts.Cut" + key,
                    "reason": "reduction present, premise still open"}
        return {"id": ident, "solved": False, "file": None, "module": None,
                "reason": "no module for this content-addressed id"}
    gap = registry.get(ident)
    if gap is None:
        return {"id": ident, "solved": False, "file": None, "module": None,
                "reason": "absent from the checkout registry"}
    relative = gap.get("file") or ""
    absolute = os.path.join(repo, relative) if relative else ""
    return {"id": ident, "solved": bool(absolute) and os.path.isfile(absolute),
            "file": relative or None, "module": gap.get("module"),
            "reason": "module file present" if absolute and os.path.isfile(absolute)
                      else "module file missing"}


def ids_from_tasks(path: str):
    with open(path, encoding="utf-8") as stream:
        payload = json.load(stream)
    tasks = payload["tasks"] if isinstance(payload, dict) else payload
    return [task["id"] for task in tasks if isinstance(task, dict) and "id" in task]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("ids", nargs="*", help="task IDs (L-...)")
    parser.add_argument("--repo", default=DEFAULT_REPO, help="checkout root (default: this repository)")
    parser.add_argument("--problem", default="goldbach", help="desk slug (default: goldbach)")
    parser.add_argument("--from-tasks", metavar="PATH",
                        help="read IDs from a saved `tasks` payload instead of the arguments")
    parser.add_argument("--only-open", action="store_true",
                        help="print only the tasks that are still open")
    parser.add_argument("--json", dest="json_path", help="write the full report as JSON")
    args = parser.parse_args()

    if not os.path.isdir(args.repo):
        parser.error(f"{args.repo} is not a directory")

    ids = list(args.ids)
    if args.from_tasks:
        ids.extend(ids_from_tasks(args.from_tasks))
    if not ids:
        parser.error("give at least one task ID, or use --from-tasks")

    registry = load_registry(args.repo, args.problem)
    report = [task_status(args.repo, ident, registry) for ident in ids]

    solved = [item for item in report if item["solved"]]
    for item in report:
        if args.only_open and item["solved"]:
            continue
        verdict = "SOLVED" if item["solved"] else "open  "
        print(f"{verdict}  {item['id']}  ({item['reason']})")
    print(f"\n{len(solved)} of {len(report)} already solved")
    if args.json_path:
        with open(args.json_path, "w", encoding="utf-8") as stream:
            json.dump(report, stream, ensure_ascii=False, indent=1)
        print(f"report written to {args.json_path}")
    return 1 if solved else 0


if __name__ == "__main__":
    sys.exit(main())
