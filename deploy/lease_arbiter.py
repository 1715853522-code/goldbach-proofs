#!/usr/bin/env python3
"""Audit and compensate parallel attempts on the same task.

A task marked ``parallel`` in the catalogue can be claimed by several accounts at
once. The first accepted proof settles the task and releases every other open
lease with reason ``superseded``. The displaced holder used to see nothing but
``state: released`` and had no way to show that it had worked on the task, so
the platform kept no auditable record of the collision.

The desk now records the winner on every displaced lease (``superseded_by``,
``superseded_run_id``, ``superseded_head``). This tool turns that record into

* an audit list of every displaced attempt, with the winner and the time the
  displaced lease was held, and
* an optional, auditable partial credit for the displaced holder, written to the
  same ``point_adjustments`` table the leaderboard already reads.

The credit is deliberately partial and capped: the accepted proof keeps the full
points of the task, and the parallel attempts share a bounded share of it. Read
the audit list first (``--list``) and apply credits with ``--credit``.

Usage:

    python deploy/lease_arbiter.py --list
    python deploy/lease_arbiter.py --list --gap L-goldbach-linnik-eleven-high-range-grh
    python deploy/lease_arbiter.py --credit --fraction 0.25 --min-held-minutes 30
"""

import argparse
import json
import os
import sqlite3
import time
from contextlib import closing
from pathlib import Path

try:  # The admin script is run from deploy/; the test suite imports it as a module.
    from desk import canonical_handle
except ImportError:  # pragma: no cover - import style depends on the entry point
    from deploy.desk import canonical_handle

DEFAULT_REASON = "superseded_by_parallel_proof"


def open_desk(db_path):
    conn = sqlite3.connect(Path(db_path), timeout=15)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode=WAL")
    conn.executescript("""
        CREATE TABLE IF NOT EXISTS point_adjustments (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            handle TEXT NOT NULL,
            github_uid INTEGER,
            points INTEGER NOT NULL,
            reason TEXT NOT NULL,
            gap TEXT,
            run_id INTEGER UNIQUE,
            effective_at INTEGER NOT NULL,
            created_at INTEGER NOT NULL
        );
        CREATE INDEX IF NOT EXISTS point_adjustments_handle ON point_adjustments(handle);
    """)
    return conn


def displaced_leases(conn, gap=None):
    """Every lease that lost a parallel race, with the winner that beat it."""
    query = """
        SELECT l.token_hash, l.gap, l.handle, l.github_uid, l.claimed_at, l.released_at,
               l.release_reason, l.points AS lease_points, l.superseded_by, l.superseded_run_id,
               l.superseded_head
        FROM goldbach_leases AS l
        WHERE l.release_reason = 'superseded' AND l.superseded_by IS NOT NULL
          AND l.superseded_by <> l.handle AND l.run_id IS NULL
    """
    params = []
    if gap:
        query += " AND l.gap = ?"
        params.append(gap)
    query += " ORDER BY l.released_at, l.claimed_at"
    rows = []
    for row in conn.execute(query, params):
        winner = conn.execute(
            """
            SELECT handle, run_id, head, points, submitted_at, finished_at
            FROM goldbach_leases WHERE gap = ? AND verdict = 'ACCEPTED'
            ORDER BY finished_at LIMIT 1
            """,
            (row["gap"],),
        ).fetchone()
        gap_points = row["lease_points"]
        if winner is not None and winner["points"] is not None:
            gap_points = winner["points"]
        credited = conn.execute(
            "SELECT id, points FROM point_adjustments WHERE handle = ? AND gap = ? AND reason = ?",
            (row["handle"], row["gap"], DEFAULT_REASON),
        ).fetchone()
        held = (row["released_at"] or 0) - row["claimed_at"]
        rows.append({
            "gap": row["gap"],
            "handle": row["handle"],
            "github_uid": row["github_uid"],
            "claimed_at": row["claimed_at"],
            "released_at": row["released_at"],
            "held_seconds": held,
            "held_minutes": round(held / 60),
            "gap_points": gap_points,
            "superseded_by": row["superseded_by"],
            "superseded_run_id": row["superseded_run_id"],
            "superseded_head": row["superseded_head"],
            "credited_points": credited["points"] if credited else 0,
            "credit_row": credited["id"] if credited else None,
        })
    return rows


def credit_displaced(conn, rows, fraction, min_held_minutes, reason, now):
    """Award a bounded partial credit to the displaced holders of each task."""
    credited = []
    per_gap = {}
    for row in rows:
        gap = row["gap"]
        gap_points = row["gap_points"] or 0
        cap = max(1, int(round(gap_points * max(0.0, 1.0 - fraction)))) if gap_points else 0
        already = per_gap.get(gap, 0)
        if row["credited_points"]:
            per_gap[gap] = already + row["credited_points"]
            continue
        if conn.execute(
            "SELECT points FROM point_adjustments WHERE handle = ? AND gap = ? AND reason = ?",
            (row["handle"], gap, reason),
        ).fetchone():
            continue
        if row["held_minutes"] < min_held_minutes:
            continue
        if gap_points <= 0:
            continue
        points = max(1, int(round(gap_points * fraction)))
        points = min(points, max(0, cap - already))
        if points <= 0:
            continue
        with conn:
            conn.execute(
                """
                INSERT INTO point_adjustments (
                    handle, github_uid, points, reason, gap, run_id, effective_at, created_at
                ) VALUES (?, ?, ?, ?, ?, NULL, ?, ?)
                """,
                (row["handle"], row["github_uid"], points, reason, row["gap"],
                 row["released_at"] or now, now),
            )
        per_gap[gap] = already + points
        credited.append({
            "handle": row["handle"], "gap": row["gap"], "points": points,
            "reason": reason, "effective_at": row["released_at"] or now,
        })
    return credited


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument(
        "--db",
        default=str(Path(os.environ.get("STATE_DIRECTORY", "/var/lib/goldbach-web")) / "verdicts.sqlite3"),
        help="path to the desk SQLite database",
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--list", action="store_true", help="list every displaced parallel attempt")
    group.add_argument("--credit", action="store_true", help="credit the displaced holders of settled tasks")
    parser.add_argument("--gap", help="restrict to one lemma ID")
    parser.add_argument("--handle", help="restrict to one GitHub login handle")
    parser.add_argument("--fraction", type=float, default=0.25,
                        help="share of the task points credited to a displaced holder (default 0.25)")
    parser.add_argument("--min-held-minutes", type=int, default=30,
                        help="ignore attempts held for less than this many minutes (default 30)")
    parser.add_argument("--reason", default=DEFAULT_REASON, help="audit reason recorded with the credit")
    parser.add_argument("--dry-run", action="store_true", help="with --credit, report without writing")
    args = parser.parse_args()

    if not 0 <= args.fraction <= 1:
        parser.error("--fraction must be between 0 and 1")
    if args.handle and not canonical_handle(args.handle):
        parser.error("invalid GitHub handle")

    now = int(time.time())
    with closing(open_desk(args.db)) as conn:
        try:
            rows = displaced_leases(conn, args.gap)
        except sqlite3.OperationalError as failure:
            parser.error(
                f"cannot read the desk database {args.db}: {failure}. "
                "The superseded_by columns are added by the desk migration, so the updated "
                "desk has to run once before this tool can audit displaced attempts."
            )
        if args.handle:
            rows = [row for row in rows if row["handle"].casefold() == args.handle.casefold()]
        if args.list:
            print(json.dumps({"displaced": rows, "count": len(rows)}, ensure_ascii=False, indent=2))
            return

        planned = []
        for row in rows:
            gap_points = row["gap_points"] or 0
            points = max(1, int(round(gap_points * args.fraction))) if gap_points else 0
            planned.append({**row, "suggested_points": points})
        if args.dry_run:
            print(json.dumps({"would_credit": planned, "count": len(planned)}, ensure_ascii=False, indent=2))
            return
        credited = credit_displaced(conn, rows, args.fraction, args.min_held_minutes, args.reason, now)
        print(json.dumps({"credited": credited, "count": len(credited),
                          "skipped": len(rows) - len(credited)}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
