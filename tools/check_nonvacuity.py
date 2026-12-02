#!/usr/bin/env python3
"""Detect vacuous task statements: hypotheses that no term can satisfy.

Several published task statements carry interval guards written in *binder*
position, e.g.

    theorem ... : (∀ x1 ≤ (99999999999999 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → ... ) := by

Here ``x1 ≤ 10^14 - 1`` and ``10^14 ≤ x1`` cannot both hold, so the statement is
true for trivial reasons and proves nothing about the mathematics it advertises.
This checker extracts every numeric comparison of the shape ``x ≤ e`` / ``e ≤ x``
(or with ``<``), evaluates the endpoints with exact rational arithmetic, and
reports statements whose bounds are mutually contradictory.

Usage
-----
    python tools/check_nonvacuity.py                    # scan the default corpus
    python tools/check_nonvacuity.py --json report.json
    python tools/check_nonvacuity.py --verbose          # one line per module

Exit code is 1 when vacuous modules are found, so it can be wired into CI.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import sys
from fractions import Fraction

DEFAULT_ROOT = os.path.join("lean", "Conjectures")

# --------------------------------------------------------------------------- #
# statement extraction
# --------------------------------------------------------------------------- #

THEOREM_RE = re.compile(r"^theorem\s+(\S+)", re.MULTILINE)


def theorem_statement(text: str) -> str:
    """Return the whole type region of the first theorem in ``text``.

    This is the text between the theorem name and ``:= by``: every binder and
    the conclusion, i.e. every hypothesis the statement can carry.  Isolating
    just the conclusion would require bracket matching that Lean's notations
    (``|·|``, ``⌊·⌋``, ``{· | ·}``) make fragile, and the guard we look for may
    sit in binder position anyway.
    """
    m = THEOREM_RE.search(text)
    if not m:
        return ""
    by = text.find(":= by", m.end())
    if by < 0:
        return ""
    return text[m.end():by].strip()


# --------------------------------------------------------------------------- #
# interval guard extraction
# --------------------------------------------------------------------------- #

VAR_RE = re.compile(r"\bx(\d+)\b")

TYPE_ASCRIPTION = re.compile(r"\(\s*([0-9][0-9.eE+\-*/ ]*?)\s*:\s*(?:ℝ|ℕ|ℤ|ℚ)\s*\)")
TRAILING_ASCRIPTION = re.compile(r"\s*:\s*(?:ℝ|ℕ|ℤ|ℚ)\s*$")
CAST = re.compile(r"↑")


def _strip_outer_parens(expr: str) -> str:
    expr = expr.strip()
    while expr.startswith("(") and expr.endswith(")"):
        depth = 0
        for i, ch in enumerate(expr):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(expr) - 1:
                    return expr
        expr = expr[1:-1].strip()
    return expr


def evaluate(expr: str):
    """Evaluate an endpoint expression exactly, returning a Fraction or None."""
    expr = _strip_outer_parens(expr)
    if not expr:
        return None
    expr = TYPE_ASCRIPTION.sub(r"(\1)", expr)
    expr = TRAILING_ASCRIPTION.sub("", expr)
    expr = CAST.sub("", expr)
    expr = expr.replace("Real.sqrt", "sqrt").replace("√", "sqrt")
    expr = re.sub(r"sqrt\s*([0-9]+(?:\.[0-9]+)?)", r"sqrt(\1)", expr)
    expr = expr.replace("^", "**")
    expr = re.sub(r"\b(?:Nat|Int|Real|Rat)\.[A-Za-z_]+", "", expr)
    if not re.fullmatch(r"[0-9eE.+\-*/() sqrt]*", expr):
        return None
    try:
        value = eval(expr, {"__builtins__": {}}, {"sqrt": lambda t: math.sqrt(float(t))})
    except Exception:
        return None
    if isinstance(value, bool):
        return None
    try:
        return Fraction(value).limit_denominator(10 ** 18)
    except (TypeError, ValueError, OverflowError):
        return None


def _scan_operand(s: str, i: int):
    """Read one arithmetic operand starting at ``i`` (skipping spaces)."""
    n = len(s)
    while i < n and s[i] == " ":
        i += 1
    if i >= n:
        return None, i
    if s[i] == "(":
        depth = 0
        j = i
        while j < n:
            if s[j] == "(":
                depth += 1
            elif s[j] == ")":
                depth -= 1
                if depth == 0:
                    return s[i:j + 1], j + 1
            j += 1
        return None, i
    j = i
    while j < n and (s[j].isalnum() or s[j] in "._^*/"):
        j += 1
    if j == i:
        return None, i
    return s[i:j], j


def _scan_operand_back(s: str, i: int):
    """Read one arithmetic operand ending just before ``i`` (skipping spaces)."""
    while i > 0 and s[i - 1] in " \n\t\r":
        i -= 1
    if i == 0:
        return None, 0
    if s[i - 1] == ")":
        depth = 0
        j = i - 1
        while j >= 0:
            if s[j] == ")":
                depth += 1
            elif s[j] == "(":
                depth -= 1
                if depth == 0:
                    return s[j:i], j
            j -= 1
        return None, 0
    j = i
    while j > 0 and (s[j - 1].isalnum() or s[j - 1] in "._^*/"):
        j -= 1
    if j == i:
        return None, i
    return s[j:i], j


def _skip_spaces(s: str, i: int) -> int:
    while i < len(s) and s[i] in " \n\t\r":
        i += 1
    return i


def _operand_end(s: str, i: int):
    """End index of a single operand starting at or after ``i``."""
    i = _skip_spaces(s, i)
    n = len(s)
    if i >= n:
        return None
    if s[i] == "(":
        depth = 0
        j = i
        while j < n:
            if s[j] == "(":
                depth += 1
            elif s[j] == ")":
                depth -= 1
                if depth == 0:
                    return j + 1
            j += 1
        return None
    j = i
    while j < n and (s[j].isalnum() or s[j] in "._^*/"):
        j += 1
    return j if j > i else None


def _root_prefix(s: str, i: int) -> int:
    """Skip a leading radix sign (``√`` or ``Real.sqrt``) if present."""
    i = _skip_spaces(s, i)
    if s.startswith("√", i):
        return i + 1
    if s.startswith("Real.sqrt", i):
        return i + len("Real.sqrt")
    return i


def _forward(s: str, i: int):
    """A whole arithmetic expression starting at ``i``: ``(10 : ℝ) ^ (14 : ℕ)``."""
    n = len(s)
    start = _skip_spaces(s, i)
    end = _operand_end(s, _root_prefix(s, start))
    if end is None:
        return None
    while True:
        j = _skip_spaces(s, end)
        if j < n and s[j] in "^*/+-":
            nxt = _operand_end(s, _root_prefix(s, j + 1))
            if nxt is None:
                break
            end = nxt
        else:
            break
    return s[start:end]


def _operand_start(s: str, i: int):
    """Start index of a single operand ending at or before ``i``."""
    while i > 0 and s[i - 1] in " \n\t\r":
        i -= 1
    if i <= 0:
        return None
    if s[i - 1] == ")":
        depth = 0
        j = i - 1
        while j >= 0:
            if s[j] == ")":
                depth += 1
            elif s[j] == "(":
                depth -= 1
                if depth == 0:
                    return j
            j -= 1
        return None
    j = i
    while j > 0 and (s[j - 1].isalnum() or s[j - 1] in "._^*/"):
        j -= 1
    return j if j < i else None


def _backward(s: str, i: int):
    """A whole arithmetic expression ending before ``i``."""
    end = i
    while end > 0 and s[end - 1] in " \n\t\r":
        end -= 1
    start = _operand_start(s, end)
    if start is None:
        return None
    while True:
        k = start
        while k > 0 and s[k - 1] in " \n\t\r":
            k -= 1
        if k > 0 and s[k - 1] in "^*/+-":
            prev = _operand_start(s, k - 1)
            if prev is None:
                break
            start = prev
        else:
            break
    return s[start:end]


GUARD_LEAD = set("(,→∧∀:")
GUARD_TRAIL = set(",→∧)")


def _prev_char(s: str, i: int):
    while i > 0 and s[i - 1] in " \n\t\r":
        i -= 1
    return s[i - 1] if i > 0 else ""


def _next_char(s: str, i: int):
    i = _skip_spaces(s, i)
    return s[i] if i < len(s) else ""


def interval_bounds(stmt: str):
    """Collect lower/upper bounds per variable, only from guard positions.

    A variable occurrence only counts as a guard when it sits in a binding or
    hypothesis position: ``∀ x1 ≤ e``, ``… , x1 ≤ e``, ``e ≤ x1 →`` and so on.
    This keeps occurrences inside a term (``ψ x1 - x1``, ``0.94 * √x1``) out.
    """
    lowers: dict[str, list] = {}
    uppers: dict[str, list] = {}
    for m in VAR_RE.finditer(stmt):
        var = "x" + m.group(1)
        nxt = _next_char(stmt, m.end())
        prv = _prev_char(stmt, m.start())
        if nxt in "≤<" and (prv in GUARD_LEAD or prv == ""):
            j = _skip_spaces(stmt, m.end())          # index of the comparison
            expr = _forward(stmt, j + 1)             # operand after it
            val = evaluate(expr) if expr else None
            if val is not None:
                uppers.setdefault(var, []).append(val)
        elif prv in "≤<" and (nxt in GUARD_TRAIL or nxt == ""):
            k = m.start()
            while k > 0 and stmt[k - 1] == " ":
                k -= 1
            expr = _backward(stmt, k - 1)            # operand before the comparison
            val = evaluate(expr) if expr else None
            if val is not None:
                lowers.setdefault(var, []).append(val)
    return lowers, uppers


def vacuity(stmt: str):
    """Return (variable, lower, upper) when the hypotheses are unsatisfiable."""
    lowers, uppers = interval_bounds(stmt)
    for var in sorted(set(lowers) & set(uppers)):
        lo = max(lowers[var])
        hi = min(uppers[var])
        if lo > hi:
            return var, lo, hi
    return None


# --------------------------------------------------------------------------- #
# catalogue hand-off
# --------------------------------------------------------------------------- #

ROUTES = os.path.join("research", "problems")


def registry_index(repo: str, problem: str):
    """Map module name -> task id, from the checkout registry."""
    if problem == "goldbach":
        path = os.path.join(repo, "research", "gaps.json")
        if not os.path.isfile(path):
            return {}
        with open(path, encoding="utf-8") as stream:
            payload = json.load(stream)
        gaps = payload["gaps"] if isinstance(payload, dict) else payload
    else:
        path = os.path.join(repo, "research", "problems.json")
        if not os.path.isfile(path):
            return {}
        with open(path, encoding="utf-8") as stream:
            gaps = json.load(stream)[problem]["gaps"]
    return {gap["module"]: gap["id"] for gap in gaps if isinstance(gap.get("module"), str)}


def route_index(repo: str, problem: str):
    """Map task id -> path of its route source JSON, if the desk has one.

    Cut-generated tasks are content addressed and have no source file under
    ``research/problems/<problem>/routes``; only the named tasks do.
    """
    base = os.path.join(repo, ROUTES, problem, "routes")
    index = {}
    if not os.path.isdir(base):
        return index
    for root, _dirs, files in os.walk(base):
        for name in files:
            if name.startswith("L-") and name.endswith(".json"):
                index[name[:-5]] = os.path.join(root, name)
    return index


def catalogue_entries(findings, repo: str, problem: str):
    """Turn vacuity findings into actionable closure candidates.

    A finding whose task has a route source can be closed the way PR #7254
    closes the Ratios tasks, by setting ``claims_closed`` in that JSON and
    regenerating ``research/gaps.json``.  A content-addressed finding has no
    source file, so it can only be reported to the desk.
    """
    index = route_index(repo, problem)
    registry = registry_index(repo, problem)
    entries = []
    for item in findings:
        module = item["module"]
        short = module.rsplit(".", 1)[-1]
        if module in registry:
            ident = registry[module]
            kind = "task"
        elif short.startswith("Task"):
            ident = "L-{}-cut-{}".format(problem, short[len("Task"):])
            kind = "task"
        elif short.startswith("Cut"):
            ident = None
            kind = "cut"
        else:
            ident = None
            kind = "other"
        source = index.get(ident) if ident else None
        entries.append({
            "id": ident,
            "module": module,
            "kind": kind,
            "variable": item["variable"],
            "lower": item["lower"],
            "upper": item["upper"],
            "route_json": source,
            "action": "patch claims_closed" if source else "report to desk",
        })
    return entries


# --------------------------------------------------------------------------- #
# driver
# --------------------------------------------------------------------------- #


def module_name(root: str, path: str) -> str:
    """``lean/Conjectures/Goldbach/X.lean`` -> ``Conjectures.Goldbach.X``."""
    lean_dir = os.path.dirname(os.path.abspath(root))
    relative = os.path.relpath(os.path.abspath(path), lean_dir)
    return relative[:-len(".lean")].replace(os.sep, ".")


def scan(root: str, verbose: bool = False):
    findings = []
    checked = 0
    unparsed = 0
    paths = []
    for base, _dirs, files in os.walk(root):
        for name in sorted(files):
            if name.endswith(".lean"):
                paths.append(os.path.join(base, name))
    for path in sorted(paths):
        name = os.path.basename(path)
        try:
            text = open(path, encoding="utf-8").read().replace("\r\n", "\n")
        except (OSError, UnicodeDecodeError):
            continue
        stmt = theorem_statement(text)
        if not stmt:
            unparsed += 1
            continue
        checked += 1
        hit = vacuity(stmt)
        if hit:
            var, lo, hi = hit
            findings.append({
                "module": module_name(root, path),
                "file": path,
                "variable": var,
                "lower": str(lo),
                "upper": str(hi),
                "statement": " ".join(stmt.split())[:400],
            })
        elif verbose:
            print(f"ok      {name[:-5]}")
    return {"checked": checked, "unparsed": unparsed, "vacuous": findings}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=DEFAULT_ROOT, help="directory of Lean task files")
    parser.add_argument("--json", dest="json_path", help="write the full report as JSON")
    parser.add_argument("--verbose", action="store_true", help="print every module's verdict")
    parser.add_argument("--problem", default="goldbach",
                        help="desk slug used when naming content-addressed tasks (default: goldbach)")
    parser.add_argument("--catalogue-report", metavar="PATH",
                        help="write closure candidates as JSON lines (see catalogue_entries)")
    args = parser.parse_args()

    if not os.path.isdir(args.root):
        parser.error(f"{args.root} is not a directory")

    report = scan(args.root, verbose=args.verbose)
    print(f"scanned {report['checked']} statements, {report['unparsed']} unparsed, "
          f"{len(report['vacuous'])} vacuous")
    for item in report["vacuous"]:
        print(f"  VACUOUS {item['module']}: {item['variable']} >= {item['lower']} "
              f"and {item['variable']} <= {item['upper']}")
    if args.json_path:
        with open(args.json_path, "w", encoding="utf-8") as stream:
            json.dump(report, stream, ensure_ascii=False, indent=1)
        print(f"report written to {args.json_path}")
    if args.catalogue_report:
        repo_root = os.path.dirname(os.path.abspath(args.root))
        entries = catalogue_entries(report["vacuous"], repo_root, args.problem)
        with open(args.catalogue_report, "w", encoding="utf-8") as stream:
            for entry in entries:
                stream.write(json.dumps(entry, ensure_ascii=False) + "\n")
        patchable = sum(1 for entry in entries if entry["action"] == "patch claims_closed")
        print(f"catalogue report written to {args.catalogue_report} "
              f"({patchable} patchable, {len(entries) - patchable} to report)")
    return 1 if report["vacuous"] else 0


if __name__ == "__main__":
    sys.exit(main())
