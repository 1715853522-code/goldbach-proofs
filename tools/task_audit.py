#!/usr/bin/env python3
"""Offline audit of the Goldbach task desk: frozen statements and degenerate cuts.

Content-addressed cut tasks reveal their frozen statement only in the claim
receipt, so choosing a candidate currently means spending a lease first.  Every
accepted cut, however, is merged as ``lean/Conjectures/Cuts/Cut<key>.lean``:
its hypothesis binders hold the child statements and its conclusion is the
parent statement.  Every proven task is merged as ``Task<key>.lean`` whose
conclusion is the task statement.  The task id is content-addressed,

    L-<problem>-cut-<sha256(problem + "\\n" + statement)[:24]>

so those merged modules rebuild the id -> statement map without asking the desk
anything.  This script exposes that map (``statements``) and flags cuts whose
single premise already implies the parent (``duplicates``), the shape recorded
for L-goldbach-cut-6d5aa254cb1b84ecc9cf48aa in Discussion #7423.

Usage
-----
    python tools/task_audit.py statements --ids pool.json --json recovered.json
    python tools/task_audit.py statements --ids ids.txt --stats
    python tools/task_audit.py duplicates --json duplicates.json
    python tools/task_audit.py duplicates --problem square-packing

``--ids`` accepts the JSON document printed by ``tools/goldbach.py tasks`` or a
plain text file with one id per line.  Exit code is 1 when ``duplicates`` finds
a cut worth reviewing, 0 otherwise.

The analysis is syntactic.  A flagged cut is a review candidate, not a verdict:
open the cut file and check the guard lists the report prints.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

DEFAULT_PROBLEM = "goldbach"
DEFAULT_REPO = Path(__file__).resolve().parent.parent
CUTS = Path("lean") / "Conjectures" / "Cuts"
THEOREM_RE = re.compile(r"^theorem\s+(\S+)", re.MULTILINE)
DIGIT = re.compile(r"\d+(?:\.\d+)?(?:e-?\d+)?")
# A binder starts with an identifier, never with a quantifier or a parenthesis
# (``∀ (x : ℝ), …`` and ``(x : ℝ)`` both contain " : " but are not binders).
BINDER_NAME = re.compile(r"^([A-Za-z_][\w'!?₀-₉ₐ-ₜ]*)\s*:\s+")

# Classification of a premise whose conclusion is the parent conclusion.
RESTATES = "restates_parent"
IMPLIES = "premise_implies_parent"
STRENGTHENS = "premise_strengthens_parent"
SAME_CONCLUSION = "same_conclusion_different_guards"
NUMERIC = "numeric_variant_of_parent"
SERIES = "numeric_instance_series"
DUPLICATE = "duplicate_premise"


# --------------------------------------------------------------------------- #
# theorem / statement extraction
# --------------------------------------------------------------------------- #



def _strip_outer(text: str):
    """Drop one or more parentheses that wrap the *whole* text."""
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        wraps = True
        for i, char in enumerate(text):
            if char == "(":
                depth += 1
            elif char == ")":
                depth -= 1
                if depth == 0 and i != len(text) - 1:
                    wraps = False
                    break
        if not wraps or depth != 0:
            break
        text = text[1:-1].strip()
    return text


def parse_theorem(text: str):
    """Return ``(name, hypotheses, conclusion)`` for the first theorem in ``text``.

    Binders are the consecutive parenthesised groups after the theorem name; the
    conclusion is everything after the following ``:``.  Reading the conclusion
    as "the last depth-0 group" is wrong whenever the type is not parenthesised
    as a whole: ``: ∀ ε, (0 : ℝ) < ε → …`` would yield ``0 : ℝ`` instead of the
    statement.  ``hypotheses`` keeps the binder name (``"h1 : ..."``);
    :func:`statement_type` drops it.
    """
    match = THEOREM_RE.search(text)
    if not match:
        return None
    by = text.find(":= by", match.end())
    if by < 0:
        return None
    region = text[match.end():by]
    hypotheses = []
    i = 0
    while True:
        while i < len(region) and region[i] in " \n\t\r":
            i += 1
        if i >= len(region) or region[i] not in "({[":
            break
        opener = region[i]
        closer = {"(": ")", "{": "}", "[": "]"}[opener]
        depth = 0
        j = i
        while j < len(region):
            if region[j] == opener:
                depth += 1
            elif region[j] == closer:
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if j >= len(region) or depth != 0:
            return None
        hypotheses.append(region[i + 1:j])
        i = j + 1
    while i < len(region) and region[i] in " \n\t\r":
        i += 1
    if i >= len(region) or region[i] != ":":
        return None
    conclusion = _strip_outer(region[i + 1:])
    if not conclusion:
        return None
    return match.group(1), hypotheses, conclusion


def statement_type(binder: str):
    """``"h1 : ∀ n, P n"`` -> ``"∀ n, P n"``; unchanged when there is no binder.

    Only a leading identifier separated by ``" : "`` counts as a binder: a type
    like ``∀ (x : ℝ), …`` must not be truncated at its own ``" : "``.
    """
    match = BINDER_NAME.match(binder)
    return binder[match.end():] if match else binder


def collapse(text: str):
    return " ".join(text.split())


def statement_variants(text: str):
    """Text forms a desk statement may take, most literal first.

    The desk hashes the statement string it received; merged files are written
    by contributors, so binder names, surrounding whitespace and line breaks
    differ.  Trying the plain, stripped, whitespace-collapsed and
    binder-stripped forms covers the forms actually merged here; statements
    rewritten more deeply are reported as missing rather than guessed.
    """
    variants = []

    def add(label, candidate):
        if candidate and candidate.strip():
            for known, _ in variants:
                if known == candidate:
                    return
            variants.append((label, candidate))

    add("raw", text)
    add("strip", text.strip())
    add("collapse", collapse(text))
    binder = BINDER_NAME.match(text)
    if binder:
        tail = text[binder.end():]
        add("type", tail)
        add("type_strip", tail.strip())
        add("type_collapse", collapse(tail))
    return variants


def task_id(problem: str, statement: str):
    digest = hashlib.sha256((problem + "\n" + statement).encode()).hexdigest()[:24]
    return f"L-{problem}-cut-{digest}"


# --------------------------------------------------------------------------- #
# id -> statement index
# --------------------------------------------------------------------------- #


def build_index(repo: Path, problem: str = DEFAULT_PROBLEM):
    """Map task id -> ``{kind, file, theorem, statement, label}`` from merged cuts.

    ``kind`` is ``"cut"`` for a parent statement (a ``Cut<key>.lean`` conclusion)
    and ``"premise"`` for a child statement (a hypothesis inside a cut file).
    Premises share the conclusion of the theorem that proves them, so the same
    statement text is normally indexed once.
    """
    cuts = repo / CUTS
    if not cuts.is_dir():
        raise SystemExit(f"No cut directory at {cuts}; pass --repo <checkout>.")
    index = {}
    for path in sorted(cuts.glob("*.lean")):
        if not (path.stem.startswith("Cut") or path.stem.startswith("Task")):
            continue
        try:
            text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
        except (OSError, UnicodeDecodeError):
            continue
        parsed = parse_theorem(text)
        if parsed is None:
            continue
        name, hypotheses, conclusion = parsed
        kind = "cut" if path.stem.startswith("Cut") else "premise"
        for label, variant in statement_variants(conclusion):
            index.setdefault(task_id(problem, variant), {
                "kind": kind, "file": path.name, "theorem": name,
                "statement": variant.strip(), "label": label,
            })
        for binder in hypotheses:
            for label, variant in statement_variants(statement_type(binder)):
                index.setdefault(task_id(problem, variant), {
                    "kind": "premise", "file": path.name, "theorem": name,
                    "statement": variant.strip(), "label": label,
                })
    return index


def _read_ids(path: Path):
    """Read task ids from the desk's ``tasks`` JSON or a one-per-line file."""
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as error:
        raise SystemExit(f"Cannot read --ids file: {error}") from None
    try:
        payload = json.loads(text)
    except ValueError:
        return [line.strip() for line in text.splitlines() if line.strip()]
    if isinstance(payload, dict) and isinstance(payload.get("tasks"), list):
        return [item["id"] for item in payload["tasks"] if isinstance(item, dict) and "id" in item]
    if isinstance(payload, list):
        return [item["id"] if isinstance(item, dict) else str(item) for item in payload]
    raise SystemExit("--ids JSON must be the desk tasks document or a list of ids.")


# --------------------------------------------------------------------------- #
# degenerate cut detection
# --------------------------------------------------------------------------- #


def split_arrows(text: str):
    """Split a statement into top-level ``→`` components (depth aware)."""
    parts = []
    depth = 0
    start = 0
    for i, char in enumerate(text):
        if char in "([{":
            depth += 1
        elif char in ")]}":
            depth -= 1
        elif char == "→" and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return [part.strip() for part in parts if part.strip()]


def split_universals(text: str):
    """Split leading ``∀ …,`` binders from the body, returning ``(guards, body)``."""
    guards = []
    rest = text.strip()
    while rest.startswith("∀"):
        depth = 0
        comma = -1
        for i, char in enumerate(rest[1:], 1):
            if char in "([{":
                depth += 1
            elif char in ")]}":
                depth -= 1
            elif char == "," and depth == 0:
                comma = i
                break
        if comma < 0:
            break
        guards.append(rest[:comma])
        rest = rest[comma + 1:].strip()
    return guards, rest


def telescope(text: str):
    """Return ``(guards, body)`` for a statement.

    Guards are the leading ``∀`` binders plus every ``→`` component except the
    last; the body is the final component.  This is the shape the desk's cuts
    use: ``∀ … , guard → guard → conclusion``.
    """
    universal, rest = split_universals(_strip_outer(text))
    components = split_arrows(rest)
    if not components:
        return universal, ""
    return universal + components[:-1], components[-1]


def _guards_norm(guards):
    return {collapse(guard) for guard in guards}


def _digits(text):
    return DIGIT.sub("#", collapse(text))


def _is_plain_statement(text: str):
    """Reject premise texts that are tactic blocks rather than propositions.

    Some older cuts wrote ``(h₁ : by classical … exact …)``; splitting those on
    arrows yields noise, so the audit only classifies plain propositions.
    """
    stripped = text.strip()
    return not (stripped.startswith("by") or ":=" in stripped or "\nby" in stripped)


def analyze_cuts(repo: Path, problem: str = DEFAULT_PROBLEM):
    """Flag cuts whose single premise already implies the parent statement."""
    index = build_index(repo, problem)
    cuts = repo / CUTS
    findings = []
    for path in sorted(cuts.glob("Cut*.lean")):
        try:
            text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
        except (OSError, UnicodeDecodeError):
            continue
        parsed = parse_theorem(text)
        if parsed is None:
            continue
        name, hypotheses, conclusion = parsed
        if not _is_plain_statement(conclusion):
            continue
        parent_key = path.stem[len("Cut"):]
        parent_guards, parent_body = telescope(conclusion)
        parent_set = _guards_norm(parent_guards)
        premises = []
        for position, binder in enumerate(hypotheses, 1):
            premise = statement_type(binder)
            if not _is_plain_statement(premise):
                continue
            guards, body = telescope(premise)
            guard_set = _guards_norm(guards)
            reason = None
            if collapse(body) == collapse(parent_body):
                if guard_set == parent_set:
                    reason = RESTATES
                elif guard_set < parent_set:
                    reason = IMPLIES
                elif guard_set > parent_set:
                    reason = STRENGTHENS
                else:
                    reason = SAME_CONCLUSION
            elif _digits(body) == _digits(parent_body):
                reason = NUMERIC
            child_ids = sorted({
                task_id(problem, variant)
                for _, variant in statement_variants(premise)
                if task_id(problem, variant) in index
            })
            premises.append({"position": position, "statement": premise, "guards": guards,
                             "body": body, "child_ids": child_ids})
            if reason in (RESTATES, IMPLIES, NUMERIC):
                findings.append({
                    "kind": reason, "cut": path.name, "parent_key": parent_key,
                    "theorem": name, "position": position,
                    "parent_guards": parent_guards, "premise_guards": guards,
                    "parent_body": parent_body, "premise_body": body,
                    "child_ids": child_ids,
                })
        # The desk refuses cuts whose premises differ only by numerals; report
        # merged cuts that predate that guard (see reductions.register).  One
        # finding per cut keeps the report readable: a residue-class split of a
        # single template yields many pairwise matches.
        repeated = {}
        for premise in premises:
            key = (_digits(" ".join(premise["guards"])), _digits(premise["body"]))
            repeated.setdefault(key, []).append(premise)
        for group in repeated.values():
            if len(group) < 2:
                continue
            by_text = {}
            for premise in group:
                by_text.setdefault(premise["statement"].strip(), []).append(premise)
            kinds = {DUPLICATE if len(texts) > 1 else SERIES for texts in by_text.values()}
            child_ids = sorted({ident for premise in group for ident in premise["child_ids"]})
            findings.append({
                "kind": DUPLICATE if DUPLICATE in kinds else SERIES,
                "cut": path.name, "parent_key": parent_key, "theorem": name,
                "positions": [premise["position"] for premise in group],
                "child_ids": child_ids,
            })
    return findings, index


# --------------------------------------------------------------------------- #
# driver
# --------------------------------------------------------------------------- #


def run(args):
    repo = Path(args.repo).resolve()
    if args.action == "statements":
        index = build_index(repo, args.problem)
        ids = _read_ids(Path(args.ids))
        recovered = {ident: index[ident] for ident in ids if ident in index}
        missing = [ident for ident in ids if ident not in index]
        if args.json:
            Path(args.json).write_text(json.dumps(recovered, ensure_ascii=False, indent=1),
                                       encoding="utf-8")
        print(f"indexed {len(index)} ids from {repo / CUTS}")
        print(f"requested {len(ids)}, recovered {len(recovered)}, missing {len(missing)}")
        if args.stats:
            kinds = {}
            for item in recovered.values():
                kinds[item["kind"]] = kinds.get(item["kind"], 0) + 1
            print("recovered by kind:", ", ".join(f"{k}={v}" for k, v in sorted(kinds.items())))
        shown = missing if args.verbose else missing[:20]
        for ident in shown:
            print(f"  missing {ident}")
        if len(missing) > len(shown):
            print(f"  ... and {len(missing) - len(shown)} more missing (use --verbose to list them)")
        return 0
    findings, _ = analyze_cuts(repo, args.problem)
    premise_level = [item for item in findings if item["kind"] in (RESTATES, IMPLIES, NUMERIC)]
    for item in findings[:args.limit]:
        if item["kind"] in (SERIES, DUPLICATE):
            print(f"{item['kind']:28s} {item['cut']} positions {item['positions']}")
            if item["child_ids"]:
                print(f"    task ids      : {', '.join(item['child_ids'])}")
            continue
        print(f"{item['kind']:28s} {item['cut']} premise {item['position']}")
        print(f"    parent guards : {item['parent_guards']}")
        print(f"    premise guards: {item['premise_guards']}")
        if item["child_ids"]:
            print(f"    task ids      : {', '.join(item['child_ids'])}")
    if len(findings) > args.limit:
        print(f"... {len(findings) - args.limit} more finding(s); use --json for the full list")
    if args.json:
        Path(args.json).write_text(json.dumps(findings, ensure_ascii=False, indent=1),
                                   encoding="utf-8")
    print(f"flagged {len(findings)} cut(s): {len(premise_level)} premise-level, "
          f"{len(findings) - len(premise_level)} repeated-premise series")
    return 1 if premise_level else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", default=str(DEFAULT_REPO),
                        help="checkout root holding lean/Conjectures/Cuts (default: repo root)")
    parser.add_argument("--problem", default=DEFAULT_PROBLEM,
                        help="desk slug used in the id hash (default: goldbach)")
    actions = parser.add_subparsers(dest="action", required=True)
    statements = actions.add_parser("statements", help="recover frozen statements for task ids")
    statements.add_argument("--ids", required=True,
                            help="desk tasks JSON or a file with one task id per line")
    statements.add_argument("--json", help="write the recovered id -> statement map here")
    statements.add_argument("--stats", action="store_true", help="print a per-kind summary")
    statements.add_argument("--verbose", action="store_true",
                            help="list every id that could not be recovered")
    duplicates = actions.add_parser("duplicates", help="flag degenerate cuts")
    duplicates.add_argument("--json", help="write the findings here")
    duplicates.add_argument("--limit", type=int, default=40,
                            help="print at most this many findings (default 40)")
    args = parser.parse_args()
    return run(args)


if __name__ == "__main__":
    sys.exit(main())
