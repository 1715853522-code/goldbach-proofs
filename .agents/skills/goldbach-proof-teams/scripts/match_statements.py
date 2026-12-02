#!/usr/bin/env python3
"""Recover frozen statement text from a checkout using saved desk snapshots."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys


def load(path):
    return json.loads(path.read_bytes())


def closing_delimiter(text):
    opening, closing = {"(": "()", "{": "{}", "[": "[]"}[text[0]]
    depth = 0
    for token in re.finditer(f"[{re.escape(opening + closing)}]", text):
        depth += 1 if token[0] == opening else -1
        if depth == 0:
            return token.start()
    return None


def cut_types(path):
    """Recognize the frozen parent type and typed premises in a generated Cut header."""
    text = path.read_bytes().decode("utf-8")
    head = re.search(r"^theorem[ \t]+Conjectures\.Cuts\." + re.escape(path.stem) + r"\b", text, re.M)
    if not head:
        return
    tail = text[head.end():].lstrip()
    while tail.startswith(("(", "{", "[")):
        end = closing_delimiter(tail)
        if end is None:
            return
        name, colon, premise = tail[1:end].partition(":")
        if colon and name.strip():
            yield premise.strip()
        tail = tail[end + 1:].lstrip()
    if not tail.startswith(":"):
        return
    tail = tail[1:].lstrip()
    if tail.startswith("("):
        end = closing_delimiter(tail)
        if end is not None and tail[end + 1:].lstrip().startswith(":="):
            yield tail[:end + 1]
            return
    # Manually formatted headers may omit the generated enclosing parentheses.
    proof = re.search(r":=\s*by\b", tail)
    if proof:
        yield tail[:proof.start()].rstrip()


def spellings(text):
    # Formatting generates candidates only. The catalogue hash still decides every match.
    forms = [text]
    if text.startswith("(") and text.endswith(")"):
        forms.append(text[1:-1])
    for form in forms:
        yield form
        yield form.strip()
        yield form.replace("\r\n", "\n")
        yield " ".join(form.split())
        yield "\n".join(line.strip() for line in form.splitlines())


def match_statements(tasks, catalogue, repo, ids):
    listed = dict.fromkeys(row["id"] for row in tasks["tasks"])
    selected = dict.fromkeys(ids) if ids else listed
    unknown = selected.keys() - listed.keys()
    if unknown:
        raise ValueError(f"IDs absent from the saved tasks list: {', '.join(sorted(unknown))}")

    hashes = {}
    for row in catalogue["gaps"]:
        ident = row["id"]
        if ident not in selected:
            continue
        digest = row["statement_sha256"]
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"invalid statement_sha256 for {ident}")
        if hashes.setdefault(ident, digest) != digest:
            raise ValueError(f"conflicting catalogue hashes for {ident}")

    missing = set(hashes.values())
    matches = {}

    def consider(statement, source):
        digest = hashlib.sha256(statement.encode("utf-8")).hexdigest()
        if digest in missing:
            matches[digest] = {"statement": statement, "source": source.relative_to(repo).as_posix()}
            missing.remove(digest)

    if missing:
        problem = tasks["problem"]
        if problem == "goldbach":
            registry = repo / "research/gaps.json"
            desk = load(registry)
        else:
            registry = repo / "research/problems.json"
            desk = load(registry)[problem]
        for row in desk["gaps"]:
            consider(row["statement"], registry)

    if missing:
        cuts = repo / "lean/Conjectures/Cuts"
        if not cuts.is_dir():
            raise ValueError(f"missing cut directory: {cuts}")
        for path in sorted(cuts.glob("Cut*.lean")):
            for raw in cut_types(path):
                for candidate in dict.fromkeys(spellings(raw)):
                    consider(candidate, path)
            if not missing:
                break

    results = []
    for ident in selected:
        digest = hashes.get(ident)
        record = {"id": ident, "statement_sha256": digest}
        if digest in matches:
            record.update(status="matched", **matches[digest])
        else:
            record.update(status="missing", reason="no_local_match" if digest else "no_catalogue_entry")
        results.append(record)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tasks", type=Path, required=True, help="saved goldbach.py tasks output")
    parser.add_argument("--catalogue", type=Path, required=True, help="saved goldbach.py catalogue-status output")
    parser.add_argument("--repo", type=Path, default=Path("."), help="checkout root (default: current directory)")
    parser.add_argument("--ids", nargs="+", default=[], help="restrict to these task IDs, in this order")
    args = parser.parse_args()
    try:
        rows = match_statements(load(args.tasks), load(args.catalogue), args.repo, args.ids)
    except (KeyError, OSError, TypeError, ValueError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")
    print(json.dumps(rows, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
