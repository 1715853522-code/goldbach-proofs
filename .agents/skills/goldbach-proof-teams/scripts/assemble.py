#!/usr/bin/env python3
"""Assemble a check file or a delivery file from a proof skeleton.

    python .agents/skills/goldbach-proof-teams/scripts/assemble.py --project WORKDIR OUT.lean \
        [NAME=PART.lean ...] [--upto NAME] [--axioms] [--strict]

WORKDIR/project.json describes the skeleton (paths are relative to WORKDIR):

    {
      "module": "Conjectures.Cuts.Task0123456789abcdef01234567",
      "imports": ["Mathlib", "Main", "Conjectures.Goldbach.SomeVerifiedModule"],
      "statement_file": "statement.txt",
      "prelude": ["dev/P0_defs.lean"],
      "interface": "dev/P1_iface.lean",
      "main": ["dev/P2_main.lean"],
      "final": "dev/P3_final.lean",
      "parts_dir": "parts"
    }

  module          name of the final theorem (the module the desk assigned)
  imports         module lines of the file, in this order
  statement_file  the frozen statement exactly as the desk gives it; the header becomes
                  `theorem <module> : (<statement>) := by`
  header_file     instead of statement_file: the complete header up to `:= by`, copied from the
                  stub of the claimed task (use this once the task is claimed)
  prelude         files copied first: definitions and copied verified text
  interface       file whose blocks `-- BEGIN name` ... `-- END name` hold the interface lemmas,
                  in dependency order, each with a placeholder proof until a part replaces it
  main            files copied after the blocks: the final statement proved from the interface
  final           file with the proof lines under the header (already indented)
  parts_dir       directory of integrated parts `<name>.part.lean` (default `parts`)

Each block is taken from NAME=PART.lean on the command line, else from parts_dir/NAME.part.lean,
else from the interface file (its placeholder). The marker lines are not copied.

  --upto NAME   stop after block NAME: a quick check of one part (no main, no final theorem)
  --axioms      append `#print axioms <module>`; for scratch copies only, the guard refuses it
  --strict      exit 1 when a block is still a placeholder (use it for the delivery file)

The summary line lists the blocks that are still placeholders.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

BLOCK_RE = re.compile(r"^-- BEGIN (\w+)[ \t]*\n(.*?)^-- END \1[ \t]*\n", re.S | re.M)


def read_blocks(text: str) -> list[tuple[str, str]]:
    """The interface blocks in file order."""
    blocks = [(m.group(1), m.group(2)) for m in BLOCK_RE.finditer(text)]
    names = [name for name, _ in blocks]
    dup = sorted({n for n in names if names.count(n) > 1})
    if dup:
        raise SystemExit("duplicate interface blocks: " + " ".join(dup))
    begun = re.findall(r"^-- BEGIN (\w+)", text, re.M)
    missing = [n for n in begun if n not in names]
    if missing:
        raise SystemExit("blocks without a matching END line: " + " ".join(missing))
    return blocks


def build_header(cfg: dict, work: pathlib.Path) -> str:
    if cfg.get("header_file"):
        return (work / cfg["header_file"]).read_text(encoding="utf-8").rstrip("\n")
    statement = (work / cfg["statement_file"]).read_text(encoding="utf-8").rstrip("\n")
    return f"theorem {cfg['module']} : ({statement}) := by"


def chunk(path: pathlib.Path) -> str:
    return path.read_text(encoding="utf-8").strip("\n") + "\n"


def assemble(work: pathlib.Path, overrides: dict[str, str], upto: str | None = None,
             axioms: bool = False) -> tuple[str, list[str]]:
    """Return the file text and the names of the blocks that are still placeholders."""
    cfg = json.loads((work / "project.json").read_text(encoding="utf-8"))
    blocks = read_blocks((work / cfg["interface"]).read_text(encoding="utf-8"))
    names = [name for name, _ in blocks]
    for name in list(overrides) + ([upto] if upto else []):
        if name not in names:
            raise SystemExit(f"no interface block named {name}")
    parts_dir = work / cfg.get("parts_dir", "parts")

    pieces = [chunk(work / rel) for rel in cfg.get("prelude", [])]
    stubs = []
    for name, stub in blocks:
        integrated = parts_dir / f"{name}.part.lean"
        if name in overrides:
            pieces.append(chunk(pathlib.Path(overrides[name])))
        elif integrated.is_file():
            pieces.append(chunk(integrated))
        else:
            pieces.append(stub.strip("\n") + "\n")
            stubs.append(name)
        if name == upto:
            break
    if upto is None:
        pieces.extend(chunk(work / rel) for rel in cfg.get("main", []))

    text = "".join(f"import {mod}\n" for mod in cfg["imports"]) + "\n" + "\n".join(pieces)
    if upto is None:
        final = (work / cfg["final"]).read_text(encoding="utf-8").strip("\n")
        text += "\n" + build_header(cfg, work) + "\n" + final + "\n"
        if axioms:
            text += f"\n#print axioms {cfg['module']}\n"
    return text, stubs


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Assemble a check file or a delivery file.")
    parser.add_argument("--project", default=".", help="directory holding project.json")
    parser.add_argument("out", help="file to write")
    parser.add_argument("parts", nargs="*", metavar="NAME=PART.lean",
                        help="take block NAME from this file")
    parser.add_argument("--upto", help="stop after this block")
    parser.add_argument("--axioms", action="store_true", help="append #print axioms (scratch only)")
    parser.add_argument("--strict", action="store_true", help="fail when a placeholder is left")
    args = parser.parse_args(argv)

    overrides = {}
    for item in args.parts:
        if "=" not in item:
            parser.error(f"expected NAME=PART.lean, got {item}")
        name, path = item.split("=", 1)
        overrides[name] = path
    text, stubs = assemble(pathlib.Path(args.project), overrides, args.upto, args.axioms)
    out = pathlib.Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    print(f"{out}: {len(text.encode('utf-8'))} bytes, {text.count(chr(10))} lines; "
          f"placeholders left: {' '.join(stubs) if stubs else 'none'}")
    return 1 if args.strict and stubs else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
