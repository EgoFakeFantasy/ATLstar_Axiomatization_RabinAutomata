#!/usr/bin/env python3
"""Build the pinned Lean project, verify transitive axioms and replay declarations."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".audit"
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
CORE = {
    "ATLRabin.Paper.completeness", "ATLRabin.Paper.soundness",
    "ATLRabin.Paper.finite_model_of_consistent", "ATLRabin.Paper.finite_countermodel",
    "ATLRabin.Paper.consistent_iff_finite", "ATLRabin.Paper.next_completeness",
    "ATLRabin.Paper.Schema.conservative_extension",
}
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|unsafeCast|native_decide|implemented_by|extern)\b")

def lean_code(s: str) -> str:
    """Remove nested comments before scanning project-owned source."""
    i, level, out = 0, 0, []
    while i < len(s):
        if s.startswith("/-", i):
            level += 1
            i += 2
        elif level and s.startswith("-/", i):
            level -= 1
            i += 2
            if level == 0:
                out.append(" ")
        elif not level and s.startswith("--", i):
            n = s.find("\n", i)
            i = len(s) if n < 0 else n
        else:
            if not level:
                out.append(s[i])
            i += 1
    if level:
        raise ValueError("unclosed Lean block comment")
    return "".join(out)

def run(args: list[str], logname: str) -> str:
    print("+", *args, flush=True)
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "3")
    with (OUT / logname).open("w", encoding="utf-8") as log:
        p = subprocess.run(args, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, env=env)
    output = (OUT / logname).read_text(encoding="utf-8")
    if p.returncode:
        raise SystemExit(f"{logname}: exit {p.returncode}\n{output[-5000:]}")
    return output

def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--clean", action="store_true", help="run lake clean before the build")
    cli.add_argument("--replay", action="store_true", help="replay every project module with the Lean kernel")
    cli.add_argument("--fresh", action="store_true", help="also replay the main theorem's complete imports into an empty environment")
    args = cli.parse_args()
    OUT.mkdir(exist_ok=True)
    files = sorted((ROOT / "ATLRabin").rglob("*.lean")) + [ROOT / "ATLRabin.lean", ROOT / "Audit.lean"]
    for f in files:
        m = FORBIDDEN.search(lean_code(f.read_text(encoding="utf-8")))
        if m:
            raise SystemExit(f"forbidden token {m[0]} in {f.relative_to(ROOT)}")
    if args.clean:
        run(["lake", "clean"], "clean.log")
    run(["lake", "build"], "build.log")
    audit = run(["lake", "env", "lean", "--trust=0", "Audit.lean"], "axioms.log")
    requested = set(re.findall(r"(?m)^#print axioms\s+(\S+)", (ROOT / "Audit.lean").read_text()))
    found: set[str] = set()
    for m in re.finditer(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", audit):
        name, payload = m.groups()
        ax = {i.strip() for i in (payload or "").split(",") if i.strip()}
        if ax - PERMITTED:
            raise SystemExit(f"{name}: unexpected axioms {sorted(ax-PERMITTED)}")
        found.add(name)
    if found != requested or not CORE.issubset(found):
        raise SystemExit(f"unverified audit targets: {sorted((requested | CORE)-found)}")
    if args.replay:
        replay = run(["lake", "env", "leanchecker", "-v", "ATLRabin"], "replay.log")
        expected = {".".join(f.relative_to(ROOT).with_suffix("").parts) for f in files if f.name != "Audit.lean"}
        actual = set(re.findall(r"(?m)^replaying (ATLRabin(?:\.[A-Za-z0-9_]+)*)\s*$", replay))
        if expected != actual:
            raise SystemExit(f"replay mismatch: missing={sorted(expected-actual)}, extra={sorted(actual-expected)}")
    if args.fresh:
        run(["lake", "env", "leanchecker", "--fresh", "-v", "ATLRabin.MainTheorems"], "fresh.log")
    print(f"PASS: {len(found)} exact theorem dependency checks; {len(files)} project-owned Lean files scanned.")
    if args.replay:
        print(f"PASS: {len(actual)} modules kernel-replayed.")
    if args.fresh:
        print("PASS: main theorem and imports reconstructed in a fresh kernel environment.")
if __name__ == "__main__":
    main()

