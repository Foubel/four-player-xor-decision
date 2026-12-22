"""Audit the exact set of declared checks and their axiom reports."""
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parents[1]
wanted = re.findall(r"^#print axioms (\S+)$", (base / "Checks.lean").read_text(), re.M)
if len(wanted) != 88 or len(set(wanted)) != 88:
    raise SystemExit("Unexpected root list")
allowed = {"Classical.choice", "propext", "Quot.sound"}
log = Path(sys.argv[1]) if len(sys.argv) > 1 else base / "verification/checks.log"
text = log.read_text()
seen = {}
for name, raw in re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", text, re.M):
    if name in seen:
        raise SystemExit(f"Duplicate report for {name}")
    seen[name] = {a.strip() for a in raw.split(",") if a.strip()}
    if not seen[name] <= allowed:
        raise SystemExit(f"Unexpected axiom for {name}")
if seen.keys() != set(wanted) or re.search(r"\berror:|\bsorryAx\b", text):
    raise SystemExit(f"Invalid log or mismatched reports {seen.keys() ^ set(wanted)}")
print(f"Verified axiom reports for {len(seen)} roots. Allowed set respected.")
