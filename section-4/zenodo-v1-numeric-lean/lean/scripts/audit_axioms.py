#!/usr/bin/env python3
"""Validate the exhaustive exported-theorem audit produced by Audit.lean."""
from pathlib import Path
import json
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
p = Path(sys.argv[1] if len(sys.argv) > 1 else "verification/axioms.log")
text = p.read_text()
records = []
counts = []
for line in text.splitlines():
    stripped = line.strip()
    if stripped.startswith("AUDITED"):
        match = re.fullmatch(r"AUDITED (\S+) \[([^\]]*)\]", stripped)
        if match is None:
            raise SystemExit(f"FAIL: malformed reserved audit line: {line}")
        records.append(match.groups())
    elif stripped.startswith("AUDIT COUNT"):
        match = re.fullmatch(r"AUDIT COUNT (\d+)", stripped)
        if match is None:
            raise SystemExit(f"FAIL: malformed reserved count line: {line}")
        counts.append(match.group(1))
if not records or len(counts) != 1:
    raise SystemExit("FAIL: no complete exhaustive audit")
if len(records) != int(counts[0]) or len({n for n, _ in records}) != len(records):
    raise SystemExit("FAIL: theorem count mismatch or duplicated records")
used = {a.strip() for _, block in records for a in block.split(",") if a.strip()}
if used - ALLOWED:
    raise SystemExit(f"FAIL: unexpected axioms: {sorted(used - ALLOWED)}")
required = {
    "Section4.paper_chain_checked", "Section4.paper_covers_real",
    "Section4.representation_additive", "Section4.section_four_of_uniform_bounds",
    "Section4.section_four_additive_of_uniform_bounds",
    "Section4.prime_weighted_deduction",
    "Section4.arithSieveCoefficient_pos_classification",
    "Section4.arith_prime_weighted_deduction",
    "Section4.eulerProduct_pos",
    "Section4.section_four_of_concrete_bounds",
    "Section4.section_four_additive_of_concrete_bounds",
}
missing = required - {name for name, _ in records}
if missing:
    raise SystemExit(f"FAIL: required exported theorems missing: {sorted(missing)}")
if "UniformAnalyticBounds" not in text or "ConcreteAnalyticBounds" not in text:
    raise SystemExit("FAIL: conditional final theorem type was not printed")
summary = {
    "status": "passed", "exported_theorems": len(records),
    "allowed_standard_axioms": sorted(ALLOWED), "used_axioms": sorted(used),
    "analytic_bridge_discharged": False,
    "note": "All exported Section4 theorems audited. The final analytic input remains explicit.",
}
p.with_suffix(".json").write_text(json.dumps(summary, indent=2) + "\n")
print(f"PASS: {len(records)} distinct exported theorems; only {sorted(used)}")
print("NOTE: UniformAnalyticBounds / ConcreteAnalyticBounds remain explicit, undischarged arguments.")
