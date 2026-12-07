#!/usr/bin/env python3
"""Conservative source hygiene check; not a replacement for kernel replay.

Ignore line comments, nested Lean block comments, and quoted strings before
searching for unsupported proof holes or native/oracle declarations.
"""
from pathlib import Path
import json
import re
import sys

FORBIDDEN = {"sorry", "admit", "axiom", "unsafe", "native_decide", "implemented_by", "extern"}

def strip_comments_strings(text):
    out = list(text)
    i = 0
    while i < len(text):
        start = i
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth += 1; i += 2
                elif text.startswith("-/", i):
                    depth -= 1; i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("Unterminated block comment")
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1; break
                else:
                    i += 1
            else:
                raise ValueError("Unterminated quoted string")
        else:
            i += 1
            continue
        for j in range(start, min(i, len(text))):
            if out[j] != "\n":
                out[j] = " "
    return "".join(out)


def check(root):
    paths = sorted(root.glob("*.lean")) + sorted((root / "Section4").glob("*.lean"))
    errors = []
    for p in paths:
        stripped = strip_comments_strings(p.read_text())
        for match in re.finditer(r"[A-Za-z_][A-Za-z_0-9']*", stripped):
            if match.group() in FORBIDDEN:
                line = stripped.count("\n", 0, match.start()) + 1
                errors.append(f"{p.relative_to(root)}:{line}: {match.group()}")
    if errors:
        raise SystemExit("FAIL:\n" + "\n".join(errors))
    summary = {"status": "passed", "lean_files_checked": len(paths),
               "forbidden_tokens": sorted(FORBIDDEN),
               "scope": "Source hygiene only; kernel and axiom audit are separate checks."}
    (root / "verification").mkdir(exist_ok=True)
    (root / "verification/source-check.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"PASS: {len(paths)} Lean sources; no unsupported proof-hole/native/oracle tokens")

if __name__ == "__main__":
    check(Path(sys.argv[1] if len(sys.argv) > 1 else __file__).resolve().parent.parent
          if len(sys.argv) == 1 else Path(sys.argv[1]).resolve())
