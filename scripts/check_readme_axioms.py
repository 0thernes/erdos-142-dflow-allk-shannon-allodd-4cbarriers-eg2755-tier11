#!/usr/bin/env python3
"""Verify README verbatim `#print axioms` block matches live `VerifyAxioms.lean` output.

Usage:
  python3 scripts/check_readme_axioms.py <live_axioms_txt>
  python3 scripts/check_readme_axioms.py            # validates README block (+ live check if built)
"""
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
README = ROOT.joinpath("README.md")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def parse_axioms(text: str) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        re.S,
    )
    for m in pat.finditer(text):
        thm = m.group(1).strip()
        raw = m.group(2)
        if raw is None:
            out[thm] = []
        else:
            out[thm] = [a.strip() for a in raw.split(",") if a.strip()]
    return out


def main() -> int:
    readme_txt = README.read_text(encoding="utf-8")
    m = re.search(
        r"<!-- AXIOMS_VERBATIM:START -->\s*```text\s*(.*?)\s*```\s*<!-- AXIOMS_VERBATIM:END -->",
        readme_txt,
        re.S,
    )
    if not m:
        print("ERROR: Missing AXIOMS_VERBATIM fenced block in README.md!", file=sys.stderr)
        return 1
    recorded = parse_axioms(m.group(1))
    if len(recorded) < 47:
        print(f"ERROR: Expected at least 47 recorded theorems in README, parsed {len(recorded)}!", file=sys.stderr)
        return 1
    for thm, axs in recorded.items():
        bad = [a for a in axs if a not in ALLOWED]
        if bad:
            print(f"ERROR: Disallowed axioms recorded on {thm}: {bad}", file=sys.stderr)
            return 1

    live_txt = None
    if len(sys.argv) >= 2:
        live_txt = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
    elif shutil.which("lake") and ROOT.joinpath(".lake", "build", "lib", "lean", "FrontierCrowns.olean").exists():
        res = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            print(f"ERROR: live VerifyAxioms.lean failed:\n{res.stderr}", file=sys.stderr)
            return 1
        live_txt = res.stdout

    if live_txt is not None:
        live = parse_axioms(live_txt)
        if len(live) < 47:
            print(f"ERROR: Expected at least 47 live audited theorems, parsed {len(live)}!", file=sys.stderr)
            return 1
        for thm, axs in live.items():
            bad = [a for a in axs if a not in ALLOWED]
            if bad:
                print(f"ERROR: Disallowed axioms on {thm}: {bad}", file=sys.stderr)
                return 1
        if recorded != live:
            print("ERROR: README AXIOMS_VERBATIM block drifted from live VerifyAxioms.lean!", file=sys.stderr)
            print("Missing in README:", set(live) - set(recorded), file=sys.stderr)
            print("Extra in README:", set(recorded) - set(live), file=sys.stderr)
            for k in set(live) & set(recorded):
                if live[k] != recorded[k]:
                    print(f"Diff on {k}: live={live[k]} vs readme={recorded[k]}", file=sys.stderr)
            return 1
        print(f"OK: {len(live)} live audited theorems match README verbatim; all axioms ⊆ {sorted(ALLOWED)}.")
    else:
        print(f"OK: {len(recorded)} recorded README theorems verified; all axioms ⊆ {sorted(ALLOWED)}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
