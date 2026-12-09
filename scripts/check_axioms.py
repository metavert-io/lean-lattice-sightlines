#!/usr/bin/env python3
"""Print the axioms of the headline theorems and fail on anything nonstandard.

Run from the repository root after `lake build`:

    python3 scripts/check_axioms.py              # all targets below
    python3 scripts/check_axioms.py ThreeGap     # only targets whose module contains this text

For each target the script writes a small Lean file that imports the module and asks
`#print axioms`. It runs that file with `lake env lean` and accepts only the axioms propext,
Classical.choice and Quot.sound. `sorryAx`, a new `axiom` or `Lean.ofReduceBool` (native_decide)
would show up in the list and fail the check.
"""
import os
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (module, theorem)
TARGETS = [
    ("LatticeSightlines.Visibility", "Visibility.polya_point"),
    ("LatticeSightlines.Visibility", "Visibility.arc_hits"),
    ("LatticeSightlines.Visibility", "Visibility.visible_norm_le"),
    ("LatticeSightlines.Visibility", "Visibility.B_le"),
    ("LatticeSightlines.Visibility", "Visibility.final"),
    ("LatticeSightlines.LatticeSight", "LatticeSight.piece"),
    ("LatticeSightlines.LatticeSight", "LatticeSight.escape_of_ne"),
    ("LatticeSightlines.LatticeSight", "LatticeSight.octant_le"),
    ("LatticeSightlines.LatticeSight", "LatticeSight.coverOK_sound"),
    ("LatticeSightlines.LatticeSight", "LatticeSight.slopesBlocked_of_coverOK"),
    ("LatticeSightlines.LatticeSight", "LatticeSight.gauss_blocked_101"),
    ("LatticeSightlines.LatticeSight", "LatticeSight.gauss_escape_third"),
    ("LatticeSightlines.ThreeGap", "ThreeGap.returnTime_mem"),
    ("LatticeSightlines.ThreeGap", "ThreeGap.spacing_mem"),
    ("LatticeSightlines.ThreeGap", "ThreeGap.spacings_encard_le"),
    ("LatticeSightlines.ThreeGap", "ThreeGap.variance_le"),
    ("LatticeSightlines.ThreeGap", "ThreeGap.tendsto_cnt"),
    ("LatticeSightlines.ThreeGap", "ThreeGap.ret_spec"),
]


def check(module, theorem):
    marker = "AXIOM_REPORT_" + module.replace(".", "_")
    lines = [f"import {module}", "", f'#print "{marker}"', f"#print axioms {theorem}", ""]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write("\n".join(lines))
        path = f.name
    try:
        run = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True, cwd=ROOT)
    finally:
        os.unlink(path)
    log = run.stdout + run.stderr
    if run.returncode != 0 or re.search(r":\d+:\d+: error", log):
        return False, "does not compile:\n" + log[-3000:]
    cut = log.rfind(marker)
    if cut < 0:
        return False, "no axiom report:\n" + log[-3000:]
    log = log[cut + len(marker):]
    name = re.escape("'" + theorem + "'")
    if re.search(name + r" does not depend on any axioms", log):
        return True, "no axioms"
    m = re.search(name + r" depends on axioms: \[(.*?)\]", log, re.S)
    if not m:
        return False, "no axiom report:\n" + log[-3000:]
    axioms = [a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()]
    bad = sorted(set(axioms) - ALLOWED)
    text = "[" + ", ".join(axioms) + "]"
    return (not bad), (text if not bad else text + "  NOT ALLOWED: " + ", ".join(bad))


def main():
    only = sys.argv[1:]
    targets = [t for t in TARGETS if not only or any(o in t[0] for o in only)]
    if not targets:
        print("no target matches", only)
        return 2
    failed = 0
    for module, theorem in targets:
        ok, detail = check(module, theorem)
        print(f"{'ok  ' if ok else 'FAIL'} {module:32} {theorem:42} {detail}", flush=True)
        failed += not ok
    print(f"\n{len(targets) - failed} of {len(targets)} targets use only propext, Classical.choice, Quot.sound.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
