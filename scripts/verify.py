"""Build and audit this checkout with the pinned Lean toolchain on PATH.

Run after lake exe cache get on a fresh checkout. No Python dependencies.
"""
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / "logs"
LOGS.mkdir(exist_ok=True)
os.chdir(ROOT)
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "2")
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")


def run(log, *args):
    print("$", *args, file=log, flush=True)
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            encoding="utf-8", errors="replace", env=env)
    print(result.stdout.rstrip(), file=log)
    print("Exit code", result.returncode, file=log, flush=True)
    print("$", *args, "\n", result.stdout.rstrip(), flush=True)
    result.check_returncode()
    return result.stdout


def start(path):
    log = (LOGS / path).open("w", encoding="utf-8", newline="\n")
    print(datetime.now(timezone.utc).isoformat(), file=log)
    print("LEAN_NUM_THREADS=" + env["LEAN_NUM_THREADS"], file=log)
    return log


def check():
    sources = [Path("SymmetricFour.lean"), Path("Audit.lean"),
               *sorted(Path("SymmetricFour").glob("*.lean"))]
    forbidden = re.compile(r"\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*axiom\s+", re.M)
    with start("build.log") as log:
        lean = run(log, "lean", "--version")
        if "version 4.33.1," not in lean:
            raise RuntimeError("the project requires Lean 4.33.1")
        run(log, "lake", "--version")
        pin = next(p["rev"] for p in json.loads(Path("lake-manifest.json").read_text(
            encoding="utf-8"))["packages"] if p["name"] == "mathlib")
        if pin != "0df444a360eaa60ab8c11dca51a86af692955474":
            raise RuntimeError("unexpected mathlib pin")
        if run(log, "git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD").strip() != pin:
            raise RuntimeError("mathlib checkout differs from manifest")
        for path in sources:
            if forbidden.search(path.read_text(encoding="utf-8")):
                raise RuntimeError("review forbidden token in " + str(path))
            print(sha256(path.read_bytes()).hexdigest(), path.as_posix(), file=log)
        run(log, "lake", "build")
    with start("axioms.log") as log:
        out = run(log, "lake", "env", "lean", "Audit.lean")
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out)
        names = {name for name, _ in reports}
        for name in ("SymmetricFour.symmetric_four", "SymmetricFour.complementary_four",
                     "expanded_statement", "M4C.gly_positivity", "SymmetricFour.Window.hall"):
            if name not in names:
                raise RuntimeError("missing axiom audit for " + name)
        for name, axioms in reports:
            deps = {a.strip() for a in axioms.split(",") if a.strip()}
            if deps - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError("unexpected dependency for " + name)
        print("All", len(reports), "reported dependency lists passed.", file=log)
    with start("kernel.log") as log:
        out = run(log, "lake", "env", "leanchecker", "--verbose", "SymmetricFour")
        replayed = set(re.findall(r"^replaying (\S+)", out, re.M))
        for path in sources:
            if path.name != "Audit.lean" and ".".join(path.with_suffix("").parts) not in replayed:
                raise RuntimeError("missing module in kernel replay " + str(path))
    print("Build, expanded statement, axiom audit and project kernel replay passed.")


if __name__ == "__main__":
    check()

