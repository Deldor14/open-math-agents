"""Reproduce the supplemental guard from source in a temporary build directory."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile

if len(sys.argv) != 3:
    raise SystemExit("Usage: python3 verify.py OPEN_MATH_AGENTS FORMAL_CONJECTURES")
oma, fc = [Path(p).resolve(strict=True) for p in sys.argv[1:]]
source = Path(__file__).resolve().parent
def run(*args, cwd=fc, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()
def blob(path):
    return run("git", "hash-object", str(path))
expected = json.loads((oma / "data/catalog.json").read_text())["meta"]["upstreamCommit"]
assert run("git", "rev-parse", "HEAD") == expected
guard = oma / "tools/oma_guard.lean"
statement = oma / "statements/arxiv-2211.14909.lean"
assert blob(guard) == "b706f59bb5a3532a0bbff16dc0ca4003d4095aa2"
assert blob(statement) == "a32d30a41fd7af9f709db190d3d868316fe3b042"
lean = run("lake", "env", "which", "lean")
assert "version 4.33.1," in run(lean, "--version")
paths = run("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
with tempfile.TemporaryDirectory(prefix="polyomino-growth-") as tmp:
    build = Path(tmp)
    (build / "OMAStatements").mkdir()
    shutil.copyfile(statement, build / "OMAStatements/S_arxiv_2211_14909.lean")
    shutil.copyfile(guard, build / "Guard.lean")
    modules = ["Erase", "Layers", "Stack", "StackCount", "TwoExtensions", "BoundaryWeights", "Hooks",
               "PolyStatement", "PolyResult", "PolyAudit"]
    for mod in modules:
        shutil.copyfile(source / (mod + ".lean"), build / (mod + ".lean"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build)] + [str((fc / p).resolve()) for p in paths if p]))
    for mod in ["OMAStatements/S_arxiv_2211_14909", "Guard"] + modules:
        result = run(lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                     "-o", mod + ".olean", mod + ".lean", cwd=build, env=env)
        if mod == "PolyAudit":
            print(result)
            assert "OMA guard: ok" in result and "sorryAx" not in result
        print("Checked", mod, flush=True)
