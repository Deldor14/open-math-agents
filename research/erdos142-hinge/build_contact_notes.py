"""Compile the contact note and its imports from source inside a Mathlib lake env."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parity", type=Path, help="published research/erdos142-parity directory")
    parser.add_argument("doubling", type=Path, help="published DoublingGrowth.lean")
    parser.add_argument("modules", nargs="*", default=["RothContactEndpoint"])
    args = parser.parse_args()
    roots = [Path(__file__).resolve().parent, args.parity.resolve() / "subgolden",
             args.parity.resolve() / "effective-growth", args.doubling.resolve().parent]
    done = set()
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        lean_paths = [str(directory)] + [str(Path(p).resolve()) for p in
                    os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(lean_paths))
        def build(name):
            if name in done or name == "Mathlib" or name.startswith("Mathlib."):
                return
            source = next((root / (name + ".lean") for root in roots
                           if (root / (name + ".lean")).is_file()), None)
            if source is None:
                raise FileNotFoundError("Missing Lean source for " + name)
            for line in source.read_text().splitlines():
                if line.startswith("import "):
                    for dependency in line.split("--", 1)[0].split()[1:]:
                        build(dependency)
            shutil.copyfile(source, directory / source.name)
            print("Checking", name, flush=True)
            subprocess.run(["lean", "-o", name + ".olean", source.name],
                           cwd=directory, env=env, check=True)
            done.add(name)
        for module in args.modules:
            build(module)


if __name__ == "__main__":
    main()
