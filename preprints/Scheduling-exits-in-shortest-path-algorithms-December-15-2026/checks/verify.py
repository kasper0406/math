"""Compile the ten local modules in isolation, audit axioms and replay the proof."""
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

paper = Path(__file__).resolve().parents[1]
src = paper / "lean"
project = paper.parents[1] / "lean"
names = ["CycleBase", "CycleSchedule", "RegionBase", "RegionKey", "RegionStep",
         "RegionTrace", "RegionLive", "Trace", "Transfer", "VisitWords"]


def run(cmd, env):
    proc = sp.run(cmd, cwd=project, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    if proc.returncode:
        print(proc.stdout)
        proc.check_returncode()
    return proc.stdout.strip()


def verify():
    env = os.environ.copy()
    env["LEAN_PATH"] = run(["lake", "env", "printenv", "LEAN_PATH"], env)
    with tempfile.TemporaryDirectory() as work:
        env["LEAN_PATH"] = work + os.pathsep + env["LEAN_PATH"]
        seen = set()
        for name in names:
            source = src / (name + ".lean")
            log = run(["lean", "-j3", "--root=" + str(src),
                       "-o", str(Path(work)/(name + ".olean")), str(source)], env)
            rows = log.splitlines()
            if not rows or len(rows) != source.read_text().count("#print axioms "):
                raise ValueError(log)
            for row in rows:
                plain = re.fullmatch(r"'([^']+)' does not depend on any axioms", row)
                if plain:
                    seen.add(plain[1])
                    continue
                m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.+)\]", row)
                if not m or not set(m[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
                    raise ValueError(row)
                seen.add(m[1])
            print(name, len(rows), "axiom reports", flush=True)
        if (not {"CycleSSSP.combine", "CycleSSSP.shift_bound", "CycleSSSP.Region.witness",
                 "CycleSSSP.Region.key", "CycleSSSP.Region.update", "CycleSSSP.Region.separated",
                 "CycleSSSP.Region.final_result", "CycleSSSP.Region.distinct", "CycleSSSP.Region.trim",
                 "OrderedBuckets.Split.Region.lower"} <= seen
                or len(seen) != 46):
            raise ValueError(seen)
        for group in (names[:3], names[3:6], names[6:8], names[8:]):
            log = run(["leanchecker", "-v", *group], env)
            if sorted(log.splitlines()) != sorted("replaying " + name for name in group):
                raise ValueError(log)
        print("Replayed all ten modules. Verified 46 axiom reports.")


if __name__ == "__main__":
    verify()
