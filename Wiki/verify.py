"""Check both Wiki contributions under the pinned Lake environment."""
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
os.chdir(root)
os.environ["LEAN_PATH"] = os.pathsep.join([str(root), os.environ.get("LEAN_PATH", "")])
os.environ["LEAN_NUM_THREADS"] = "2"
for name, count in (("EvansBranches", 37), ("EvansMixed", 20)):
    subprocess.run(["lean", "-j", "2", "-o", name + ".olean", name + ".lean"], check=True)
    subprocess.run(["leanchecker", "--verbose", name], check=True)
    result = subprocess.run(["lean", "-j", "2", "Audit" + name + ".lean"],
                            check=True, capture_output=True, encoding="utf-8")
    reports = [line for line in result.stdout.splitlines() if line.startswith("'")]
    saved = Path(name + ".log").read_text(encoding="utf-8").splitlines()
    if reports != saved or len(reports) != count:
        raise SystemExit("Axiom reports differ from the saved audit for " + name)
    for line in reports:
        match = re.fullmatch(r"'\S+' depends on axioms: \[(.+)\]", line)
        if not match and line.endswith("does not depend on any axioms"):
            continue
        if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axiom report " + line)
    print(name, count, "theorems checked and replayed", flush=True)
