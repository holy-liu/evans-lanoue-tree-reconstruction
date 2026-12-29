"""Rebuild every proof in dependency order and replay each module with LeanChecker.

Run with 'lake env python verify_lean.py'. A --build directory must be empty
on the first run. --resume checks source and report hashes of completed modules.
No Lean modules from this project are imported from the source directory.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time
from assemble import ROOT, module_order

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
VERSION = "4.33.1"
REV = "0df444a360eaa60ab8c11dca51a86af692955474"
MAIN = "OMA.S_evans_lanoue_tree_from_random_subtree_lengths.main"

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def record_report(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")

def verify_logs(src, log):
    out = log.read_text(encoding="utf-8-sig")
    expected = re.findall(r"^#print axioms (\S+)", src, re.M)
    received = re.findall(r"^'(\S+)' (?:depends on axioms|does not depend on any axioms)",out,re.M)
    if not expected or received!=expected:
        raise RuntimeError("Axiom report names differ in "+str(log))
    for deps in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",out):
        unexpected = set(re.split(r",\s*",deps.strip())) - ALLOWED
        if unexpected:
            raise RuntimeError("Unexpected axioms "+str(unexpected))
    return len(expected), out.count("warning:")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build",type=Path,default=ROOT/".checked")
    parser.add_argument("--resume",action="store_true")
    parser.add_argument("--standalone",action="store_true")
    parser.add_argument("--roots",nargs="+",default=["EvansLanoue","RealSplits","FeasibleKernel","GraphClasses","SignedKernel","PrimeArms","Quartets","AllMixtures","TVGap","ArmProducts","CenterSpan","FlagChange","FlagFormula"])
    opt = parser.parse_args()
    build=opt.build.resolve()
    build.mkdir(parents=True,exist_ok=True)
    if not opt.resume and any(build.iterdir()):
        raise SystemExit("Use an empty build directory or --resume.")
    env = dict(os.environ)
    deps = [str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep)
            if p and Path(p).resolve() not in (ROOT,build,ROOT/"standalone",ROOT/".lake"/"build"/"lib"/"lean")]
    env["LEAN_PATH"] = os.pathsep.join([str(build),*deps])
    env["LEAN_NUM_THREADS"] = "2"
    lean = subprocess.check_output(["lean","--version"],env=env,encoding="utf-8").strip()
    if "version "+VERSION not in lean:
        raise RuntimeError(lean)
    print(lean,flush=True)
    sources = module_order(*opt.roots) if not opt.standalone else [
        ("EvansLanoue",(ROOT/"standalone"/"EvansLanoue.lean").read_text(encoding="utf-8-sig"))]
    if not any(MAIN in s for _,s in sources):
        raise RuntimeError("Missing main target")
    report = {"lean":lean, "mathlib_target":REV, "allowed_axioms":sorted(ALLOWED),
              "method":"lean -j 2 -o; #print axioms; Lean.LeanChecker replayFromImports",
              "standalone":opt.standalone, "modules":[]}
    manifest = build/"verification.json"
    old = json.loads(manifest.read_text(encoding="utf-8")) if opt.resume and manifest.exists() else None
    if old and (old["lean"]!=lean or old["standalone"]!=opt.standalone):
        raise RuntimeError("Incompatible previous run")
    def run(args,path,inp=None):
        with path.open("wb") as f:
            p = subprocess.run(["lean","-j","2",*args],env=env,cwd=build,
                input=(inp.encode() if inp is not None else None),stdout=f,stderr=subprocess.STDOUT)
        if p.returncode!=0:
            print(path.read_text(encoding="utf-8",errors="replace")[:4000],flush=True)
            p.check_returncode()
    for i,(k,s) in enumerate(sources):
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*",k):
            raise RuntimeError("Bad module name "+k)
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|trustCompiler|sorryAx)\b",s):
            raise RuntimeError("Unexpected proof marker in "+k)
        print(f"[{i+1}/{len(sources)}] {k}",flush=True)
        src,olean,log,replay=[build/(k+ext) for ext in (".lean",".olean",".log",".replay")]
        checksum=sha256(s.encode()).hexdigest()
        if old and i<len(old["modules"]):
            m = old["modules"][i]
            if (m["name"]!=k or m["sha256"]!=checksum or digest(src)!=checksum
              or digest(olean)!=m["olean"] or digest(log)!=m["log"] or digest(replay)!=m["replay"]):
                raise RuntimeError("Changed input or output: "+k+". Use a new directory.")
            verify_logs(s,log)
            report["modules"].append(m)
            continue
        src.write_bytes(s.encode())
        start=time.monotonic()
        run(["-o",olean.name,src.name],log)
        checks,warn=verify_logs(s,log)
        print(f"  {checks} axiom reports, {warn} warnings. Replaying...",flush=True)
        mid=time.monotonic()
        program = f"""import LeanChecker
open Lean
#eval (do
  replayFromImports `{k}
  IO.println "Replayed {k}" : IO Unit)
"""
        run(["--stdin"],replay,program)
        if "Replayed "+k not in replay.read_text(encoding="utf-8").splitlines():
            raise RuntimeError("Missing replay completion: "+k)
        report["modules"].append({"name":k,"sha256":checksum,"axiom_reports":checks,
            "warnings":warn,"olean":digest(olean),"log":digest(log),"replay":digest(replay),
            "compile_seconds":round(mid-start,2),"replay_seconds":round(time.monotonic()-mid,2)})
        record_report(manifest,report)
    report.update({"complete":True,"total_modules":len(sources),
                   "total_axiom_reports":sum(m["axiom_reports"] for m in report["modules"]),
                   "warnings":sum(m["warnings"] for m in report["modules"])})
    record_report(manifest,report)
    print("Finished all compilations, axiom checks and replays.",flush=True)

if __name__=="__main__":
    main()

