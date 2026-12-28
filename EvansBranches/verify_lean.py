"""Recompile and replay local modules in a prepared Lean environment."""
import os
from pathlib import Path
import re
import subprocess
import sys

base=Path(__file__).resolve().parent
os.chdir(base)
os.environ['LEAN_PATH']=os.pathsep.join([str(base)]+([os.environ['LEAN_PATH']] if os.environ.get('LEAN_PATH') else []))
os.environ['LEAN_NUM_THREADS']='2'
counts={'Window':6,'LeafFiber':5,'Spine':5,'Resonance':6,'Peeling':4,'Aggregate':5,'Symmetry':2}
for name in sys.argv[1:] or counts:
    if name not in counts:
        raise SystemExit('Unknown local module '+name)
    print('Checking',name,flush=True)
    result=subprocess.run(['lean','-j','2','-o',name+'.olean',name+'.lean'],
                          capture_output=True,encoding='utf-8')
    print(result.stdout,flush=True)
    if result.stderr:
        print(result.stderr,file=sys.stderr)
    result.check_returncode()
    reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',result.stdout)
    if len(reports)!=counts[name]:
        raise SystemExit('Unexpected number of axiom reports in '+name)
    for report in reports:
        if set(report.split(', '))-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Unexpected axiom in '+name)
    subprocess.run(['leanchecker','--verbose',name],check=True)
print('Selected local declarations checked and replayed.')
