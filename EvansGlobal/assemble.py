"""Assemble an independent file which needs only Mathlib and no project modules."""
from pathlib import Path
import re
from hashlib import sha256

ROOT = Path(__file__).resolve().parent
MAIN = "EvansLanoue"
OMA = "S_evans_lanoue_tree_from_random_subtree_lengths"
PID = "evans-lanoue-tree-from-random-subtree-lengths"

def module_order(*entries):
    seen = set()
    order = []
    def visit(k):
        if k in seen:
            return
        seen.add(k)
        text = (ROOT/(k+".lean")).read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import (\S+)[ \t]*$", text, re.M):
            if dep.split(".")[0] not in {"Mathlib", "Init", "Lean", "Std", "Batteries"}:
                visit(dep)
        order.append((k,text))
    for k in entries:
        visit(k)
    return order

def block(name, s):
    s = re.sub(r'(?m)^(?:import |#print axioms ).*\n?', '', s)
    # Mathlib imports extra notation, e.g. the single token ≤m for matroids.
    s = re.sub(r'([≤<])(?=\w)', r'\1 ', s)
    if 'set_option synthInstance.maxSize 512' in s:
        s = s.replace('set_option synthInstance.maxSize 512\n','')
        s = re.sub(r'(?m)^(?=(?:theorem|def|lemma|abbrev) )',
                   'set_option synthInstance.maxSize 512 in\n',s)
    if name == MAIN:
        return s.strip()
    return f'-- {name}.lean\nsection\n{s.strip()}\nend'

def write(path,text):
    path = ROOT/path
    path.parent.mkdir(exist_ok=True, parents=True)
    data = (text.rstrip()+"\n").encode()
    path.write_bytes(data)
    print(path.relative_to(ROOT), len(data), sha256(data).hexdigest())

def standalone():
    src = module_order(MAIN)
    assert src[-1][0] == MAIN
    header = """import Mathlib

/-!
# Reconstruction of finite trees from the joint law of random subtree lengths
Proof for Evans and Lanoue, Question 1.1. The main theorem and its definitions
appear at the end of the file. All intermediate lemmas are included below.
Formal statement from the OpenMath archive, by @cenyejinxi.
Prepared for Zhipeng Liu with OpenAI Codex.
-/"""
    body = "\n\n".join(block(k,v) for k,v in src)
    write("standalone/EvansLanoue.lean", header+"\n\n"+body+"\n\n#print axioms OMA."+OMA+".main\n")

# An optional second output targets the exact archive statement. It imports
# the statement as a type and contains no use of its proof.
def stripped(s):
    s = re.sub(r"(?s)/-.*?-/","",s)
    s = re.sub(r"(?m)--[^\n]*","",s)
    return "\n".join(t.rstrip() for t in s.splitlines() if t.strip())

def compact_blocks(modules):
    """Share repeated scopes and omit auxiliary results not used by main."""
    from collections import Counter
    blocks = [(k,stripped(block(k,s))) for k,s in modules]
    counts = Counter(re.findall(r"\w+'*", "\n".join(s for _,s in blocks)))
    def drop(m):
        name=m[1]
        if name not in ("reconstruction",) and counts[name.split(".")[-1]]==1:
            return ""
        return m[0]
    parts = []
    for k,s in blocks:
        s=re.sub(r"(?ms)^(?:omit [^\n]+ in\n)?theorem (\S+).*?(?=\n\S|\Z)",drop,s)
        s=stripped(s)
        sep=re.search(r"(?m)^(?:@|theorem |def |abbrev |noncomputable def |instance |set_option |omit |structure |lemma )",s)
        end=re.search(r"(?s)((?:\nend(?: [\w.]+)?)+)$",s)
        if sep is None or end is None or end[0]!="\nend\nend Splits\nend":
            parts.append((k,[],s))
            continue
        header=re.split(r"\n(?=\S)",s[:sep.start()].rstrip())
        if "noncomputable section" not in header or "namespace Splits" not in header:
            parts.append((k,[],s))
            continue
        parts.append((k,header, s[sep.start():end.start()]))
    def groups(items, depth=0):
        i=0
        while i<len(items):
            k,h,s=items[i]
            if depth==len(h):
                if depth:
                    yield "section"
                yield "-- "+k+"\n"+s
                if depth:
                    yield "end"
                i+=1
                continue
            j=i+1
            while j<len(items) and items[j][1][depth:depth+1]==[h[depth]]:
                j+=1
            e=depth+1
            while e<len(h) and all(t[1][e:e+1]==[h[e]] for t in items[i+1:j]):
                e+=1
            if depth==0 and e<4:
                yield "-- "+k+"\n"+"\n".join(h[depth:]+[s,"end\nend Splits\nend"])
                i+=1
                continue
            if depth:
                yield "section"
            yield "\n".join(h[depth:e])
            yield from groups(items[i:j],e)
            yield "end" if depth else "end\nend Splits\nend"
            i=j
    return "\n".join(groups(parts))

def archive():
    modules=module_order(MAIN)
    helpers=compact_blocks(modules[:-1])
    top=f"""import OMAStatements.{OMA}
-- Problem: Does the law of random spanning-subtree lengths determine a tree with edge lengths?
-- Upstream: statements/{PID}.lean (declaration OMA.{OMA}.main)
-- Credit: @holy-liu
-- Proof developed with OpenAI Codex. The statement is by @cenyejinxi.
-- This is an alternative proof. The earlier accepted solution was contributed
-- by @yuka30240. Both approaches use rooted polynomials and centroid splits.
-- Credit: @yuka30240
-- Source: https://lefttosolve.com/r/170798
-- The following credits are retained from the previous version. The public
-- notes on side selection and the rooted polynomial also informed this proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/evans-lanoue-tree-from-random-subtree-lengths.R1.lean
-- Credit: @JasonZhu314
-- Source: F. Lin, https://arxiv.org/pdf/2612.02091, Lemma 2.2 and Appendix E.
"""
    proof=modules[-1][1].split("theorem main :",1)[1].split(":= by",1)[1].split("\nend OMA.",1)[0]
    ending=f"\ntheorem OMA.solution : type_of% @OMA.{OMA}.main := by"+proof
    write("proofs/"+PID+".lean",top+helpers+"\n"+ending)

if __name__ == "__main__":
    standalone()
    archive()

