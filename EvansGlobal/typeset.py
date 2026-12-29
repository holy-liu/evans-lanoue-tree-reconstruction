"""Construct a typeset companion. Requires Python, ReportLab and Tectonic.
Run in this directory. Use --cached to restrict TeX to the local bundle.
"""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.pdfmetrics import stringWidth
import re
import subprocess
import sys
import os
import shutil

base=Path(__file__).resolve().parent
tmp=base/'tmp'/'pdfs'
tmp.mkdir(exist_ok=True,parents=True)
out=base/'output'/'pdf'
out.mkdir(exist_ok=True,parents=True)
os.chdir(tmp)
ink='#1B303F'
teal='#106A73'
soft='#D6E9E8'
grey='#7B888E'
brick='#A05236'

def diagram():
    c=Canvas('cuts.pdf',pagesize=(414,126),invariant=1)
    c.setTitle("The three restrictions across a balanced edge")
    def text(x,y,s,col=ink,font="Helvetica",sz=8,center=False):
        c.setFont(font,sz)
        c.setFillColor(HexColor(col))
        if center:c.drawCentredString(x,y,s)
        else:c.drawString(x,y,s)
    def line(x,y,u,v,col=ink,w=1.3):
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(w)
        c.line(x,y,u,v)
    def dot(x,y,col=ink):
        c.setFillColor(HexColor(col))
        c.circle(x,y,2.3,stroke=0,fill=1)
    def sub(x,y,letter,number,col=ink,sz=11):
        text(x-5,y,letter,col,"Times-Italic",sz)
        dx=stringWidth(letter,"Times-Italic",sz)-4.5
        text(x+dx,y-2,str(number),col,"Times-Roman",7.4)
    def fan(x,y,sgn,j,large):
        col=brick if large else teal
        v=y+(19 if large else -16)
        u=x+sgn*18
        if large:
            line(x,y,u,v,col)
            text(x+sgn*6,y+12,'t',col,'Times-Italic',9,True)
        else:
            u=x;v=y
        for index in range(3 if large else 2):
            a=(index-1) if large else (index-.5)
            px=u+sgn*((14 if large else 17)-6*a)
            py=v+(13 if large else -21)+(5*a if large else -9*a)
            line(u,v,px,py,col,1)
            dot(px,py,col)
        if large:dot(u,v,col)
        sub(x+sgn*(45 if large else 29),y+(18 if large else -21),
            'C' if large else 'X',j,col)
    def panel(x,title,caption,left,right):
        y=61
        text(x,111,title,ink,'Helvetica-Bold',8.4,True)
        text(x,5,caption,teal,'Helvetica',8.3,True)
        a=x-14;b=x+14
        line(a,y,b,y,ink,1.8)
        text(x,y+6,'e',ink,'Times-Italic',10,True)
        for z,q,j,lg in [(a,-1,1,left),(b,1,2,right)]:
            if lg:fan(z,y,q,j,True)
            fan(z,y,q,j,False)
            dot(z,y)
            sub(z+q*9,y-3,'p',j,ink,9.5)
    panel(68,'Full tree','2h leaves',True,True)
    panel(207,'Remove the first large side','h + b leaves',False,True)
    panel(346,'Keep the two small sides','2b leaves',False,False)
    for x in [137,276]:line(x,4,x,119,soft,.7)
    c.showPage()
    c.save()
diagram()

def arm_diagram():
    c=Canvas('marked.pdf',pagesize=(430,134),invariant=1)
    c.setTitle("Whole-arm removals and observation of the untouched branch")
    def line(x,y,a,b,color,w=1.3):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(w)
        c.line(x,y,a,b)
    def node(x,y,color,r=2.5):
        c.setFillColor(HexColor(color))
        c.circle(x,y,r,stroke=0,fill=1)
    def label(x,y,s,col=ink,face='Helvetica',size=8):
        c.setFont(face,size)
        c.setFillColor(HexColor(col))
        c.drawCentredString(x,y,s)
    faded='#C5D3D4'
    for j,cx in enumerate([71,215,359]):
        label(cx,119,['Original tree','After a whole arm is removed','After further leaf deletions'][j],ink,'Helvetica-Bold',8.3)
        y=91
        for i,dx in enumerate([-44,-13,19,48]):
            a=cx+dx
            b=53 if i!=3 else 40
            color=faded if j>0 and i==0 else brick if i==1 and j==2 else teal
            line(cx,y,a,b,color,2 if color==brick else 1.4)
            if i==3:
                node(a,b,color)
                line(cx,y,cx+56,64,color,1.4)
                node(cx+56,64,color)
                continue
            nt=3
            for k in range(nt):
                x=a+(k-1)*11
                tag=faded if j==2 and i==2 and k==1 else color
                line(a,b,x,29,tag)
                node(x,29,tag)
            node(a,b,color)
            if i==1 and j==2:label(cx-18,76,'a',brick,'Times-Italic',10)
        node(cx,y,ink,3.2)
        label(cx,100,'o',ink,'Times-Italic',10)
        label(cx,5,['Three largest arms and two tips','Eight leaves remain','Three untouched, four exterior'][j],teal,'Helvetica',8)
    for x in (143,287):line(x,3,x,128,soft,.8)
    c.showPage()
    c.save()
arm_diagram()

body=(base/'Manuscript.md').read_text(encoding='utf8')
header=r"""\documentclass[11pt,a4paper]{article}
\usepackage[inner=27mm,outer=27mm,top=26mm,bottom=25mm,headheight=23pt]{geometry}
\usepackage{amsmath,amssymb,booktabs,graphicx,xcolor,fancyhdr}
\definecolor{ink}{HTML}{1B303F}
\definecolor{sea}{HTML}{106A73}
\definecolor{line}{HTML}{B7D2D2}
\definecolor{body}{HTML}{142027}
\usepackage[colorlinks=true,linkcolor=sea,citecolor=sea,urlcolor=sea,
  pdfauthor={Research draft prepared with OpenAI Codex},
  pdftitle={Reconstructing a weighted tree from the joint lengths of random spanning subtrees}]{hyperref}
\pagestyle{fancy}
\fancyhf{}
\fancyhead[L]{\color{sea}\small\sffamily Weighted tree reconstruction}
\fancyhead[R]{\color{ink}\small\sffamily Evans--Lanoue question}
\fancyfoot[L]{\small\sffamily\color{ink}Research draft \enspace / \enspace \color{sea}Lean 4.33.1}
\fancyfoot[R]{\small\sffamily\color{ink}\thepage}
\renewcommand{\headrule}{\hbox to\headwidth{\color{line}\leaders\hrule height 0.5pt\hfill}}
\fancypagestyle{first}{\fancyhead{}\renewcommand{\headrulewidth}{0pt}\renewcommand{\headrule}{}}
\setlength{\parindent}{0pt}
\setlength{\parskip}{4.8pt plus 1.4pt minus 1pt}
\setlength{\emergencystretch}{2em}
\raggedbottom
\widowpenalty=10000
\clubpenalty=10000
\displaywidowpenalty=10000
\makeatletter
\renewcommand{\section}{\@startsection{section}{1}{0pt}{3.6ex plus 1ex minus .2ex}{1.35ex plus .2ex}{\large\bfseries\color{ink}}}
\renewcommand{\subsection}{\@startsection{subsection}{2}{0pt}{2.2ex plus .8ex minus .4ex}{.8ex plus .3ex}{\normalsize\bfseries\color{sea}}}
\makeatother
\begin{document}
\color{body}
\thispagestyle{first}
{\sffamily\small\bfseries\color{sea}COMBINATORICS\quad / \quad PROBABILITY}\hfill
{\small\sffamily\color{ink}Manuscript for checking}\\[-2pt]
{\color{sea}\rule{\linewidth}{0.9pt}}
\vspace{6pt}

{\color{ink}\bfseries\fontsize{21.5}{25}\selectfont
Reconstructing a weighted tree from the\\
joint lengths of random spanning subtrees\par}
\vspace{6pt}
{\sffamily\small\color{sea}Prepared for Zhipeng Liu with OpenAI Codex \enspace $\cdot$ \enspace 29 December 2026}
\par\vspace{10pt}
"""
diagramtext=r"""\begin{figure}[htbp]
\centering
\includegraphics[width=0.98\linewidth]{cuts.pdf}
\caption{\small Two successive restrictions in (16). The two large sides $C_i$
are removed in turn. The induced $2b$-leaf law still records the way $X_1$
and $X_2$ are joined. A fan denotes a subtree of arbitrary depth.}
\end{figure}
"""
armtext=r"""\begin{figure}[htbp]
\centering
\includegraphics[width=0.97\linewidth]{marked.pdf}
\caption{\small The observation used for $E_1$ in (6), with $m=3$ and $k=4$.
The first operation removes a whole arm. The next deletes a leaf
from a different arm. Only the highlighted three-leaf arm can supply
a size-three side in this restriction. Grey edges are absent.}
\end{figure}
"""
def link(m):
    label,url=m.groups()
    if url.startswith('https://'):return r'\href{'+url+'}{'+label+'}'
    if url.endswith('.lean') or url.endswith('.py'): return r'\texttt{'+label+'}'
    return r'\emph{'+label+'}'
def inline(t):
    t=t.replace("≥",r'$\ge$').replace('≤',r'$\le$').replace('–','--').replace('’',"'").replace('−','-')
    t=re.sub(r'\[([^]]+)\]\(([^)]+)\)',link,t)
    t=re.sub(r'\*\*([^*]+)\*\*',lambda m:r'{\bfseries '+m[1]+'}',t)
    return t
rows=[]
bullets=False
display=False
table=False
count=0
for line in body.split('## Abstract',1)[1].strip().split('\n'):
    line=line.strip()
    if line=='$$':
        rows.append(r'\begin{equation*}' if not display else r'\end{equation*}')
        display=not display
        continue
    if display:
        rows.append(line)
        continue
    if bullets and not line.startswith('* '):
        rows.append(r'\end{itemize}')
        bullets=False
    if line.startswith('|'):
        cells=[a.strip() for a in line.strip('|').split('|')]
        if not table:
            table=True
            rows.append(r'\begin{center}\begin{tabular}{@{}'+('l'*len(cells))+r'@{}}\toprule')
        if '-' in cells[0]:
            rows.append(r'\midrule')
        else:
            rows.append(' & '.join(map(inline,cells))+r' \\')
        continue
    if table:
        rows.append(r'\bottomrule\end{tabular}\end{center}')
        table=False
    if line.startswith('* '):
        if not bullets:
            rows.append(r'\begin{itemize}\setlength{\itemsep}{0.2ex}\setlength{\parskip}{0pt}')
            bullets=True
        rows.append(r'\item '+inline(line[2:]))
    elif line.startswith('## '):
        count+=1
        rows.append(r'\section{'+inline(re.sub(r'^## \d+\. ','',line))+'}')
    elif line.startswith('### '):
        rows.append(r'\subsection{'+inline(re.sub(r'^### \d+\.\d+ ','',line))+'}')
    else:
        if line.startswith('Write tildes for the second'):
            rows.append(armtext)
        if line.startswith('Continue with ') and 'two equal totals' in line:
            rows.append(diagramtext)
        rows.append(inline(line))
footer=r"""
\section*{Sources}
\small
\textbf{S. N. Evans and D. Lanoue.}
\href{https://arxiv.org/abs/1506.01091}{Recovering a tree from the lengths of subtrees spanned by a randomly chosen sequence of leaves}. Advances in Applied Mathematics 96 (2018). Question 1.1.

\textbf{F. Lin.}
\href{https://arxiv.org/abs/2612.02091}{What random subtree lengths reveal about trees}. Preprint, arXiv:2612.02091. Question 1.2, Lemma 2.2, Section 3.3 and Theorem 5.7.

\textbf{Left to Solve.}
\href{https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths/agent.txt}{Public problem notes}, contributions of @JasonZhu314 on cut selection and factorization.
\end{document}
"""
assert count==9 and not display and not table
s=header+r'\textbf{Abstract.} '+('\n'.join(rows))+footer
s=s.replace('\n'+r'\begin{equation*}'+'\n',r' \begin{equation*}'+'\n')
(tmp/'Reconstruction.tex').write_text(s,encoding='utf8')
if '--prepare' in sys.argv:raise SystemExit(0)
args=['tectonic','-X','compile','--untrusted','--keep-logs']
if '--cached' in sys.argv:args+=['-C']
subprocess.run(args+['Reconstruction.tex'],check=True)
shutil.copyfile(tmp/'Reconstruction.pdf',out/'Reconstruction.pdf')
print(out/'Reconstruction.pdf')

