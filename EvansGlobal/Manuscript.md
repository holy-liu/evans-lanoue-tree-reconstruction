# Reconstructing a weighted tree from the joint lengths of random spanning subtrees

**Research draft for Zhipeng Liu** · Developed with OpenAI Codex · 29 December 2026

## Abstract

We prove that a finite tree with positive real edge lengths and no vertices of degree two is determined by the joint law of the lengths spanned by successive leaves in a uniformly random ordering. The key step converts the law into weighted sums of laws on smaller trees. At a centroid vertex we recover a common factor of two rooted polynomials or separate the remaining factors by marking a deepest leaf. At a balanced edge we compare observations made before and after a second cut to identify which rooted parts fit together. We derive a kernel inclusion for feasible branch counts and give a sharp five-leaf example for the failure of separate marginal laws. We give a Lean 4 proof of the graph theorem. [An earlier formal solution by @yuka30240](https://lefttosolve.com/r/170798) was recorded by Left to Solve before this release.

## 1. Statement and ingredients

Let $T$ be a finite tree with $n\ge2$ leaves. Assume strictly positive edge lengths and no vertices of degree two. Write $W(S)$ for the length of the minimal subtree spanning a leaf subset $S$, with value zero at the empty set and at singletons. Let $W_k$ be the span length of the first $k$ leaves of a uniform permutation. Put $L=W_n$ and denote the joint law of $(W_2,\ldots,W_n)$ by $\nu_T$. For a subset $E$ we write $\nu_E$ for the corresponding law using just those leaves in uniform order. It is the law on their minimal subtree with degree-two vertices suppressed by adding lengths. For one leaf it has a single empty record.

**Theorem.** If two trees as above give the same joint law, they are isomorphic by an isomorphism preserving every edge length.

The theorem answers the question of [Evans and Lanoue, Question 1.1](https://arxiv.org/abs/1506.01091), in the form of [Lin, Question 1.2](https://arxiv.org/abs/2612.02091). We use the rooted polynomial of Lin, Lemma 2.2. The single-side selector, the product across a cut and related specialization arguments appear in the [public work notes by @JasonZhu314](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths/agent.txt). The details used below are included. We use strong induction on $n$. The arguments for the two kinds of leaf centroid occupy Sections 2–3 and 4–7 respectively. Induction is used on ordinary trees, with degree-two vertices suppressed. At any specified point we can also use rooted polynomials, retaining an attachment point that becomes degree two after a restriction. All multiplicities count actual branches.

### 1.1 Reduction to integer lengths

For the comparison of two given trees, take both edge lists together as one finite list $x_i>0$. There are positive integers $w_i$ with exactly the same order and ties among **all subset sums**. Here is a proof. Put $x(S)=\sum_{i\in S} x_i$. Choose a positive integer $k$ such that each strictly positive difference $x(S)-x(T)$ exceeds $2/k$. For integers $j\ge1$ the functions
$$
 S\longmapsto\lfloor jk x(S)\rfloor-\sum_{i\in S}\lfloor jk x_i\rfloor
$$
take values between $0$ and $|S|$. Two indices $j<i'$ therefore give the same function. Set $w_i=\lfloor i'k x_i\rfloor-\lfloor jk x_i\rfloor$. Summing over any $S$ gives exactly $\lfloor i'k x(S)\rfloor-\lfloor jk x(S)\rfloor$. This differs from $(i'-j)k x(S)$ by less than one, so order is preserved, and ties are immediate. Singletons compared with the empty set give positivity.

Equal laws remain equal after this simultaneous replacement because each record is a list of subset sums. An isomorphism for the replacement preserves the original lengths by the singleton comparisons. All weighted observations below are made **after** this reduction. In particular $z^d$ can be read as a polynomial monomial for every length $d$ in the argument.

### 1.2 Subset polynomials and rooted uniqueness

Write
$$
 U_E(x,z)=\sum_{S\subseteq E} x^{|S|}z^{W(S)},\qquad
 F_E(x,z)=\sum_{S\subseteq E} x^{|S|}z^{W_o(S)} .
$$
Here $W_o(S)$ is the length of the subtree spanned by $S$ and a given root $o$. The ordinary polynomial $U_E$ is obtained from $\nu_E$ by multiplying the size-$k$ marginal by $\binom{|E|}k$, with the empty and singleton terms understood. The rooted polynomial multiplies over disjoint branches at $o$. A branch on a stem of length $s$ contributes
$$
 1+z^s(F_{\rm child}-1),
$$
where a tip gives $F_{\rm child}=1+x$. Use $Y=1+x$ and $t=z-1$. Both $U_E$ and $F_E$ specialize at $t=0$ to $Y^{|E|}$ and have value one at $Y=1$.

For clarity, every branch polynomial is irreducible in $\mathbb Q[t,Y]$. Its $Y$-degree is the number of leaves. At $t=0$ it is the corresponding power of $Y$, so every coefficient below the leading one is divisible by $t$. At $Y=0$ the child polynomial is zero for a tip, or divisible by $t^2$ at a branching vertex because at least two child factors vanish at $t=0$. Hence the constant coefficient in $Y$ of the branch polynomial has linear term $-st$. The criterion of Eisenstein at $t$ applies, with primitivity following from the value one at $Y=1$. Unique factorization recovers the unordered branches with multiplicities, normalized at $Y=1$. Their linear terms recover the stems, and division recovers their child polynomials. This proves rooted uniqueness recursively. A single initial stem at a marked root is permitted.

If at most $m$ leaves lie in any one branch, a selection of more than $m$ leaves spans the root. Consequently
$$
  \deg_Y(F_E-U_E)\le m,\qquad (F_E-U_E)(1,z)=0
  \quad\text{in the }Y\text{ coordinate}. \tag{1}
$$
Call a polynomial with these two properties short at $m$. The assertion persists under weighted sums. Two rooted products giving the same ordinary polynomial and having a common factor of $Y$-degree at least $m$ with value one at $Y=1$ agree. Their difference is short at $m$ and divisible by this factor, so is zero. We call this the common factor argument.

### 1.3 A linear operation on record laws

Each edge determines two sides, the two leaf sets on deleting the edge. For $1\le j<n$ write
$$
 \mathcal D_j(\nu_T)=\sum_{|C|=j}s_C\nu_C , \tag{2}
$$
where $s_C$ is the cutting edge length. We can perform this operation on the observed law. Keep a test of the entire ordered $j$-prefix record. Include each remaining leaf independently with probability $1-q$ and test the missing length $L-W$ after this addition. Its joint expectation with the prefix test is available by mixing a binomial number of additional positions. For an edge missed by the prefix, the probability of still missing it is $q^a$ where the side away from the prefix has $a$ leaves. An edge already spanned contributes nothing. The coefficient of $q^{n-j}$ selects exactly those prefixes forming one entire side. Multiply by $\binom nj$ to obtain (2).

Both the total before the operation and the total of the selected side may be retained. This gives a linear operation on mixtures, including signed measures, provided the input record length is fixed. We always retain the mass of a selected event. Averages conditional on a nonzero event require division by that mass. In any restriction, several original edges may induce the same split. Adding their contributions gives the correct length after suppression.

Positive mass in (2) detects the sizes of the splits. If any split is balanced, with $h=n/2$ leaves on each side, then this edge is unique. Indeed any two such edges would have no additional leaves branching off between them. Its length is half the mass of $\mathcal D_h$. The case $n=2$ is immediate. We handle the two possible centroid structures separately.


## 2. Trees with a unique leaf centroid

Suppose there is no balanced split. Orient each edge towards its larger side. Every vertex has outdegree at most one, and the sum of the outdegrees is one less than the number of vertices. Thus there is a unique sink $o$. Root the tree there. The branches at $o$ are called arms. The largest size $m$ of an arm is the largest size of a smaller side in (2). Every descendant strictly inside an arm has fewer leaves than that arm, by reduction. If $m=1$ the tree is a star and the last loss $W_n-W_{n-1}$ gives its pendant multiset. Assume $m\ge2$.

There are $r$ arms of size $m$, indexed by $i$. The remaining arms form a forest $R$ with $\ell=n-rm$ leaves. Use
$$
 \begin{gathered} s_i=\text{stem length},\quad w_i=W(i),\quad u_i=w_i+s_i,\\
 V_i=U_i,\quad F_i=\text{rooted polynomial of arm }i,\quad B=F_R .\end{gathered}
$$
Empty forests have polynomial one. We know the sums of stem weights at each $w_i$ from $\mathcal D_m$, and at each $u_i$ from $\mathcal D_{n-m}$. Indeed $L-W(T-i)=u_i$ since the remaining $n-m>m$ leaves span $o$. Here and below, sums and differences of arm collections denote union and deletion at their fixed attachment point.

### 2.1 Removing arms

Consider a subcollection with $N>2m$ leaves, containing all of $R$. Its size-$m$ sides are the remaining largest arms. Applying $\mathcal D_{N-m}$ removes one such arm with weight $s_i$, retaining its mark $u_i$. Iterate to obtain
$$
 \sum_{i_1,\ldots,i_k\ {\rm distinct}}
   \left(\prod_{j=1}^k s_{i_j}f_j(u_{i_j})\right)
   \nu_{T-\{i_1,\ldots,i_k\}}
       \qquad(n-km>m), \tag{3}
$$
with arbitrary functions $f_j$. No individual ordering or identity of the arms is observed. Formula (3) uses the full law including the selection probabilities.

In the next arguments, for a pair of polynomial lists use the first order of $t=z-1$ at which any corresponding entries differ. Every difference at that order is a polynomial in $Y$ vanishing at $1$ if the values at $Y=1$ are fixed. For a product the difference at this order is the sum of the individual differences multiplied by the specializations of all other factors. This follows by telescoping the product.

**Large exterior lemma.** Suppose a class of $c$ largest arms specified by its whole length $u$ is known to have exactly $c$ members and $d=n-cm\ge2m$. Its removal determines the tree.

To see this, remove the whole class by (3), and separately remove $c-1$ members, normalizing the two measures. These give the ordinary laws of a fixed exterior and of the exterior with one random member of the class. The rooted polynomials are $A$ and $AC$, where $C$ is the corresponding mean of a single retained arm polynomial. They specialize to $Y^d,Y^{d+m}$, with $C$ specializing to $Y^m$. In a comparison with a second realization the differences of $A$ and $AC$ are short at $m$ by (1). At a first differing order for $A,C$, let their differences be $a,c_0$. Then $Y^m a+Y^d c_0$ is short at $m$ and divisible by $Y^m$, so vanishes. Hence $Y^{d-m}$ divides $a$, which is itself short at $m$. This gives $a=0$ and then $c_0=0$. Thus $A$ is common, and (1) proves the assertion.

### 2.2 Different whole lengths

Suppose the marks $u_i$ take at least two values. If $n>3m$, choose a mark of minimum multiplicity across the two trees being compared. Both trees have the same support of marks by positivity. It has multiplicity $c\le\lfloor n/(2m)\rfloor$ and $n-cm\ge2m$. Formula (3) tests whether its multiplicity is at least $k$ for every $k\le\lceil n/m\rceil-2$ by taking all the $f_j$ to be the indicator of the mark. The tests include $c+1$ except possibly for $n=4m$, $c=2$. In this exception the two marks each occur at least twice and exhaust the packing bound. The large exterior lemma applies.

For $n=3m$, each of the two trees has two or three largest arms. Some mark occurs exactly once in both. Indeed, if there are three distinct marks then each occurs once. With two marks a tree having only two largest arms contains each once. The only remaining obstruction would be two triples with multiplicities $(1,2)$ and $(2,1)$ at the same two marks. Each triple exhausts the leaves, so both weighted totals would have to equal $L$. This would make the two marks equal. The common singleton mark has $2m$ exterior leaves.

If $2m<n<3m$, there are two largest arms, with different marks and $0<\ell<m$. The individual $s_i$ and the ordinary laws of $R+1,R+2$ are known. We have
$$
 \mathcal D_\ell(\nu_{R+1})+\mathcal D_\ell(\nu_{R+2})
       -\mathcal D_\ell(\nu_T)=(s_1+s_2+\rho)\nu_R, \tag{4}
$$
where $\rho$ is the stem length of $R$ if it consists of just one arm and zero otherwise. Indeed all internal $\ell$-sides of the large arms cancel. The stem of $i$ in $R+i$ gives $s_i\nu_R$ and a possible single stem of $R$ contributes once net. No other side opposite a proper descendant of $i$ can have size $\ell$. Normalizing gives $\nu_R$.

Put $a_i=F_i-1$. Splitting according to the parts met by a selection gives
$$
 \begin{aligned}
 U_{R+i}&=U_R+V_i-1+(B-1)a_i,\\
 U_T-U_{R+1}-U_{R+2}+U_R&=B a_1 a_2.
 \end{aligned}\tag{5}
$$
The second identity determines $B$. At a first difference for $B$ and $a_1a_2$, coprimality of $Y^\ell$ with $(Y^m-1)^2$ forces the difference in $B$ to be divisible by $Y^\ell$. The degree bound $\ell$ and the zero at $1$ force vanishing, and the other difference then vanishes as well. Formula (2) gives $s_1V_1+s_2V_2$, so the first identity determines $s_1a_1+s_2a_2$ by cancellation of $B-1$. We also know $a_1a_2$. Thus we know the unordered pair $s_1a_1,s_2a_2$ from its sum and product. Unequal stems distinguish its entries at $t=0$, and equal stems require no assignment. In either case $B F_1 F_2$ is determined.

## 3. Equal whole lengths

Assume $u_i=u$ for every largest arm. At each observed $w$ the stem is $s=u-w$. The mass there in (2) divided by $s$ gives the multiplicity. The sum of the ordinary $V_i$ for this stem is also known. Thus $r$ and $\ell$ are known.

### 3.1 Comparing a class of stems

Fix a nonempty class $I$ of largest arms with stem $a$, and let $c=|I|$. Use an additional variable $v$ and polynomials
$$
 \begin{aligned}
 C(v)&=\prod_{i\in I}(F_i+v s_i),\qquad Z(v)=B\prod_{i=1}^r(F_i+v s_i),\\
 E(v)&=B\sum_{i\in I}s_i\prod_{j\ne i}(F_j+v s_j).
 \end{aligned}\tag{6}
$$
Thus $Z C'=E C$, with differentiation in $v$. Subscripts on these polynomials denote coefficients in $v$. We claim that for every $j$ the two trees agree on the coefficients of $Z_j$ and $E_j$ of $x$-degree greater than $m$. Equivalently their differences have $Y$-degree at most $m$.

For $Z_j$ use (3) with all $f_i=1$, dividing by $j!$. It gives the weighted sum over removed sets $J$ of size $j$, with weight $\prod_{i\in J}s_i$. Every retained selection of size greater than $m$ spans $o$. If there are only $m$ or fewer remaining leaves no observation is needed.

For $E_j$ fix an $x$-degree $k>m$ with $m+k\le N=n-jm$. Starting with the same weighted mixture on $N$ leaves, keep a uniform prefix of $m+k$ leaves, multiplying by $\binom N{m+k}$. Retain its total span and apply $\mathcal D_m$ within the prefix, selecting sides of total $u-a$. Since $m+k>2m$, the size-$m$ sides of this restriction are precisely untouched original largest arms. Each contributes its own stem weight. Indeed a downward side cannot grow under restriction, and the complement of a downward side has more than $m$ leaves. The $k$ exterior leaves span $o$, so the recorded total is $u$ plus their rooted span. Each choice of a selected arm and $k$ exterior leaves arises exactly once. This gives the desired coefficient of $E_j$. The argument includes a prefix equal to the whole remaining tree.

Write tildes for the second tree and put $D=C\widetilde C_0-\widetilde C C_0$. We have
$$
 Z D'=E D+C_0\big((E-\widetilde E)\widetilde C
                  -(Z-\widetilde Z)\widetilde C'\big).
$$
It follows that
$$
   D_j\ne0\quad\Longrightarrow\quad \deg_Y D_j+n\le m+2cm. \tag{7}
$$
Indeed $D_0=0$. In degree $j-1$ in $v$, isolate $jZ_0D_j$. The terms involving earlier $D_i$ have degree at most $m+2cm$ by induction, since each coefficient of $Z$ or $E$ has degree at most $n$. The remaining products have the same bound by the observations and $\deg_Y C_i,\deg_Y\widetilde C_i\le cm$. Now $\deg_Y Z_0=n$, proving (7).

Suppose at least two stems occur and $n\ge3m$. Choose a least frequent stem, so $2cm\le n$. Since $C_c=\widetilde C_c=a^c$, (7) bounds the degree of $C_0-\widetilde C_0$ by $m+2cm-n$. For $c=1$ this is at most zero, and evaluation at $Y=1$ gives equality of the two class products. If $c\ge2$, the coefficient $C_{c-1}=a^{c-1}\sum_{i\in I}F_i$ has degree $m$, by positivity of the leading terms. In
$$
 (C_{c-1}-\widetilde C_{c-1})\widetilde C_0
       =D_{c-1}+\widetilde C_{c-1}(C_0-\widetilde C_0)
$$
the right side has degree at most $2m$, whereas $\widetilde C_0$ has degree $cm\ge2m$. The parenthesized difference vanishes at $Y=1$, so is zero. Now $D_{c-1}=C_{c-1}(\widetilde C_0-C_0)$ has degree at most $m$. Evaluating at $Y=1$ again gives $C_0=\widetilde C_0$. In both cases this is a common factor as in (1).

Suppose two stems occur and $2m<n<3m$. There are exactly two largest arms and $0<\ell<m$. Applying (7) to each singleton class gives $\deg_Y(F_i-\widetilde F_i)\le m-\ell$. Both $V_i$ are known. Formula (3) gives the weighted sum of $U_{R+i}$ with normalized weights proportional to $1/s_i$, since retaining arm $1$ means removing arm $2$ and conversely.

At a first differing order for $B,U_R,F_1,F_2$ denote the differences by $D_*,H_*,d_1,d_2$. They vanish at $Y=1$. Put
$$
 A_1=\frac{s_2 d_1+s_1 d_2}{s_1+s_2},\qquad A_2=d_1+d_2.
$$
For any subset $K$ of largest arms,
$$
 U_{R+K}=B\prod_{i\in K}F_i+U_R-B+\sum_{i\in K}(V_i-F_i). \tag{8}
$$
Comparing the single-arm average and the whole tree using (8) gives
$$
 H_*+(Y^{jm}-1)D_*+(Y^{\ell+(j-1)m}-1)A_j=0,\qquad j=1,2 .
$$
Reducing the second equation modulo $Y^{\ell+m}-1$ gives $H_*+(Y^{m-\ell}-1)D_*=0$ since this remainder has degree at most $m$. Substitution gives $A_2=-Y^{m-\ell}D_*$. The degree bound $m-\ell$ on $A_2$ forces $D_*$ constant or zero, so $D_*=0$. Then $H_*=A_1=A_2=0$. The two stems are distinct, forcing $d_1=d_2=0$, a contradiction.

### 3.2 Equal stems with a nonempty remainder

All largest arms now have the same stem $s$, and $\ell>0$. If $r=1$ then $\ell>m$. The removal of the largest arm gives $\nu_R$, and (2) gives $V_1$. Hence $(B-1)(F_1-1)$ is known by the first formula in (5). At a first differing order for $B,F_1$ write $D$ for the difference in $B$. Its degree is less than $m$ by (1) on $R$, since all its arms are smaller. Comparing products gives $(Y^\ell-1)\mid(Y^m-1)D$. Multiplication by $Y^{\ell-m}$ gives divisibility of $(1-Y^{\ell-m})D$ by $Y^\ell-1$. The dividend has degree smaller than $\ell$, so $D=0$ and the other difference vanishes too.

For $r\ge2$ let $\eta_j$ be the mean ordinary law of $R$ together with a uniformly chosen $j$-subset of the $r$ arms. Both $\eta_1,\eta_2$ are available by (3). Write $H_j$ for their mean ordinary subset polynomials. If $\ell>m$ the same operation gives $\nu_R$. For $0<\ell\le m$, use
$$
 2\mathcal D_\ell(\eta_1)-\mathcal D_\ell(\eta_2)=(\rho+2s)\nu_R,
$$
with $\rho$ as in (4). Each downward $\ell$-side inside a largest arm occurs with probability $j/r$ and cancels. The contribution from $R$ is $\rho\nu_R$ in each average. An opposite side of size $\ell$ would require a downward side with $jm$ leaves. This occurs exactly at $j=1$ for the retained largest arm. This count also covers $\ell=m$ with both orientations present.

Average the second identity in (5) over all unordered pairs to obtain
$$
 H_2-2H_1+U_R=B\binom r2^{-1}\sum_{i<j}(F_i-1)(F_j-1).
$$
The factor multiplying $B$ specializes to $(Y^m-1)^2$. The same coprimality argument as in (5) therefore determines $B$. The first identity in (5) averaged over one arm gives $\sum_i F_i$, since $\sum_i V_i$ is known and $B-1\ne0$. Taking $K$ to be the whole index set in (8) now determines the full rooted product.

### 3.3 Equal sizes, stems and totals with no remainder

We have $n=rm$ with $r\ge3$, $u_i=u$ and $s_i=s$. By (3) we can remove arms with weight one as long as at least two remain. A second, different weight is supplied by a deepest leaf. Define
$$
 M=\max_v d(o,v),\qquad
 G_i(x,z)=\sum_{\substack{v\in i\\d(o,v)=M}}\ \sum_{S\subseteq i-\{v\}}
              x^{|S|} z^{W_o(S\cup\{v\})}.
$$
Some marks $G_i$ may be zero. With at least three arms, the first $m$ reverse losses $Z_j=W_{N-j+1}-W_{N-j}$ in the current $N$-leaf tree are rooted losses. The maximum possible $Z_m$ in the original tree is $M$. It occurs precisely when a whole arm is deleted and its final leaf has depth $M$. If another leaf of its arm survives, the deleted leaf shares the positive stem with the remaining span. Every deepest leaf can be the last in its arm.

Select the event $Z_m=M$, keeping its mass and the remaining ordinary record. Multiply by
$$
 m\binom Nm\sum_{k=0}^{m-1}\binom{m-1}k x^k z^{Z_{m-k}+\cdots+Z_m}.
$$
This removes arm $i$ with weight $G_i$. Indeed conditional on the final leaf the other $m-1$ leaves in that arm are uniformly ordered. The last $k+1$ losses sum to the rooted span of the final leaf together with a uniform $k$-subset of its companions. The threshold $M$ is kept fixed for subsequent removals, even if a remaining tree is less tall.

The resulting mass gives $\sum_iG_i$. To obtain the higher elementary symmetric functions, retain $j$ arms for $2\le j\le r$ by unweighted deletion, summing over such sets after dividing by the order factorial. The event $W_j=jM$ selects a deepest leaf in each of the $j$ arms. A shared stem would give strict inequality, and a selection meeting two arms spans $o$. Multiply by $\binom{jm}j$ and sum the subsequent observations $x^k z^{W_{j+k}}$ over $0\le k\le jm-j$ with weights $\binom{jm-j}k$. The result is $\sum_{|I|=j}\prod_{i\in I}G_i$. Consequently the multiset of marks is determined by the monic polynomial having these roots.

If all marks coincide, their common value $G$ is nonzero. On the original tree start with $r-1$ leaves and impose $W_{r-1}=(r-1)M$. The same calculation, with $\binom n{r-1}$ and the binomial weights for the remaining leaves, gives $G^{r-1}\sum_i F_i$. The arm missed at the start supplies the unmarked factor. Cancel $G^{r-1}$ and apply (8), with $R$ empty.

Otherwise choose a rational evaluation taking distinct values on distinct marks. This is possible since the product of all nonzero pairwise differences is a nonzero polynomial over an infinite field. Denote the resulting numbers by $h_i$. For any rational $v$ the deletion weight $v-h_i$ is available by linear combination. If some $h_*$ occurs $c\ge2$ times, use $r-c$ deletions with $v=h_*$. Only removal of every arm outside the class survives, with nonzero weight. Normalize and apply induction to the ordinary tree on those $c$ arms. For $c\ge3$ the vertex $o$ is its unique leaf centroid. For $c=2$ it is the midpoint of its balanced edge of length $2s$. This recovers a common rooted factor of degree $cm$ in (1).

It remains to consider pairwise distinct $h_i$. Index both trees by these marks. Write $a_i=F_i-1$. For $0\le k\le r-2$ we claim to know
$$
  \sum_{|J|=k} \prod_{i\in J}(v-h_i)\prod_{i\notin J}a_i. \tag{9}
$$
First remove $k$ arms with the stated weights and divide by $k!$. For the surviving set $I$ use inclusion-exclusion
$$
 \sum_{K\subseteq I}(-1)^{|I|-|K|}U_K=\prod_{i\in I}a_i.
$$
Indeed the additive corrections in (8) cancel since $|I|\ge2$. For every $b\ge2$ the sum over $|K|=b$ is obtained by unweighted deletion of $|I|-b$ further arms with the factorial divided out. The sum for $b=1$ is read from $\mathcal D_m$ on the tree on $I$, dividing by $s$ for $|I|>2$ and by $2s$ for $|I|=2$. For the empty set use the mass. All operations are linear on the mixture, proving (9).

**Assigning factors.** Work in $\mathbb Q[t,Y]$. Each $a_i$ has leading $Y$-coefficient $(1+t)^u$ and specializes at $t=0$ to the squarefree polynomial $Y^m-1$. Every divisor retains its $Y$-degree on specialization, since the specialized product still has degree $m$. Hence every irreducible of positive $Y$-degree occurs at most once in each arm.

Suppose such a prime $q$ divides $a_i$ and does not divide $\widetilde a_i$. Set $v=h_i$. Every term in (9) on the first tree vanishes modulo $q$. On the second tree let $k$ be the number of arms divisible by $q$. If $k\le r-2$, exactly one term survives modulo $q$, obtained by removing exactly these arms. Its scalar is nonzero since none has index $i$. This is a contradiction. Thus $q$ divides every $\widetilde a_j$ with $j\ne i$.

Choose an irreducible divisor of $q(0,Y)$ in $\mathbb Q[Y]$. It divides the specialization of some positive-$Y$-degree prime $p$ of $\widetilde a_i$. Since $q$ does not divide $\widetilde a_i$, the two primes are nonassociate. They cannot occur together in any one arm, since their common specialized divisor would occur twice in $Y^m-1$. Thus $p$ occurs only at $i$ on the second tree and is absent there on the first. Interchanging the trees in the previous argument forces $p$ to occur at every other index on the first tree. There are at least two such indices. This contradicts equality of the full products in (9) with $k=0$.

All primes of positive $Y$-degree therefore match at each index. The leading coefficients in $Y$ agree as well, so $a_i=\widetilde a_i$ by factorization, or by working over $\mathbb Q(t)$. This finishes the proof at a unique centroid vertex.

## 4. A balanced edge

Let $n=2h$ with $h\ge2$, and let the balanced edge have length $e>0$. Use the two rooted halves $K_1,K_2$ at its endpoints $p_1,p_2$, excluding that edge. Write $\bar i=3-i$ and
$$
 P_i=F_{K_i}-1,\quad \nu_i=\nu_{K_i},\quad
 D_i(z)=\sum_{v\in K_i}z^{d(p_i,v)},\quad
 H=\max_{i,v}d(p_i,v).
$$
The two endpoints have at least two inward branches each. In particular the full ordinary length of each half equals its rooted total. Formula (2) gives $\nu_1+\nu_2$ after division by $e$. Splitting selections into those in one half and those meeting both gives
$$
 z^e P_1P_2=U_T-U_{K_1}-U_{K_2}+1 . \tag{10}
$$
The product is thus known, including its coefficient of $x^2$ which is $D_1D_2$ after removing $z^e$.

### 4.1 A cut marked by leaf depth

For $2\le q\le h$ and reverse losses $Z_j=W_{2h-j+1}-W_{2h-j}$, multiply an arbitrary test of the record on the remaining $2h-q$ leaves by
$$
 q\binom{2h}{q}\sum_{j=1}^q(-1)^{q-j}\binom{q-1}{j-1} z^{Z_j}.
$$
The resulting expectation gives the measure
$$
 \sum_{|C|=q} (z^{s_C}-1) E_C(z)\nu_{T-C}, \tag{11}
$$
where $E_C$ counts depths from the endpoint inside the side $C$, excluding its stem. Both orientations enter for $q=h$.

Indeed fix a deleted $q$-set and the order of its complement. For a marked deleted leaf, conditional on position $j$, its predecessors are a uniform $(j-1)$-subset of the other deleted leaves. The weights give the alternating sum over all predecessor sets. An edge contributes to that leaf's loss exactly when the side containing the leaf is exhausted at its deletion. Such eligible sides contained in the deleted set form a chain, since every side in question contains the marked leaf and avoids a common surviving leaf. Among the proper eligible sides choose the largest and toggle a different deleted leaf outside it. There is such a leaf, and if the chain is empty any other deleted leaf suffices. This cancels the whole contribution from the loss calculated using only proper sides, even with the exponential test. A side equal to the deleted set changes the loss only for the full predecessor set. The change in the test is $z^{d}(z^{s_C}-1)$ where $d$ is the depth of the marked leaf inside $C$. The prefix and remaining orders are independent given the set. This proves (11).

At $q=h$ divide (11) by $z^e-1$ to obtain
$$
 D_1(z)\nu_2+D_2(z)\nu_1 . \tag{12}
$$
The mass gives $D_1+D_2$ and hence the depth pair by (10). Whenever $D_1\ne D_2$, the sum of the two probability laws and (12) determine them separately with their matching profiles. These operations use polynomials coefficientwise on finite measures.

### 4.2 Equal profiles

If $D_1=D_2=D$, the polynomial $D$ has degree $H$. For nonempty $S$ in half $i$, let $b_i(S)$ be the distance of $p_i$ to the span of $S$, so that $W_{p_i}(S)=W(S)+b_i(S)$. At fixed $1\le k\le h$ count pairs consisting of a $k$-set $S$ and a further leaf $v$. The joint histogram of $W(S)$ and the gain $W(S+v)-W(S)$ is known by the multiplier $\binom{2h}k(2h-k)$. Subtract cases with $S+v$ inside a single half using $\nu_1+\nu_2$. If $S$ already crossed, the gain is at most $H$. Thus for fixed $W(S)=w$, the terms at gains greater than $H$ are exactly the high terms of
$$
 z^e D(z)\sum_{i=1,2}\ \sum_{\substack{S\subseteq K_i\\|S|=k,\ W(S)=w}}z^{b_i(S)}. \tag{13}
$$
These terms determine the entire sum after $z^e D$. A nonzero difference of degree $d\ge0$ would give a nonzero term of degree $e+H+d>H$. Multiplying the recovered sum by $z^w$, summing over $w$ and collecting in $x$ gives $P_1+P_2$. By (10) the unordered pair is determined, proving reconstruction in this case.


## 5. An observation before a second cut

We can suppose that $D_1\ne D_2$, so the halves are indexed and both $\nu_i$ are known by (12). In particular the product $P_1P_2$ is known. In what follows weights always multiply **unnormalized sums of probability laws**. Operations on such sums are linear.

Let $a$ be the largest side size strictly less than $h$ in $T$, and $b=h-a$. These parameters are observable. The value $a$ is the largest size of any of the branches issuing from $p_i$ into $K_i$. We first discuss $a\ge h/2$, so $1\le b\le a<h$. Let $I$ index the size-$a$ branches on both sides. For $j\in I$ let

* $i=i(j)$ specify its half, and let $t_j>0$ be its stem length,
* $C_j$ consist of the $a$ leaves rooted at the far end of the stem, with depth profile $E_j$ there,
* $X_j$ be the other $b$ leaves of $K_i$ rooted at $p_i$, with rooted total $u_j$ and depth profile $d_j$,
* $H_j=T-C_j$ be the ordinary tree joining $X_j$ to $K_{\bar i}$ by the edge of length $e$.

Here $X_j$ is allowed a single initial branch. We have $D_i=d_j+z^{t_j} E_j$. For a rooted tree $X$ with $b$ leaves let $\mu_X$ be its vector of histograms
$$
  \mu_X(k,w)=\#\{S\subseteq X: |S|=k,\ W_o(X)-W_o(S)=w\},\qquad 1\le k\le b.
$$
In particular $\mu_X(b,0)=1$. Together with the total, this vector determines the rooted polynomial. A change to a single stem above all leaves shifts the total and leaves $\mu_X$ unchanged, since empty subsets are excluded. Write $\mu_j=\mu_{X_j}$, $\delta_u$ for a point mass and
$$
 J(e,t,u)=(e+t)\delta_u-e\delta_{u+t}-t\delta_{u+e}.
$$

**Sequential cut lemma.** The data determine the joint vector
$$
 R=\sum_{j\in I} J(e,t_j,u_j)\otimes\mu_j
                       \otimes\nu_{\overline{i(j)}}. \tag{14}
$$
They also give $\sum_j t_j$ as the mass of $\mathcal D_{h+b}(\nu_T)$.

**Proof.** In a tree with $N$ leaves take a uniform reverse order. Record the loss after $b$ deletions and, for each $k=1,\ldots,b$, the loss after just the first $b-k$ of them. Multiply the joint counts by $\binom Nb\binom bk$. This sums over $b$-sets of deletions and choices of $k$ leaves of that set to restore first. Keep the remaining record, which is uniform conditional on the sets. Write $L_b$ for the vector of these observations with the remaining record integrated out.

In a half $K_i$, deleting fewer than $b$ leaves leaves more than $a$ leaves and their span contains $p_i$. At exactly $b$ deletions the only exceptions occur when the surviving leaves are some $C_j$. Then the deleted set is $X_j$. The rooted total loss is $u_j$ and the ordinary loss is $u_j+t_j$, since the stem becomes unnecessary when the last leaf of $X_j$ is deleted. The earlier-loss vector is $\mu_j$ in both cases.

In $T$, record the two losses as above and apply $\mathcal D_h$ to the remaining $h+a$ leaves. Call the answer $M$. Count the original edges before suppression. A contributing edge has an opposite side with exactly $a$ leaves left. The central edge contributes when all deletions occur in one half $i$. Both halves still have leaves so the losses are rooted. Its contribution is
$$
 e\sum_{i=1}^2\left(L_b(\nu_i)+\sum_{j:i(j)=i}
    (\delta_{u_j}-\delta_{u_j+t_j})\otimes\mu_j\right)\otimes\nu_{\bar i}.
$$
For any other edge, the side away from the central edge has at most $a$ leaves. Its original opposite side had at least $2h-a=h+b$ leaves and cannot shrink to $a<h$ in $b$ deletions. Thus the smaller surviving side must be a whole untouched $C_j$.

For these terms start with $\mathcal D_{h+b}(\nu_T)=\sum_j t_j\nu_{H_j}$. Simulate the two losses there with multipliers $\binom{h+b}b\binom bk$, keeping the entire remaining law. This counts exactly the required exterior deleted sets. While any $X_j$ leaf survives, the exterior span contains $p_i$ since the other half still has leaves. Its loss agrees with that in $T$ with $C_j$ retained. If all of $X_j$ is deleted, the simulation charges an extra $e$ on the last deletion and the remaining law is $\nu_{\bar i}$. The correction is $t_j(\delta_{u_j}-\delta_{u_j+e})\otimes\mu_j\otimes\nu_{\bar i}$. Subtracting the simulation and $e\sum_i L_b(\nu_i)\otimes\nu_{\bar i}$ from $M$ now gives (14). $\square$

## 6. One large branch in a half

Suppose $a>h/2$. There is at most one size-$a$ branch in each half, since $2a>h$. There are one or two branches in $I$. In this proof use the half index to label a branch when present, and write $Q_i=F_{X_i}-1$ and $V_J=U_J$ for the ordinary polynomial on a set $J$. The formulas for the two relevant cuts are
$$
 P_1P_2=z^{-e}(U_T-V_{K_1}-V_{K_2}+1),\qquad
 U_{H_i}=U_{X_i}+V_{K_{\bar i}}-1+z^e Q_i P_{\bar i}. \tag{15}
$$
The goal is to obtain the unordered pair $P_1,P_2$. By rooted uniqueness in Section 1.2 this is sufficient.

### 6.1 Reading the small rooted parts

If $\nu_1\ne\nu_2$, they are linearly independent probability measures. Consequently (14) gives separately for each half zero if absent or $J(e,t_i,u_i)\otimes\mu_i$ if present. The least total with nonzero mass, tested at $(b,0)$, is $u_i$. Its coefficient $e+t_i$ determines $t_i$ and the entire vector at this total then determines $\mu_i$. This recovers the rooted $X_i$ with its index. In particular $U_{X_i}$ is known. For a single branch, $\mathcal D_{h+b}$ gives the corresponding $\nu_{H_i}$ and (15) gives $P_{\bar i}$. Recover $P_i$ by division.

Suppose $\nu_1=\nu_2$. We know $\tau=\sum_i t_i$ and the sum of one or two first-coordinate terms in (14). Let $u$ be the smallest recorded total with nonzero mass, tested at $(b,0)$. There are three cases, distinguished by the mass there.

* The mass is $e+\tau$ for a single branch. The preceding argument applies without an index and recovers the unordered pair.
* With two different totals the mass is $e+t_i<e+\tau$ for the smaller one. This identifies $t_i,\mu_i$. Subtract its entire contribution to identify the other term. The totals on $H_i$ are $u_i+e+W(K_{\bar i})$, with the same last term for both. Thus $\mathcal D_{h+b}$ separates their ordinary laws. Formula (15) recovers the pair.
* With two equal totals the mass is $2e+\tau$. On the scalar row subtract $(2e+\tau)\delta_u-\tau\delta_{u+e}$. The remainder is $-e(\delta_{u+t_1}+\delta_{u+t_2})$, giving both stems. If they differ choose one unequal to $e$. At its shifted total the vector is precisely $-e\mu_i$. The vector at $u$ then identifies the other one. If the stems coincide, we obtain $\mu_1+\mu_2$ at $u$.

For distinct stems and equal totals we thus know the rooted $X_i$ with their stems. From (15) and the mixed exterior law we know the sum of $t_1Q_1P_2$ and $t_2Q_2P_1$. We know their product by (10). Their specializations at $t=z-1=0$ are $t_i(Y^b-1)(Y^h-1)$, which assign the factors. Division gives the required pair.

### 6.2 Two indistinguishable totals and stems

Continue with $\nu_1=\nu_2$, two equal totals and two equal stems $t$. We know $Q_1+Q_2$ from the common total and the sum of the histograms. We need their product. Let $J$ be the tree joining $X_1,X_2$ by the central length $e$. We claim
$$
 \mathcal D_{2b}\left(\frac{1}{t}\mathcal D_{h+b}(\nu_T)\right)-\mathcal D_{2b}(\nu_T)=2t\nu_J. \tag{16}
$$
In $H_i$ the $2b$-sides pointing into $K_{\bar i}$ are just the original downward $2b$-sides there. There is none pointing into $X_i$ since it has only $b$ leaves. Neither orientation of the joining edge gives $2b$ since $b<2b<h$. A $2b$-side in the opposite direction requires a downward side of size $h+b-2b=a$. The only one is $C_{\bar i}$, and its complement here is $J$. This proves (16), including $a=2b$ when both orientations are counted. In the original tree $2b<h$, so $\mathcal D_{2b}(\nu_T)$ is precisely the sum of the original downward terms.

Normalize (16). In $J$ the cut between the two $X_i$ is balanced, with possible additional initial lengths if one or both have just one branch. Therefore $\mathcal D_b(\nu_J)$, normalized to mass two, gives the sum of their ordinary laws. For $b=1$ this is the two copies of the one-leaf law. It follows that
$$
 Q_1 Q_2=z^{-e}(U_J-U_{X_1}-U_{X_2}+1).
$$
The length here is $e$, since each $Q_i$ already includes any single initial stem. Together with $Q_1+Q_2$ this determines the rooted $X_1,X_2$ up to interchange.

### 6.3 Resolving the assignment

We are left with two branches. The small parts and stems are already indexed in the case $\nu_1\ne\nu_2$. In the remaining case $\nu_1=\nu_2$, the stems and the totals of the small parts agree and we know their unordered rooted pair. In either case (15) gives
$$
 t_1Q_1P_2+t_2Q_2P_1 \quad\text{and}\quad
 (t_1Q_1P_2)(t_2Q_2P_1). \tag{17}
$$
In the indexed case unequal stems suffice as in Section 6.1. Take $t_1=t_2=t$. If the depth profiles $d_1,d_2$ of the small parts still need assigning and they differ, extract the coefficient of $x^2$ in the sum in (17) and divide by $t$. It is $d_1D_2+d_2D_1$. Interchanging the two $d_i$ changes this by the nonzero product $(d_1-d_2)(D_2-D_1)$. Thus in all cases $d_i$ is known with its index, and so is $E_i=z^{-t}(D_i-d_i)$.

If $E_1\ne E_2$, equations (11) and (2) at complementary sizes $a,h+b$ give two linear combinations of the laws of $H_i$, with distinct depth coefficients in (11) and equal stems in (2). Thus each exterior law is known with its index.

We give the degree argument that suffices even if the rooted small parts still need assigning. Compare two realizations at the same index in (15). The difference $P_{\bar i}-\widetilde P_{\bar i}$ has degree at most $a$ by (1) and the known ordinary half law. Move $z^e(Q_i-\widetilde Q_i)P_{\bar i}$ to one side. The other side has degree at most $h$ because the ordinary small terms have degree at most $b$ and $b+a=h$. Since $P_{\bar i}$ has degree $h$, the difference in $Q_i$ is constant in $Y$ or zero. Its value at $Y=1$ is zero. The rooted $X_i$ now match by rooted uniqueness, so (15) identifies $P_{\bar i}$ and (10) gives the other half.

Finally, if $E_1=E_2=E$, the small depth profiles differ since $D_1\ne D_2$. The small parts are therefore indexed. The two roots in (17) are distinguished by their coefficients of $x^2$, since
$$
 d_1 D_2-d_2 D_1=z^t E(d_1-d_2)\ne0 .
$$
Division gives the required pair. This completes the case $a>h/2$.

## 7. When both attachments are leaf centroids

We are left with $D_1\ne D_2$ and $a\le h/2$. By (12) and induction the unrooted trees on the two halves are known individually, with their depth profiles. Suppress any degree-two attachment point inside a half, keeping the possibility of marking a point in the interior of an edge.

Every attachment point now has at most $h/2$ leaves in each direction. In a half without a balanced edge it must be the unique centroid, by the orientation argument of Section 2. In a half with a balanced edge the possible points lie on the closed balanced edge. A point off that edge sees more than $h/2$ leaves in its direction. The endpoints are allowed whenever the attachment gives an admissible tree. A matching rooted half suffices by (10) and rooted uniqueness. Thus a counterexample must have both positions change and both halves have balanced edges, so $a=b=h/2$.

### 7.1 Different ordinary half laws

Let $\nu_1\ne\nu_2$. As before, $R$ in (14) gives a separate first-coordinate measure for each half. In one half let the balanced edge have length $l$. Denote by $X,Y$ the two rooted parts at its left and right endpoints, each on $b$ leaves. Let $s$ be the distance of the attachment from the left endpoint. Use the histograms $\mu_X,\mu_Y$ at the endpoints, with totals $u_X,u_Y$. For $b=1$ the totals are zero. A single stem changes a total but preserves these histograms. Hence this half contributes
$$
 J(e,l-s,u_X+s)\otimes\mu_X
       +J(e,s,u_Y+l-s)\otimes\mu_Y . \tag{18}
$$
Indeed leaving the right part untouched gives the first summand and conversely. At $s=0$ or $l$ a missing branch has zero multiplier.

Suppose $s<s'$ give the same answer. In the difference of (18) at $s$ and $s'$, the $X$ terms have least total $u_X+s$ with scalar mass $e+l-s>0$. The $Y$ terms have least total $u_Y+l-s'$ with scalar mass $-(e+s')<0$. No other terms from either group can be at that group's minimum. Cancellation forces the two totals and the two absolute masses to agree. Hence $s+s'=l$, $u_X=u_Y$ and the vectors at this total give $\mu_X=\mu_Y$. By rooted uniqueness the two parts are isomorphic and reflection identifies the attachments.

### 7.2 Identical ordinary half laws

If $\nu_1=\nu_2$, induction gives the **same** unrooted tree for both halves. Choose the same left and right orientation of its balanced edge of length $l$ in two copies. Put $A=F_X-1$, $B=F_Y-1$ for the parts at the two ends, and let $d_X,d_Y$ be their depth profiles. The nonempty rooted polynomial and depth profile at position $s$ are
$$
 P(s)=z^s A+z^{l-s}B+z^l AB,\qquad
 D(s)=z^s d_X+z^{l-s}d_Y. \tag{19}
$$
Compare the pairs of points $s_1,s_2$ and $s'_1,s'_2$ matched by depth. From $D(s_i)=D(s_i')$ we obtain
$$
 d_Y\big(P(s_i)-P(s_i')\big)=(z^{s_i}-z^{s_i'})(d_Y A-d_X B).
$$
If the last factor is zero we are done, since $d_Y$ is nonzero. Otherwise multiply the product comparison in (10) by $d_Y$ and cancel this common factor to obtain
$$
 (z^{s_1}-z^{s'_1})P(s_2)+(z^{s_2}-z^{s'_2})P(s'_1)=0 .
$$
The coefficients of $x^h$ in the two nonempty polynomials are the same monomial, since the total of the whole half is independent of the position. Hence $z^{s_1}+z^{s_2}=z^{s'_1}+z^{s'_2}$. Equality of these monomials with multiplicities gives the same unordered pair of positions. This proves the induction step. $\square$

## 8. Feasible count differences and the role of joint data

Use the centroid specified above, choosing the midpoint of the balanced edge when present. Subdivision at this midpoint is only a convention for the rooted polynomial. For an arm type $i$ including its stem put $G_i=F_i-U_i$ in this section. For a feasible nonnegative integer vector $c$ of arm counts at that centroid, let $T_c$ be the assembled tree. The identity
$$
 F_o(T_c)=U_{T_c}+\sum_i c_i G_i \tag{20}
$$
holds because a selection meeting two arms spans $o$. The theorem gives the following consequence for the target kernel. For any two such vectors compatible with **the same full observations**, one has
$$
 \nu_{T_c}=\nu_{T_{c'}}\quad\Longrightarrow\quad
 c-c'=0\quad\Longrightarrow\quad G(c-c')=0.
$$
Indeed the recovered isomorphism preserves the canonical centroid and therefore its multiset of rooted arm types. This uses one column per type. With repeated labels for the same type the assertion holds after combining those labels. No linear independence of local record laws is involved.

For precision, each oriented edge has a leaf set on its outward side. Retain a side with fewer than half the leaves at full length. Retain both sides of a balanced edge at half length. Maximal positive sides are precisely the arms at the prescribed center. The list of all positive sub-sides within such an arm, with their lengths, is its weighted rooted hierarchy. The arm type in the formalization is the set of all tables of these weights under all enumerations of its leaves, with zeros on missing sides. Equality of types gives matching tables, and the parent of a side is its least strict superset in the hierarchy. Thus the type includes the entire arm, with its stem. A single leaf bijection preserving all real split weights transports every such table simultaneously.

There is also a linear formulation on a finite list $\mathcal C$ of trees. To see that a finite search is possible for fixed data, each oriented edge side has its total in the support of the last coordinate of the corresponding measure in (2), with zero for a singleton. Subtracting both side totals from $L$ gives its length. This yields a finite list of possible lengths. The number of possible shapes is finite since a reduced tree with $n$ leaves has at most $2n-2$ vertices. For each assembly $c$ let $p_c$ be its full record probability vector. Form a matrix $M_1$ with columns $p_c$ and a matrix $G_1$ with columns $Gc$. With $\delta_c$ the unit vector of a column, we have
$$
 \ker M_1\ \cap\ \{\delta_c-\delta_{c'}:c,c'\in\mathcal C\}
 \ \subseteq\ \ker G_1. \tag{21}
$$
For arbitrary signed vectors on these assembly columns, let $d$ be the number of distinct $p_c$ on a nonempty list. Extend $M_1$ by products of coordinates through degree $d-1$, including degree zero and repeated coordinates. Denote the result by $M_*$. Then $\ker M_*\subseteq\ker G_1$. In fact for each distinct vector $p$, and for each other vector $q$, choose a coordinate $a(p,q)$ at which they differ. The product over $q\ne p$ of the factors
$$
 \frac{X_{a(p,q)}-q_{a(p,q)}}{p_{a(p,q)}-q_{a(p,q)}}
$$
picks out the class of $p$. The extended kernel consists exactly of the signed vectors with sum zero on each class. Every function of the recovered arm counts is constant on such a class by (21). For a fixed tree the product rows are computed directly from the exact law. For a random tree, products within a column correspond to conditionally independent observations on the same sampled tree. Taking products of the mixed probabilities would change this experiment.

The earlier linear system on individual arms in [Recovering the centroid from joint span and deletion observations](../EvansMixed/Proof.md) uses a projection of the law. The present argument does not prove a kernel inclusion for arbitrary signed arm vectors in its unaugmented rows at any particular cutoff. At cutoff zero the marginal projection already fails on feasible trees.

### 8.1 Five leaves and separate marginals

**Proposition.** For reduced trees with positive real lengths, the smallest number of leaves at which the separate laws of all $W_k$ can fail to determine the tree is five.

For two leaves read the sole length. For three the star pendants are determined by $L-W_2$. For four the pendant multiset is known from $L-W_3$. At most one internal edge can occur since every internal vertex has degree at least three. Its length $s$ is $L$ minus the sum of all pendants. If it is positive, the two cherries constitute a pairing of the pendant lengths. Let $A(z)$ sum $z^{p_i+p_j}$ over all six pairs and $B(z)$ sum over the two paired cherries. The observed unnormalized two-leaf polynomial is
$$
 z^s A(z)+(1-z^s)B(z).
$$
This determines $B$, using cancellation for finite sums of powers, or evaluating for all $z>1$. Two different matchings can be written $(a,b),(c,d)$ and $(a,c),(b,d)$ after renaming. Equality of the pair sums as multisets forces either $b=c$ or $a=d$ by matching $a+b$. In both cases the weighted trees are isomorphic.

For five leaves take a central vertex with one direct pendant and two cherries. In this table $(s\mid a,b)$ specifies a stem and the two pendant lengths.

| Tree | First cherry | Second cherry | Direct pendant |
|---|---|---|---|
| $T$ | $(2\mid 1,2)$ | $(1\mid 2,3)$ | $1$ |
| $T'$ | $(2\mid 1,3)$ | $(1\mid 1,2)$ | $2$ |

The unique middle vertex of the internal path has different pendant lengths, so the trees are nonisomorphic. Both yield the following lists with multiplicity over all subsets of a fixed size.

| Size | Span lengths in increasing order |
|---|---|
| 2 | 3, 4, 4, 5, 5, 5, 6, 7, 7, 8 |
| 3 | 6, 7, 7, 8, 8, 8, 9, 9, 9, 10 |
| 4 | 9, 10, 10, 11, 11 |
| 5 | 12 |

Of the $60$ ordered triples, exactly two in $T$ have $(W_2,W_3)=(3,8)$, versus none in $T'$. In $T$ the first two are the first cherry in either order and the third is the length-two pendant of the second cherry. Thus the **joint** law distinguishes the trees. The finite tables and triple counts have a kernel certificate in [FiveLeaves.lean](FiveLeaves.lean). [Lin, Section 3.3](https://arxiv.org/abs/2612.02091) exhibits failure of marginals using thirteen leaves. This comparison concerns the number of leaves under the weighted convention. It does not assert that the five-leaf example is the first one ever found.


The coefficient of $xz$ in the rooted polynomial is one for the first tree and zero for the second. Thus their actual target aggregates in (20) differ. In the projected system just mentioned with cutoff zero, the exterior word series is one and its observed subset series depends only on the marginal laws. With a common list of the arm types appearing in the two examples, both counts satisfy the same projected equations for every $z>1$. The example does not preserve all the optional side observations.

### 8.2 An eight-leaf test for the balanced product

A tuple lists the children of a root. A number denotes a pendant of that length. Every nested tuple carries an incoming stem of length one. Use the four rooted halves
$$
 A=(((2,2),1),2),\quad B=((3,2,1),1),\quad
 C=(((3,1),2),1),\quad D=((2,2,1),2).
$$
Join $A$ to $B$ by an edge of length two, and likewise $C$ to $D$. These are different trees. Each endpoint in the first tree has a different rooted half from either endpoint in the second. Suppression of the attachment point gives the same ordinary half in $A,C$ and in $B,D$, respectively. The two full ordinary subset polynomials agree, so (10) agrees as well. This can be checked directly on the $256$ subsets using [check.py](check.py). Nevertheless, $(W_2,W_3)=(3,8)$ occurs on $480$ of $40320$ orders in the first tree and none in the second. Even the balanced product together with the two individual ordinary half laws is insufficient as a general replacement for the joint law.

### 8.3 Why signed mixtures can need products

Here is a sharp distinction for a family with four leaves. Fix a cherry of pendant lengths $a,b>0$ and let the opposite cherry have pendants $u\le v$ and joining edge $h-u-v>0$, for fixed $h$. The total is $L=a+b+h$. For the one-order law use the equivalent coordinates $(W_2,L-W_3)$ and write $R_{u,v}(f)$ for twelve times the expectation of a test $f$. Enumerating the unordered first pair and the last leaf gives
$$
 \begin{aligned}
 R_{u,v}(f)&=B_f(u)+B_f(v)+f(u+v,a)+f(u+v,b),\\
 B_f(p)&=f(a+b,p)+f(a+h-p,b)+f(a+h-p,p)\\
       &\qquad +f(b+h-p,a)+f(b+h-p,p).
 \end{aligned}
$$
For mixtures on this family, the observed law is therefore determined by the pooled histogram of $u,v$ and the histogram of $u+v$. Conversely the last pendant gives the first histogram after removing the known contributions from $a,b$. Testing the first coordinate then gives the second after subtracting the two known $B_f$ contributions. Both inversions are linear on signed mixtures, since the mass is itself observable.

Take $a=b=1$ and $h=7$. Use the uniform distribution on each of the following triples of pairs
$$
 \{(2,2),(3,3),(1,4)\},\qquad \{(2,3),(1,3),(2,4)\}.
$$
The two histograms agree. The six trees are distinct since the two cherries and the central length determine each tree. The coefficient of $xz^2$ in the correction in (20) counts leaves at depth two from the midpoint minus pendants of length two. The contributions summed over the first triple equal $1$, and over the second equal $0$. Thus the linear inclusion for arbitrary signed vectors fails even for the full one-order law on assembly columns. For two leaves the sole length is observed. For three leaves the expected correction is determined by the marginal histogram of the omitted pendant, since the centroid is the center of the star. Four is therefore minimal for this failure of the correction. [Lin, Theorem 5.7](https://arxiv.org/abs/2612.02091) gives different mixtures with the same observed law, including a three-leaf example. Our distinction concerns the expected centroid correction itself.

On the entire fixed-$a,b,h$ family, products of two record probabilities suffice for arbitrary signed vectors of finite support. Indeed the two linear tests recover $g(u)+g(v)$ and $f(u+v)$ on a column. For any target pair $(u_0,v_0)$ take indicators at $u_0$ and $u_0+v_0$ respectively. Their product is zero except on that pair, where it is $1+{\bf1}_{u_0=v_0}$. This proves a sharp bound of two for this family. [Quartets.lean](Quartets.lean) verifies the two inversions, isolation by products, and the obstruction on the explicit table. [quartets.py](quartets.py) independently forms all records from the six edge lists. The column ranks over the rationals are five for one order and six for two independent orders on the same sampled tree.

## 9. Formal verification and scope

The formal proof is included in [EvansLanoue.lean](standalone/EvansLanoue.lean). It imports Mathlib and contains all intermediate arguments. Its final declaration is the affirmative statement from the [Left to Solve problem](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths), formalized by @cenyejinxi. The two graphs have separate vertex types. The hypotheses require finite trees with at least two leaves, positive lengths on edges and no degree-two vertex. The probabilities are the push-forwards of uniform laws on bijections from initial segments of the natural numbers to the leaf sets. No equality of leaf counts is assumed.

The proof first relates spans defined by the infimum of connected subgraphs to sums over separating edges, then transports equal probability laws to integer-weighted split systems. The two induction steps in [VertexStep.lean](VertexStep.lean) and [BalancedStep.lean](BalancedStep.lean) are assembled in [Reconstruction.lean](Reconstruction.lean). The graph argument recovers the internal vertices and adjacency from the split correspondence. Thus the formal conclusion is an isomorphism of graphs preserving all edge lengths. The separate files [RealSplits.lean](RealSplits.lean), [ArmCounts.lean](ArmCounts.lean) and [SignedKernel.lean](SignedKernel.lean) handle real split alignment, actual count vectors and signed interpolation.

A local build used Lean 4.33.1. The standalone proof compiled without warnings and its declarations passed kernel replay against the imported library. The main theorem's reported dependencies are propositional extensionality, classical choice and quotient soundness. The written exposition uses equivalent ordinary-tree arguments in places where the code works with compatible families of leaf splits. The formal check applies to the Lean declarations. The claims about the minimal sizes of the examples also use the elementary arguments given in Section 8. This is an alternative proof. We make no claim of priority or peer review.
