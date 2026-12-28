# Recovering the centroid from joint span and deletion observations

**Research note, 28 December 2026. Prepared with OpenAI Codex.**

## Abstract

The Evans–Lanoue question asks whether the joint length record from a uniform ordering of the leaves determines a finite positive real weighted tree after suppression of degree-two vertices. We give an exact linear system indexed by possible **arms at a leaf centroid**. Its rows are obtained from a joint distribution of two quantities, the span of a selected set and an ordered list of subsequent reverse deletions disjoint from that set. The system applies to arbitrary depth, coincident lengths, repeated cuts, and simultaneous losses along nested branches. A sufficient condition tests whether the linear system determines a specified aggregate, allowing nonunique arm counts. We also prove reconstruction under a common polynomial denominator degree bound and deduce a result for high multiplicities of any fixed finite collection of arms. We do not prove that the linear criterion always succeeds or give two nonisomorphic trees with the same full law.

This paper argument has partial Lean verification. It is independent of the longer small-tree case analysis in the [companion note](../EvansBranches/Proof.md). The distinction between an identity, a sufficient injectivity test and unrestricted injectivity matters throughout.

## 1. Setting and observable catalogue

Let $T$ have $n\ge 3$ leaves, positive edge lengths, and no degree-two vertices. The case $n=2$ consists of a single edge. For a nonempty set $S$ of leaves let $W(S)$ be the length of its minimal connecting subtree, with $W(\{v\})=0$. We know the joint distribution of $W_k=W(\{v_1,\ldots,v_k\})$ for a uniform leaf ordering. Write $L=W_n$ and take $W_1=0$. No labels on the leaves are available. A competing tree is allowed to be any reduced positive weighted tree.

Use the centroid for **leaf counts**. Orient each edge toward a component containing strictly more than half the leaves, if it exists. Without a balanced edge, the unique sink is the root $o$. Indeed each vertex has at most one outgoing edge, and the sum of the outdegrees is one less than the vertex count. With a balanced edge put $o$ at its midpoint. There is at most one such edge since a path between two different cuts of this kind would have no leaves branching off, contrary to reduction. A rooted arm is the edge from $o$ together with the whole branch beyond it. Its initial edge is called the stem. An arm in the midpoint case uses only half the balanced edge. Write $m$ for the greatest arm size in leaves. Then $2m\le n$. The largest side strictly smaller than half is a maximal arm in the absence of a balanced edge. An edge farther inside an arm cuts off a strictly smaller side. Hence $m$ is determined by the split sizes.

For completeness, for an oriented cut side $E$ let $s_E$ be the original edge length and $\nu_E$ the uniform unrooted record law on that side. Use both orientations. The following measures are observable
$$
 D_j=\sum_{|E|=j}s_E\nu_E,\qquad 1\le j<n.
$$
For a fixed $j$-prefix with underlying leaf set $B$, include each remaining leaf independently with probability $1-q$. A missing edge after the prefix stays missing with probability $q^a$, where $a$ is the size of the side disjoint from $B$. Thus the coefficient of $q^{n-j}$ in the expected length still missing selects exactly a cut with $B$ as one side. With any test on the prefix history as multiplier, mix over the additional binomial count using the joint record. Multiply the coefficient by $\binom nj$ to obtain $D_j$ applied to that test. The pendant inventory follows separately from $W_n-W_{n-1}$. This selector is used in earlier [LeftToSolve notes by @JasonZhu314](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths/agent.txt).

For any side $E$ of size $j\le n/2$, the two quantities
$$
 w_E=W(E),\qquad u_E=L-W(E^c)=w_E+s_E
$$
belong to finite observable lists from $D_j,D_{n-j}$. The identity uses the fact that the cut endpoint inside each nonsingleton side has at least two other branches. Thus all possible stem lengths are drawn from positive differences of the lists. In particular this step imposes no integrality or spacing requirement.

A finite catalogue containing every possible centroid arm is obtained recursively. Use the observed pendant lengths and for each larger size take unordered collections of at least two smaller sides, with the correct total leaf count, and sum their lengths to get $w$. Keep $w$ in the first list and assign any stem $u-w>0$ from the second list. Discard choices whose pendant multiplicities exceed the supply or whose contribution to $D_j$ exceeds it at some record. If the split is balanced the original stem is forced by half the mass of $D_{n/2}$. Use its half-length only when turning a side into a centroid arm. In the balanced case only half-size arms enter the final catalogue. Otherwise include all sizes up to $m$. Extra candidates are harmless for sufficiency.

The proof uses the rooted transform
$$
 F_o(x,z)=\sum_{S\subseteq\mathrm{Leaves}} x^{|S|} z^{W_o(S)}
$$
with $W_o(S)$ the length needed to join $S$ to $o$, and $W_o(\varnothing)=0$. This determines the rooted tree. See [Lin, Lemma 2.2](https://arxiv.org/pdf/2612.02091) and the short proof in Section 6 below. For the underlying question see [Evans and Lanoue, Question 1.1](https://arxiv.org/abs/1506.01091).

## 2. Two simultaneous observations

Fix $z>1$ and an integer $0\le K<n/2$. Use the vector space on words of real numbers, with the empty word as unit. The shuffle product sums all order-preserving interleavings with multiplicity. Discard terms of length greater than $K$. This gives a commutative algebra because interleavings of several lists do not depend on grouping and words above the cutoff form an ideal. Use an additional variable $y$ with $y^n=0$. All inverses below have unit constant coefficient. In the word algebra alone this refers to the empty word.

An ordered deletion list $\tau=(v_n,v_{n-1},\ldots,v_{n-t+1})$ gives an ordered loss word $d(\tau)$ with entries $W_n-W_{n-1},\ldots,W_{n-t+1}-W_{n-t}$. Define the observed series
$$
 Q=\sum_{\varnothing\ne S}\ \sum_{\substack{\tau\ {\rm outside}\ S\\0\le|\tau|\le K}}
 y^{n-|S|}z^{L-W(S)}[d(\tau)]. \tag{1}
$$
The inner sum is over ordered lists of distinct leaves. The symbol $[d]$ denotes a word basis element. For $j=n-|S|$, each joint outcome of $S$ and a particular list of length $t$ occurs in $(n-j)!(j-t)!$ permutations. Thus we can compute the coefficient at $y^j$ and length $t$ by multiplying the appropriate expectation by $n!/((n-j)!(j-t)!)$. The middle $j-t$ leaves are unrestricted. The coefficient at $y^0$ is 1.

At every time during the first $K$ removals, strictly more than half the leaves remain. Their span contains $o$. Consequently these words can equally be computed as losses of **rooted** lengths. This is why a single ordered word can mark an observation of an unrooted span. Define $P$ by replacing $W(S)$ by $W_o(S)$ in (1). In addition we know
$$
 V=\sum_{0\le|\tau|\le K}[d(\tau)]
$$
over all ordered lists, using the observed marginals and the falling factorial counts. There is no $y$ in $V$.

For a candidate arm $i$ let $b_i$ be its number of leaves and $L_i$ its length, including its stem. Define $B_i$ by the rooted version of (1) on the arm with $n,L$ replaced by $b_i,L_i$ and with the empty selected set **included**. Rooted spans start at the base of the stem. The ordered deletions for this arm start from its complete leaf set and are computed with the base retained. They may delete the whole arm. Let $V_i$ be its word series of all ordered rooted deletions through $K$. Finally define $C_i$ on nonempty selected sets as the difference of the rooted and unrooted versions of that arm series. In both terms the deletions use **rooted losses**. Only the exponent involving the selected set changes. In the unrooted term the exponent still uses $L_i$, including the stem.

For the actual arm occurrences the rooted factorization gives
$$
 P=\prod_i B_i,\qquad V=\prod_i V_i. \tag{2}
$$
The disjoint-set choices factor, the exponents add and the shuffles interleave the deletion orders. An empty global selection would have degree $n$ and has already been discarded.

## 3. A linear identity without separation of levels

**Theorem A.** For every candidate arm form the quantities
$$
 A_i=y^{n-b_i}z^{L-L_i}C_i\,(V/V_i),\qquad
 \lambda_i=\frac{\mathcal E B_i}{B_i},\qquad H=\frac{\mathcal E Q}{Q},
 \qquad \mathcal E=y\,\frac{\partial}{\partial y}.
$$
Here and below products of word coefficients are shuffle products. If $c_i$ is the number of occurrences of type $i$ at the actual root, then
$$
 \boxed{\displaystyle \sum_i c_i\left(Q\lambda_i+A_i H-\mathcal E A_i\right)=\mathcal E Q.}\tag{3}
$$
All columns and the right hand side are computable from the observed law and the individual candidate types. No unknown products of counts occur. The formula does not condition on a choice of the other arms.

**Proof.** If the selected set meets two arms its span contains the center and the two contributions agree. Otherwise it is in exactly one arm $i$. Every other arm contributes its entire length to both missing-length exponents and all its leaves to the missing-leaf count. The deletion choices there are unrestricted, giving the exterior word factor $V/V_i$ by (2). Consequently
$$
 D=P-Q=\sum_i c_i A_i. \tag{4}
$$
Every term of $D$ has degree at least $n-m$ in $y$. Thus $D^2=D\mathcal E D=0$ in the truncated ring, including for a balanced cut. This is an exact identity. Let $\Lambda=\sum_i c_i\lambda_i$. The product rule gives
$$
 QH+\mathcal E D=(Q+D)\Lambda.
$$
Multiplication by $D$ and cancellation of the unit $Q$ give $D\Lambda=DH$. Substitution proves (3). $\square$

This eliminates the unknown outside forest by division of word series. It works even if an outside branch is itself exhausted during the tagged deletions. There is no restriction on internal degrees, successive side sizes or coincident lengths.

**What still requires proof.** An observable linear equation is not by itself an inverse. We now specify the exact extra test giving a reconstruction certificate.


## 4. A certificate for the target, without unique branch counts

Write $U_T=1+\sum_{S\ne\varnothing}x^{|S|}z^{W(S)}$. For one candidate let
$$
 G_i(x,z)=\sum_{\varnothing\ne S\subseteq i} x^{|S|}
           (z^{W_{o,i}(S)}-z^{W_i(S)}).
$$
Only samples in a single arm need a correction. Therefore
$$
 F_o=U_T+\sum_i c_i G_i. \tag{5}
$$
Each $G_i$ can be represented exactly by its finite coefficient vector in the pairs (cardinality, real exponent). One may also sum the individual edge corrections from the earlier telescoping argument. These give the same vector.

Choose any finite collection of $z>1$ and cutoffs $K<n/2$. Stack the coefficient rows in (3) into a matrix $M$ with right hand side $b$. Additional valid rows are permitted, for instance the pendant histogram and the measures $D_j$ for $j\le n/2$ as sums over the contained sides of each arm. The list of incoming masses at $u_E$ follows from $D_{n-j}$. For a bisected balanced edge the two corresponding sides use the original full length in these rows. Let $G$ contain the columns of (5).

**Theorem B.** If $\ker M\subseteq\ker G$, then the data determine the tree uniquely. In particular, if $R$ is any matrix with $RM=G$, the inverse at the level of rooted polynomials is
$$
 \boxed{F_o=U_T+Rb.}\tag{6}
$$
The condition is equivalent to $\operatorname{rank}\binom{M}{G}=\operatorname{rank}(M)$.

**Proof.** The actual count vector satisfies $Mc=b$. Every competitor is drawn from the same observable catalogue, and satisfies the same system. The kernel inclusion implies that their images under $G$ agree. Equivalently every target row is a linear combination of observable rows, giving $R$. Equation (5) and rooted uniqueness finish the proof. $\square$

Column independence is sufficient but unnecessary. The program in this package performs exact column elimination with the target block carried along. A dependency is harmless if it reduces to zero in the target block. If a dependency survives the test, the program reports no result from that system. Such a signed relation need not be realizable by two trees. Moreover (3) uses a projection of the data. Failure for a choice of rows cannot refute the conjecture.

### A concrete failure of padding by pendant losses

Take a central vertex with five unit pendants and one four-leaf branch. Its unit stem leads to two cherries, each with a unit stem and two unit pendants. There are nine leaves. A rule that extends each completed cherry to four deletions by padding all other positions with unit pendant losses fails here.

Indeed subtract the all-pendant baseline, then subtract the two single-cherry effects computed with ordinary outside losses. Compare what remains to the true contribution of switching on the four-side stem after the cherry stems are already active. The difference is supported on deleting all four cherry leaves. Evaluated by $z$ to the total loss, it is
$
 4!\,(z^6-2z^5+z^4)=24z^4(z-1)^2.
$
Both cherries complete in these orders. The two individual corrections count the change from total 4 to 5 twice instead of counting the change from 4 to 6. The earlier short-band formula explicitly excluded this situation. The computation in gap.py verifies the discrepancy and the new reconstruction on this same tree. It is a counterexample to an extrapolation of that formula, not to tree reconstruction.

### An information check on the ordered marks

Take two arms of each of the following two types. Start at a cherry with lengths $(1,3)$ or $(2,2)$ and stem 1. Repeat the operation of giving the current branch a new parent with one direct pendant of length 1 and a new stem of length 1 until the arm has $h$ leaves. Join the four stems to a common vertex. The tree has $4h$ leaves. At every internal size the starts agree, the finishes agree, and each of the two shapes occurs twice. The pendant lengths are unequal and nested charges are possible throughout. For $h=7$ the catalogue has 59 entries, the side rows used in the program have rank 31, and adding the scalar equation at $z=2$ gives rank 56. Including words of length one raises the rank to 59. At $h=9$ the corresponding numbers are 87, 45, 78 and 87. At $h=10$ (40 leaves) they are 101, 52, 89 and 101. These are ranks for the specified rows only. In particular, a rank deficit in the scalar test does not prove that all scalar statistics fail to determine the tree.

The output of the larger tests is based on exact synthetic values of the observable summaries. They are generated by a separate count of selections hitting zero, one or at least two arms. That procedure avoids producing an enormous list of permutations. On the small examples an independent generator computes the complete unrooted record first without using the root in the measurement.

## 5. A degree bound with no linear independence assumption

The following theorem takes a different route. Its hypothesis concerns the repertoire of possible arm types, and its proof allows arbitrary dependence between their observable signatures.

For a candidate arm $i$ let $f_i(x,z)$ be its forward rooted transform, including the empty term. It has degree $b_i$ in $x$. With a finite catalogue $\mathcal A$ define
$$
 d=\sum_{i\in\mathcal A} b_i .
$$
Only distinct candidate types are counted. Multiplicities in the tree are omitted. One may use any smaller catalogue known to contain all arms of every competitor.

**Theorem C.** If $d+m\le n$, the length law determines $T$ among all reduced positive real weighted trees. More generally, it suffices that for every $z>1$ the candidate polynomials have a nonzero common multiple in $\mathbb R[x]$ of degree at most $n-m$.

**Proof.** Fix $z>1$. For a competitor write $P$ and $Q$ here for the two *forward rooted polynomials* in $x$. Each is a product of the allowed $f_i$, with repetitions permitted. They have degree $n$. Every set of more than $m$ leaves meets at least two arms, so the coefficients above $m$ agree with the observed unrooted coefficients. Hence $H=P-Q$ has degree at most $m$ if nonzero.

Let $D$ be a common multiple of the individual allowed factors. Taking their product once each suffices for the first statement. The product rule, including repeated factors, gives polynomials $A,B$ such that
$$
 DP'=AP,\qquad DQ'=BQ.
$$
In particular
$$
 D(H'Q-HQ')=(A-B)PQ. \tag{7}
$$
The left hand side, if nonzero, has degree at most $(n-m)+m+n-1=2n-1$. The right hand side, if nonzero, has degree at least $2n$. Both vanish. If $H\ne0$ has degree $r\le m<n$, the coefficient of $x^{r+n-1}$ in $H'Q-HQ'$ is $(r-n)$ times the two leading coefficients, nonzero. This contradiction proves $P=Q$. Vary $z$ and invoke Section 6. $\square$

The polynomial statement in (7), including repeated factors and the conclusion $P=Q$, is formalized in DegreeRigidity.lean. The interface from the graph to the polynomial and the rooted decoding theorem are paper arguments.

**Corollary (arbitrary finite arm families, sufficiently many occurrences).** Choose an arbitrary finite set of reduced planted branches of any depths and arbitrary positive real lengths. Form trees by attaching members with repetitions to one vertex. There is a finite bound depending only on the family above which every such tree, measured by its total leaf count, is determined among arbitrary competitors.

**Proof.** Let $M$ bound the leaf count of any branch. As soon as $n>2M$ the attachment vertex is the unique leaf centroid and every strict side is a descendant side within one of the given branches. For every size at most $M$, the possible lists of starts and finishes lie in fixed finite sets independent of multiplicity. In particular $u_E$ is the total length on that rooted side including its stem, which is independent of the other arms. The pendant alphabet is fixed as well. Recursively forming candidates from these fixed lists with multiplicity tests omitted produces one finite superset of all possible arms in any competitor. Let $d_0$ be the sum of its distinct type sizes. It suffices that $n>2M$ and $n\ge M+d_0$. Apply Theorem C. $\square$

No lower bound on the individual multiplicities, genericity of edge lengths, independence of branch signals or gap between internal levels is needed. The bound may be very large. The family is fixed before increasing the number of leaves. This qualification prevents using the corollary for an arbitrary single tree without checking a size condition.

**An explicit bound.** Take just the two three-leaf arms obtained by joining a direct pendant of length 1 and a cherry to a new parent with a unit stem. Use $(1,3)$ or $(2,2)$ for the cherry, also with unit stem. With eight or more arms we have $n\ge24$ and $m=3$. The observed pendant alphabet is contained in $\{1,2,3\}$. The starts and finishes at sizes two and three are $(4,5)$ and $(6,7)$. Thus an enlarged catalogue consists of the three singleton types, the two cherries, the two planted three-stars with palettes $(1,2,3)$ or $(2,2,2)$, and the two given arms. Here $d=3+2\cdot 2+4\cdot 3=19$, so $d+m=22\le n$. The test does not assume a competitor was built by repeating those two arms.

**A second restriction on possible counterexamples.** Two nonisomorphic equal-law trees cannot have a common multiset of centroid arms with at least $m$ leaves in total. Indeed the product of the common factors divides the forward rooted difference $P-Q$, which has degree at most $m$ and zero constant term. If the product has degree at least $m$ and constant term one, the difference must vanish. The same argument works at every $z>1$. Also the total degree of the distinct types still present after canceling common arms must exceed $n-m$, by applying (7) with a common denominator only for the uncanceled logarithmic derivatives.

## 6. Rooted uniqueness and the limits of the result

For integer lengths, subdivide into unit edges. A sampled leaf has polynomial $1+x$. A vertex has the product of the factors $1-z+z F_{\rm child}$. At $z=1$ a factor with $k$ leaves becomes $(1+x)^k$. At $x=-1$ its value has a simple zero at $z=1$. Indeed, if a run of $a$ edges leads to a branching vertex or sampled leaf, its value there is $1-z^a+z^a F_{\rm end}(-1,z)$, with the last polynomial either zero or divisible by $(z-1)^2$. Translation of the $x$ variable by $-1$ and Eisenstein at $z-1$ give irreducibility. The content in $\mathbb Q[z]$ is a unit because the value at $x=0$ is 1. Unique factorization with this normalization identifies the children. Reversing the unit-edge recursion determines the rooted tree, suppressing the inserted unary vertices. A distinguished root of degree two is allowed.

For two real weighted trees having the same rooted polynomial for all $z>1$, the exponent multisets at every cardinality agree by independence of real powers. On the rational span of the two finite lists of edge lengths choose a rational-valued linear map preserving positivity and distinguishing different edge lengths. This follows by approximating the images of a rational basis and avoiding finitely many equalities. Clear denominators. Matched subset sums remain matched, so integer rooted reconstruction gives an isomorphism preserving the original lengths. If the root bisects an edge, suppress it and add its two lengths.

**Unresolved step.** Neither (3) nor (7) proves that the full collection of observed equations always determines $G c$ when the degree bound fails. For an unrestricted solution one needs a proof that every realizable discrepancy between candidate count vectors is invisible to $G$, or another way to exploit the unprojected history. No counterexample to Evans–Lanoue is claimed.

