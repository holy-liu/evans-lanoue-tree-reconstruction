# Terminal losses and the reconstruction of real weighted trees

Working draft · 28 December 2026 · prepared with OpenAI Codex

## Scope

Let $T$ be a finite tree with positive real edge lengths, at least two leaves, and no vertices of degree two. Write $W(A)$ for the length of the minimal subtree spanning the nonempty leaf set $A$. We observe the **joint law** of $W_i=W(\{\lambda_1,\ldots,\lambda_i\})$, $2\le i\le n$, for a uniform permutation of the leaves. Set $W_1=0$ and $L=W_n$. All uniqueness statements compare with **arbitrary** reduced positive weighted trees. The comparison tree is not given the original shape, degrees or edge lengths.

This note gives partial results on [Evans and Lanoue, Question 1.1](https://arxiv.org/pdf/1506.01091) and [Lin, Question 1.2](https://arxiv.org/pdf/2612.02091). Theorem 1.10 of Evans and Lanoue concerns combinatorial caterpillars with unit edges. Theorem 3 here concerns reduced trees with arbitrary positive real lengths. No priority claim is made.

* **Theorem 1.** Every tree of combinatorial diameter at most four is determined. In particular there is no parity, multiplicity or genericity restriction on the positive lengths. A further version applies to a tree with two central hubs and a balanced central edge.
* **Theorem 2.** At arbitrary depth, suppose all smallest internal sides have the same stem length. If any pendant multiset on such a side occurs only once among them, the tree is determined. The common stem need not be known. The proof also gives a test for some unequal stems.
* **Theorem 3.** Every weighted caterpillar is determined, with arbitrary positive real lengths and no degree parity restriction. In particular, the competing tree need not be assumed to be a caterpillar.
* **Theorem 4.** For each $2\le j<n/2$, consider all sides with $j$ leaves. Suppose at each such size either the lengths $W(E)$ are pairwise distinct or the lengths $W(E)+s_E$ are pairwise distinct, with either choice allowed independently at each size. Then the tree is determined. The stem lengths $s_E$ may repeat at and across levels of an arbitrarily nested tree.
* **Theorem 5.** The largest strict internal size is exempt from the distinctness condition in Theorem 4. More generally one may leave that whole level as a mixture whenever all smaller inventories can be identified. With common pendant length one may leave an entire band from size $a$ to the largest strict size $m$ as mixtures when $m-a<b$, where $b$ is the smallest internal size and all inventories below $a$ have been identified. In particular this applies with no inventory requirement beyond the pendants when $m<2b$.
* **Theorem 6.** Every reduced tree on at most **ten leaves** with arbitrary positive real lengths is determined.
* **Corollary.** All trees with at most five internal vertices are determined, with arbitrary degrees and positive lengths.

Theorems here are paper arguments. Sections 1–4 develop the deletion statistics. Section 5 treats paths of internal vertices. Sections 6–8 prove the corollary and Theorem 4. Section 9 gives the aggregate identity behind Theorem 5. Sections 10–11 prove Theorem 6. Lin's Theorem E.3 gives the small-leaf result through six leaves. The arguments below do not require assuming that result. The [verification guide](README.md) specifies which algebraic steps have Lean proofs.

## 1. Basic observables

An oriented side $C$ is one set of leaves cut off by an edge, with edge length $s_C$. Include both orientations. A pendant length is $p_i$. For $n\ge3$ the final loss $W_n-W_{n-1}$ is the length of the last pendant, so the entire pendant multiset is known. For $n=2$ the single edge is read directly. All following arguments assume $n\ge3$.

**Side measures.** The law determines the unnormalized measure
$$
 D_j=\sum_{|C|=j}s_C\,\nu_C,
$$
where $\nu_C$ is the uniform length history on the span of $C$. Indeed fix an ordered $j$-prefix with set $B$, and independently add each remaining leaf with probability $1-q$. The conditional expectation of the length still missing is a polynomial in $q$. Each edge missing after the prefix contributes $s q^k$ where $k$ is the size of its side opposite the prefix. The coefficient of $q^{n-j}$ selects just an edge whose entire opposite side is the complement of $B$, hence selects $B$ as a side. The conditional averaging can be done after multiplying by any prefix statistic, using binomially many further positions of the uniform permutation. Multiplication by $\binom nj$ gives $D_j$. Put $S_j=D_j(1)$. In particular which split sizes occur is known.

**Disjointness.** Give each leaf an independent uniform clock on $[0,1]$. Put $X(t)=\sum_C s_C {\bf1}_{C\ \mathrm{unhit\ at}\ t}$. This is $L-W$ when at least one leaf has arrived and $2L$ otherwise. Thus joint moments are observable by mixing the known record law over the numbers and times of arrivals. For $t<u$, the summand for $C,D$ in the second moment has factor
$(1-t)^{|C\setminus D|}(1-u)^{|D|}$. The coefficients are unique since the time region has interior. Let $M(a,b)$ denote the coefficient of exponents $a,b$ and $J(a,b)$ the sum of $s_Cs_D$ over ordered disjoint sides of sizes $a,b$. For $a,b,c>0$ with sum $n$, compatibility of two tree splits gives
$$
 M(a,b)=J(a,b)+J(c,b),\qquad
 2J(a,b)=M(a,b)+M(b,a)-M(a,c).
$$
Indeed, nondisjoint contributing sides must have $D\subsetneq C$, and replacing $C$ by its complement gives the second term. The alternative that the union is the whole tree is excluded by $c>0$.

Sides of size $j<n/2$ are disjoint if distinct. Hence the sum of the squared stems at that size is $S_j^2-J(j,j)$. In particular a size with a unique side is recognizable. For $i<j<n/2$, the difference $S_i S_j-J(i,j)$ is the weight of nested pairs. Its vanishing rules them out in every competitor. A balanced split, when present, is unique and its length is $S_{n/2}/2$.

**Marked pendants.** For any function $f$ on the finite pendant inventory set
$$
 B_j=\sum_{|C|=j}s_C\sum_{i\in C} f(p_i),\qquad P=\sum_i f(p_i).
$$
Force a uniformly chosen leaf $v$ to be last, give the other leaves independent clocks and multiply $X(t)$ by $n f(p_v)$. This is observable since $p_v$ is the final loss. The coefficient of $(1-t)^j$ is
$P S_j-B_j+B_{j+1}$, because an unhit side containing $v$ has one fewer ordinary clock. Starting from $S_0=B_0=0$ recovers the marked totals.

The first-moment selector, the disjoint-pair formula and the pendant recursion are due to earlier public work by @JasonZhu314 in the [problem notes](https://lefttosolve.com/p/evans-lanoue-tree-from-random-subtree-lengths/agent.txt). We use them as starting points.

## 2. A rooted reconstruction tool

For a rooted tree use $F(x,z)=\sum_A x^{|A|} z^{W(A\cup\{o\})}$, with empty term 1 and root $o$. Here the leaves of the branches are the sampled leaves. We recall why this determines the rooted tree up to suppressing unmarked unary vertices, allowing a distinguished root of degree two. See also [Lin, Lemma 2.2](https://arxiv.org/pdf/2612.02091).

For integer lengths subdivide into unit edges. A root with children has the product of factors $1-z+zF_{\rm child}$, and a sampled leaf has polynomial $1+x$. A factor with $k$ leaves becomes $(1+x)^k$ at $z=1$. Evaluated at $x=-1$ it has a simple zero at $z=1$. Indeed a run of $a$ edges to the next branching vertex or leaf gives $1-z^a+z^a F_{\rm end}$, and the last transform at $x=-1$ is zero or divisible by $(z-1)^2$. Translating $x$ by $-1$ and applying Eisenstein at $z-1$ gives irreducibility. Content is a unit since at $x=0$ each factor equals 1. Unique factorization recovers all factors with this normalization, hence all child transforms recursively.

For real lengths, equality for all $z>1$ matches the finite multisets of exponents at each cardinality by independence of exponentials. On the rational linear span of the two finite lists of edge lengths, choose a rational-valued linear map preserving positivity and distinguishing all distinct edge lengths, by rationally approximating the images of a basis. Clear denominators. All matched sums remain equal, and the recovered integer-edge isomorphism remains valid for the original lengths.

Write $U_T=1+\sum_{A\ne\varnothing}x^{|A|}z^{W(A)}$. It is observable from the marginal laws. For a cut into two sides $A,B$ with stem $s$, let $F_A,F_B$ be the rooted polynomials at its endpoints after the cut, and $U_A,U_B$ the unrooted ones. Then
$$
 U_T-U_A-U_B+1=z^s(F_A-1)(F_B-1). \tag{1}
$$
Thus knowing the full pendant palette on a star side, its stem and the unrooted law on the opposite side gives the whole tree. The star supplies both its transforms and division gives the opposite rooted transform. A star with two leaves is understood before suppressing its attachment.

## 3. Terminal stars at arbitrary depth

Let $b$ be the smallest size of an internal side, so $2\le b\le n/2$. With no internal edges we already have the pendant inventory of a star. Every $b$-side $E$ is a star rooted at the cut endpoint. Otherwise there is a smaller internal side. Put
$$
 x_E=\sum_{i\in E}p_i,\quad s=s_E,\quad U_E=x_E+s=L-W(E^c).
$$
Record deletions from last to first, with $Z_i=W_{n-i+1}-W_{n-i}$. In the first $b$ deletions the only departure from ordinary pendant losses is that, upon deleting exactly such an $E$, the last of the $b$ losses includes $s$. This follows from the minimum size of a side that can be exhausted. The assertion includes the case $2b=n$.

### A third moment and an observable equal-stem test

For $r=1,2,3$ write $M_r=\sum_E s_E^r$. The first two are known from Section 1, using two copies of the balanced stem when necessary. Put
$$
 K=\binom nb\,\mathbb E[Z_b^3-Z_1^3].
$$
Ordinary sets cancel by exchangeability. For a terminal star, averaging over its last pendant gives
$$
 bK=3 B_b(p^2)+3\sum_E s_E^2x_E+bM_3,
$$
where $B_b(p^2)$ denotes the mark $f(p)=p^2$. Moreover
$\Delta=\sum_E s_E(U_E^2-x_E^2)$ is observable using $D_{n-b}$ and $D_b$ respectively. Hence
$$
 (2b-3)M_3=2bK-6B_b(p^2)-3\Delta. \tag{2}
$$
In particular, $M_3-2aM_2+a^2M_1=\sum_E s_E(s_E-a)^2$ tests whether every stem equals $a=M_2/M_1$. The test constrains all competitors. Also $(M_1^3-3M_1M_2+2M_3)/6$ is the third elementary symmetric function, so positivity detects whether there are at most two minimal sides. With at most two, the first two moments give the count and the unordered stem lengths.

### Recovering a marked deletion law

Fix the first $n-b$ history and use counts of ordered permutations. Its last length determines the total drop $U$. If the stem is common within this total-drop class and known to be so for competitors, write it as $s$. Fix the other $b-2$ losses and vary slots one and $b$ in the reverse record. The observed array has the form
$$
 A(u,v)+F(u,v-s).
$$
Both arrays before translation are symmetric in the two slots. $A$ is the contribution of ordinary deletions. $F$ counts star cases with the unshifted pendant values. If two such decompositions agree, the difference $D$ of the two signal arrays satisfies $D(u,v)=D(u-s,v+s)$ by swapping slots and then using symmetry of $D$. Finite support and $s>0$ imply $D=0$. This step is formalized in LeafFiber.lean.

Thus we know the joint counts of each star palette and the opposite history. Each actual star contributes $b!(n-b)!$ permutations after summing all those rows for its palette and total, so a unique occurrence is identifiable. Equation (1) proves Theorem 2. No bound on the number of levels outside the recovered star is needed.

One extension to unequal stems works for $b>2$. At each fixed $U$ the contrasts $Z_b-Z_1$ and $Z_b^2-Z_1^2$ give, after multiplying by $\binom nb$, the sums of $s$ and $(2U/b)s+(1-2/b)s^2$ in that class. Thus the $s$-weighted conditional mean of $x_E=U-s$ is known. Its global weighted second moment is known from $D_b$. Equality of this moment with the sum of squared conditional means times class masses forces the common-stem property separately at every $U$. The same inversion then applies within classes.

## 4. Adjacent deletion windows

Suppose all internal sides strictly smaller than half the tree are pairwise disjoint (with equality of sides excluded). This condition is observable by Section 1. If there is no balanced edge, orient the tree to its leaf centroid, obtained by following any branch with more than half the leaves until none exists. All its proper internal branches must be stars, since a deeper internal edge would give nested strict sides. If a balanced edge exists, orient each half away from the central edge. On either side we again have a hub with direct pendants and terminal stars. A direct pendant is not counted as a star. We first recover the unordered inventory of the strict stars, without assigning them to the two hubs.

Work upwards through the occurring strict internal sizes $k$. For steps of length $k$ and $k+1$, suppose the number of leaves left after the longer window exceeds the largest strict size in the one-hub case, or exceeds half the number of leaves in the balanced case. Thus the remaining span still contains the hub or both hubs. For this it suffices to require $2k+2\le n$ in the one-hub case and $k+1<n/2$ in the two-hub case.

The record reports the pendant length at each deletion plus the stem of a star if its last leaf has just been deleted. Count ordered deletions, without division by the number of orders. At each window length subtract the baseline where only the already reconstructed smaller stars carry stem shifts. This baseline is determined by their inventory and the total pendant multiset. Denote the resulting short array by $D(R,m)$, where $R$ is an ordered list of $k-1$ values. Write $G(R,m,y)$ for the longer difference.

Define $C(R,p,s)$ as the count of ordered lists of all leaves of a $k$-star with ordered pendant lengths $(R,p)$ and stem $s$, summed over such stars. Set
$$
 T(R,m,p)=\sum_s C(R,p,s)
   \left({\bf1}_{m=p+s}-{\bf1}_{m=p}\right).
$$
The short record satisfies $D(R,m)=\sum_p T(R,m,p)$. Let $q_R(y)$ be the total count of pendants of length $y$ minus the multiplicity of $y$ in $R$. Then
$$
 G(R,m,y)=N(R,m,y)+q_R(y)D(R,m)-T(R,m,y). \tag{3}
$$
Indeed, if a $k$-star completes by time $k$, the outsider at time $k+1$ has $q_R(y)-{\bf1}_{p=y}$ choices. All other new shifts occur at step $k+1$ and their contribution $N$ is symmetric in the first $k$ slots. This includes a possible $(k+1)$-star. No smaller group can also complete in a list of length $k+1$ containing an entire new group, by disjointness and the minimum size two. A baseline term with an impossible $R$ contributes zero.

Subtracting (3) from $q_RD$ and swapping the first slot with slot $k$ therefore recovers
$$
 T((a,R'),m,p)-T((m,R'),a,p).
$$
For a nonconstant palette, place a smaller entry $a$ first and a larger entry $p$ last and take $m=p+s>p$. The second term vanishes, so $C((a,R'),p,s)$ is read exactly. This recovers the multiplicity of that palette and stem by dividing by the product of factorials of the pendant multiplicities. For a constant palette $p^k$, take $a=p$ and $m=p+s$. The swapped term is a negative diagonal total from the already known nonconstant palette $\{m,p,\ldots,p\}$. Hence this case is also recovered. The argument allows coincidences between shifted values and unrelated pendant lengths. This is the finite-table injectivity proved in Window.lean.

### The last strict size

The longer window may fail only at $n=2k+1$ in the one-hub case or $n=2k+2$ with a balanced edge. Here there are at most two $k$-stars, by cardinality in the first case and one per half in the second. The shorter window is still valid. Their stems are known by Section 1. For equal stems (or a single star), invert the finite difference at each $R$ in the short array. Finite support makes translation minus identity injective.

For two unequal stems $s_1,s_2$, put $P_i(t)=\sum_{p\in E_i}\exp(tp)$ where pendants are counted with multiplicity. The last coordinate of the short difference tested by $\exp(tm)$ and divided by $(k-1)!$ gives
$$
 (e^{ts_1}-1)P_1(t)+(e^{ts_2}-1)P_2(t).
$$
The marked formula in Section 1 gives $s_1P_1(t)+s_2P_2(t)$. For each $t>0$ the ratio $(e^{ts}-1)/s$ increases strictly on $s>0$, for example by integration over $[0,t]$. Thus both pendant transforms are known, giving both palettes by independence of exponentials. This short-window calculation also applies to the minimum size $b$ with at most two sides whenever $b<n/2$, without the disjointness hypothesis on other sizes. If $b=n/2$ there is only the balanced internal edge, each half is a star and the same short-window formula includes its two orientations.

### Putting back a central edge

Without a balanced cut, the recovered stars and the pendants not in them describe the tree. With a balanced cut, contract it to a hub, obtaining a known tree $T_0$. The original assignments to the two halves are unnecessary. If the central length is $e$ and the two endpoint transforms are $P,Q$, then
$$
 F_{T_0,\rm hub}=PQ,\qquad U_T-U_{T_0}=(z^e-1)(P-1)(Q-1).
$$
Thus the full transform at the midpoint, for $t=z^{e/2}$, is known from
$$
 (1+t(P-1))(1+t(Q-1))=1+t(PQ-1)+(t^2-t)(P-1)(Q-1).
$$
Section 2 recovers the original rooted tree.

### A hub with an oversized star

Every reduced tree of combinatorial diameter at most four is either a single edge, a star, or has a vertex from which all leaves lie within two edges. If every branch there is strictly smaller than half, or one is balanced, the preceding construction applies. In the balanced case the strict sides are the other branches.

Suppose a branch has $a>n/2$ leaves, with $b'=n-a\ge2$. Every other internal branch at the hub has fewer than $b'$ leaves, as there are at least two other branches. Thus $b'$ is the largest smaller size and unique. Section 1 identifies the cut, its length and both unrooted side laws. The large side is a star, recognizable intrinsically after suppression by the first-moment test on its law for any internal cuts. There are at least three leaves on it. Its attachment must be its center. Indeed the only other possibility is an inserted vertex inside a pendant edge, which in the original tree would yield a second edge with smaller size $\min(a-1,b'+1)\ge b'$, contradicting maximality or uniqueness. Its pendant multiset is observable on that side, so (1) applies. This finishes Theorem 1.

A useful additional case is one central edge with unique largest smaller size $m<n/2$ and all remaining strict internal sides pairwise disjoint, each of size at most $m-2$. After removing that edge every other edge points to a terminal star away from its endpoint hub. Indeed, a branch whose smaller direction points toward the hub would have to include a whole central side of size at least $m$, contrary to the bound $m-2$. Disjointness then prevents nesting. Both hubs remain throughout all needed windows, and the same contraction formula finishes the proof.

## 5. Weighted caterpillars

Suppose deleting all original leaves once leaves a path of internal vertices, called the spine. We may assume $n\ge7$. A reduced tree on $n$ leaves has at most $n-2$ internal vertices by the degree sum. The direct argument in Section 6 for at most four internal vertices uses only Sections 1–4. See also [Lin, Theorem E.3 and Appendix J](https://arxiv.org/pdf/2612.02091) for the small leaf counts. A single hub or a spine of just one edge is covered by Theorem 1. There are at most two smallest internal sides. Both must be terminal stars, and if there are two then both endpoints of the spine have exactly $b$ leaves each. Section 3 recognizes the count among arbitrary competitors. The last paragraph on the short window in Section 4 recovers the palette and stem of each. If there is only one such side, (1) proves the result. For two with different $U$ values, $D_{n-b}$ already separates the two opposite laws and (1) applies.

### 5.1 Separating the other two-star cases

For identical stems but distinct palettes, use Section 3 to isolate either marked deletion law. For different stems at $b>2$ and common $U$, use the first and second loss contrasts **with any fixed opposite history as a multiplier**. For each star the two weights are $s$ and $[2U s+(b-2)s^2]/b$. The matrix is invertible, hence the two opposite laws are determined. In all these cases (1) applies.

If $b=2$ and $U$ agrees, a star with lengths $p\le q$ and stem $s$ has losses $(p,U-p)$ and $(q,U-q)$ in the two orders. Take the antisymmetric part on each opposite history row. In formal coordinates $e_x$ for $0<x<U/2$, extend by $e_{U-x}=-e_x$ and $e_{U/2}=0$. Its signal is $e_p+e_q$, since $p+q<U$. If the two signals are independent, both opposite laws are recovered. Here $p<U/2$ and if $q>U/2$ then $U-q>p$. A signal on two distinct coordinates identifies the palette up to common scaling of the vector, by the two positions and relative sign. A single-coordinate signal has $q=p$ or $q=U/2$. Thus the only proportional pair with unequal palettes has the form $((p,p),2h)$ and $((p,p+h),h)$ for $p,h>0$, up to interchange. Section 5.5 resolves this case. For instance, lengths $(1,1)$ with stem 2 and $(1,2)$ with stem 1 yield proportional contrasts at total 4.

We first treat two **identical** terminal stars in Sections 5.2–5.4. They may be arbitrarily far apart.

### 5.2 Tagging a sample with its actual pendant lengths

We explain how to recover the joint measure of a prefix history and the unordered pendant multiset of that prefix, for prefix sizes two and three. A tag refers to the original pendant length, including when a recorded loss exceeds it.

For an initial history of length $k$, condition on this history. If we know the distribution of the true pendants in each ordered suffix of length $r\le k$, we can recover the prefix multiset in law. Introduce independent commuting variables $X_p$ for the finitely many pendant lengths. Write $E(t)=\prod_{i}(1+tX_{p_i})$, a known inventory. For each underlying initial set, let $Y(t)$ be the same product over its complement. Then $[t^k]E(t)/Y(t)$ is its tag monomial. To compute the conditional mean of this expression, expand the reciprocal through degree $k$. Every term involves at most $k$ distinct complementary leaves, with repetitions of labels and powers permitted. The uniform ordered suffix gives the sums over all distinct $r$-tuples after multiplication by the falling factorial of the complement size. Group repeated indices together when evaluating products of sums. Hence every coefficient is determined. This argument uses $n-k\ge k$ here. In particular it needs the joint distribution of the unordered tags with the length history, not the assignment of the tags to positions.

For $r<b$ the suffix directly reports original pendants. For $r=b$ the inversion in Section 3 separates a symmetric background and a translated symmetric component and hence recovers all the true tags by undoing the shift. These calculations work with an arbitrary earlier prefix filter. Consequently we have the two-leaf tagged law in all remaining cases and the three-leaf tagged law if $b\ge3$.

Let $I=L-\sum_i p_i$ be the total internal length. The event
$$
 W_2-p_i-p_j=I
$$
holds exactly when the path between the two leaves uses every internal edge. This event occurs in the original caterpillar, and thus in every competitor. Positivity makes every such competitor a caterpillar too. Its two minimal sides must therefore be its two endpoints, with the same recovered palettes and stems.

### 5.3 A three-loss inversion when the two terminal cherries agree

Now $b=2$. Both terminal cherries have palette $(a,b_0)$ and stem $s$. Use $a\le b_0$ and write $U=a+b_0+s$. Work in a row with any fixed initial history filter on the first $n-3$ leaves and fixed total loss $U+c$ over the last three deletions. We use unnormalized masses with the six possible orders of each omitted triple given equal weight.

An omitted triple not containing a whole cherry contributes a fully symmetric array of true pendant losses. Indeed every three-side of a caterpillar with two terminal cherries consists of a cherry and its next singleton. This uses $n\ge7$. A triple containing a whole cherry has an extra leaf of length $p$. Either no further edge is lost and $c=p$, or it is a three-side and an additional stem of length $c-p$ is lost. No triple contains both cherries.

After multiplying the probability per triple by six, its six ordered loss records are
$$
 (a,b_0+s,c),\ (b_0,a+s,c),\quad
 (a,p,b_0+s+c-p),\ (p,a,b_0+s+c-p),\quad
 (b_0,p,a+s+c-p),\ (p,b_0,a+s+c-p).
 \tag{4}
$$
Coinciding records carry their multiplicities. The antisymmetric part in the first two slots gives the total mass $M$ of all the cherry triples. In particular, the difference at $(a,b_0+s,c)$ and its first-two exchange is $(1+{\bf1}_{a=b_0})M/6$. If $M=0$ there is nothing to correct.

Subtract $M$ copies of the normalized template (4) for $p=c$. Let $\mu$ be the actual distribution of the extra leaf among these triples, of total mass $M$, and $\eta=\mu-M\delta_c$. Apply three times the difference of last and first marginals to the residual. The symmetric background disappears, and (4) gives
$$
 K=R_{a+s+c}\eta+R_{b_0+s+c}\eta-\eta,\quad
 R_h\delta_x=\delta_{h-x}.
$$
This map is injective on finite signed measures. For a kernel element put $X(t)=\int e^{tx}\,d\eta(x)$ and $u=e^{t(a+s+c)},v=e^{t(b_0+s+c)}$. Then $X(t)=(u+v)X(-t)$ and $uvX(-t)=(u+v)X(t)$. The positive difference $(u+v)^2-uv$ forces $X(t)=0$ for all $t$. Recover $\mu$, subtract its actual templates and restore uniform orders of $(a,b_0,p)$. Thus the true three-leaf tags are recovered even when an adjacent singleton causes a further lost edge.

### 5.4 Recovering all positions on the spine

Write the coordinate of leaf $i$'s attachment as $d_i\in[0,I]$, measured from either endpoint. Introduce formal positive variables $z,t$ and the two transforms
$$
 A=\sum_i (zt)^{p_i}t^{d_i},\qquad
 B=\sum_i (zt)^{p_i}t^{I-d_i}.
$$
These finite real-exponent polynomials form part of an integral domain, for example by lexicographically ordering exponent pairs and taking the leading term. The tagged pair law determines $AB$. The diagonal contributes $\sum_i(zt)^{2p_i}t^I$ and each unordered pair contributes
$$
 (zt)^{p_i+p_j}(t^{I+D}+t^{I-D}),\qquad D=W_2-p_i-p_j.
$$

To get $A+B$, use triples with $W_3-\sum p_i=I$. Such triples contain both ends. Compute
$$
 H=\sum_{\text{such triples }C} z^{\sum_{i\in C}p_i}
       \sum_{\{i,j\}\subset C}t^{W(\{i,j\})}
$$
from the tagged joint law by multiplying by $3\binom n3$. Subtract the known contribution of triples made entirely from the two endpoint groups. Let $E(z)$ denote the pendant polynomial at one endpoint, the same at both, and $M(z)$ that of all interior leaves. On the remaining triples there is one leaf from each endpoint and one from the interior. The pair of endpoints contributes $t^I E(zt)^2 M(z)$. The other two pairs together give
$$
 E(z)E(zt)\,[A+B-2E(zt)(1+t^I)].
$$
All other quantities are known, and the multiplier is nonzero. The sum and product determine $\{A,B\}$ as an unordered pair. In $A$, the exponent pair $(p,p+d)$ specifies a pendant length and a position, with the coefficient giving multiplicity. Every internal vertex carries at least one pendant because degree two is excluded. Thus the successive gaps of the positions give the spine edges. Interchanging $A,B$ is just reversal. This settles the identical-end case.

### 5.5 Different end cherries with proportional signals

We now resolve the remaining case from Section 5.1. Write $A=(p,p)$ with stem $2h$, $B=(p,q)$ with stem $h$, $q=p+h$, $h>0$. These names designate the two known minimal sides in either tree. Initially we do not assume the competitor is a caterpillar. Use the difference convention $\delta f=f-f'$ for two trees with equal laws.

**One missing coefficient per distance.** For each distance $w$ let $P_w(X)$ be the sum of $X_{p_i}X_{p_j}$ over unordered pairs at distance $w$. Let $H_A(w)$ count such pairs disjoint from $A$, and similarly for $B$. For each initial pair count every ordered pair of distinct remaining leaves as the reverse suffix, recording its losses. This array at fixed $w$ is observed by multiplying the joint probabilities by $\binom n2(n-2)(n-3)$. The difference between entries $(p,p+2h)$ and $(p+2h,p)$ gives $2H_A(w)+H_B(w)$. Ordinary suffixes cancel, and the other order of $B$ gives $(q,q)$.

For a fixed initial pair let $Y_1,Y_2$ be the first two elementary symmetric polynomials in the marks of the remaining leaves and let $E_1,E_2$ refer to all leaves. The true pair tag is
$
 E_2-E_1Y_1+\sum_{\rm remaining} X_{p_i}^2+Y_2.
$
After summing at distance $w$, the first three terms are known from the inventory, pair counts and single last losses. For the final term take the observed product of the two loss marks summed over ordered suffixes and divided by two. Introduce marks also for loss values outside the pendant inventory. To turn the observed product sum into $\sum Y_2$, the required corrections per omitted $A$ and $B$ are, respectively,
$
 a^2-ac,\qquad ab-(ac+b^2)/2,\qquad
 a=X_p,\quad b=X_q,\quad c=X_{p+2h}.
$
The correction is needed once per disjoint initial pair for each of the two cherries. Since $\delta H_B=-2\delta H_A$, subtraction yields
$
 \delta P_w(X)=\delta H_A(w)(X_p-X_q)^2. \tag{5}
$

At $w=I+p+q$ the coefficient of $X_p^2$ must vanish for every tree, since the internal part of a path cannot exceed $I$. Thus at this distance the entire polynomial agrees. In the given caterpillar the $X_pX_q$ coefficient is positive, by taking the $q$ at $B$ and a $p$ at $A$. This forces a path containing every internal edge also in the competitor. Both trees are therefore caterpillars, and $A,B$ are their respective ends.

**A reciprocal identity.** Orient each spine from $A$ to $B$ and measure attachment coordinates $d_i$ from $A$. Use the ring of finite real sums of formal powers $z^\alpha$, $\alpha\in\mathbb R$. It has no zero divisors by highest exponents. Write $\bar f(z)=f(1/z)$, $e=z^h$ and
$
 C=\sum_i z^{p_i-p+d_i},\quad D=\sum_i z^{p_i-p+I-d_i},
 \quad P(z,X)=\sum_w z^{w-2p}P_w(X),\quad
 H_E(z)=\sum_w z^{w-2p}H_E(w),\quad E=A,B.
$
Pairs entirely in $A$ contribute 1, and those from $A$ to the rest contribute $2(C-2)$. The corresponding quantities for $B$ are $e$ and $(1+e)(D-1-e)$. Consequently, with $P(z,\mathbf 1)$ common to the trees,
$
 \delta H_A=-2\delta C,\qquad
 \delta H_B=-(1+e)\delta D,\qquad
 4\delta C+(1+e)\delta D=0. \tag{6}
$
For each unordered pair at distance $w$, the two terms in $CD/z^I$ have exponents $w-2p$ and $2(p_i-p)+2(p_j-p)-(w-2p)$. Hence
$
 CD=z^I\left(\sum_i z^{2(p_i-p)}+P(z,\mathbf 1)
                  +P(1/z,(z^{2(r-p)})_r)\right).
$
By (5) and (6) the only varying term gives
$
 CD-C'D'=-2 z^I(1-e^2)^2\overline{\delta C}.
$
Multiplication by $1+e$ and use of (6) now give
$
 K\,\delta C=R\,\overline{\delta C},\quad
 K=(1+e)D-4C',\qquad R=-2(1+e)z^I(1-e^2)^2.
$
Reflect and eliminate the reflected difference to get
$(K\bar K-R\bar R)\delta C=0$.
At $z=1$ the **multiplier** has value $4n^2$, since $K(1)=-2n$ and $R(1)=0$. The integral domain property gives $\delta C=0$ identically. This reasoning never divides by a difference that could vanish at one. Equations (5) and (6) imply $\delta D=0$ and $\delta P_w=0$ for every $w$. The scalar elimination is formalized in Resonance.lean.

**Orienting the two factors.** For fixed real $z>1$ let
$
 U(X)=\sum_i X_{p_i}z^{d_i},\qquad V(X)=\sum_i X_{p_i}z^{I-d_i}.
$
Their product is determined by the tagged pair polynomials. The diagonal is $z^I\sum_i X_{p_i}^2$, and each pair with labels $r,s$ at distance $w$ adds
$X_rX_s z^I(z^{w-r-s}+z^{-(w-r-s)})$.
Normalize the forms by $C,D$ respectively, their values at $X_r=z^{r-p}$. The normalized product is common. Its factors both have value 1 there, so their sum is also known by taking the coefficient of $t$ when evaluating the product at $(z^{r-p})_r+tX$. Sum and product identify the two normalized linear forms up to interchange in the polynomial ring.

The ratio of the coefficient of $X_q$ to that of $X_p$ tends to 1 in $U$ and 0 in $V$ as $z$ tends to infinity, by the endpoint multiplicities. Normalization leaves these ratios unchanged. Thus for all sufficiently large $z$ the choice agrees in both trees. As $C=C'$ and $D=D'$, we have equality of $U$ with $U'$ on this interval. Independence of real powers identifies every position with its pendant multiplicities, and hence the tree. This completes Theorem 3.

## 6. Four internal vertices

The internal vertices of a reduced tree induce a tree when nonempty. On at most four vertices it is a path or a star. The star case is covered by Theorem 1. For a path on exactly four internal vertices let the endpoint group sizes be $a,d$, and the middle group sizes $u,v\ge1$. If $a\ne d$ the smaller endpoint is the unique minimum side. If $a=d$ the two terminal stars are recoverable by the short window of size $a$, since $a<(n/2)$. The central split has smaller size $m=a+\min(u,v)>a$ and is unique. Every competitor has this same central cut and no other internal sizes except $a$. Its $a$-sides are disjoint terminal stars external to the central cut, since any side containing either central half has size at least $m$. Contract and restore the center edge as in Section 4. Shorter paths are covered by Theorem 1. This proves the four-vertex case independently of Section 5.

## 7. Nested sides by total losses

Call the side of a cut **strict** when its leaf count is less than $n/2$. Any two strict sides are disjoint or nested, since a pair of compatible splits has this property unless the union is all leaves. Work successively through strict internal sizes $j$. Assume the multiset of all smaller rooted sides with their own stems is known, including the pendant inventory.

The maximal members of this smaller family can be recovered without leaf names. In its inventory remove one copy of each immediate child side for each occurrence of a parent, recording types with their lengths. Each nonmaximal occurrence has exactly one such parent. The residual multiset is a forest, including isolated pendants. It therefore determines the law of ordered deletions when charging a length for exhaustion of each smaller side only.

Subtract this baseline from the law of $j$ reverse losses, using counts of ordered $j$-tuples. At most $j<n/2$ leaves are removed, so the only missing charges are on the last deletion, exactly when the omitted leaves form a whole $j$-side. For such a side $E$ write
$$
 w_E=W(E),\qquad u_E=L-W(E^c)=w_E+s_E.
$$
Indeed the endpoint inside $E$ has at least two branches there, so the span of $E$ uses all its edges. Record the first $j-1$ losses as $r$ and use as the last coordinate the **total** of all $j$ losses. The signed difference in this row is
$$
 G_r=\sum_{|E|=j} N_E(r)(\delta_{u_E}-\delta_{w_E}), \tag{7}
$$
where $N_E(r)$ counts orders of $E$ with those first $j-1$ losses. Its unshifted final loss is $w_E-\sum r$. Summing (7) over rows and dividing by $j!$ gives the net incoming minus outgoing count of the directed intervals $w_E\to u_E$. Independently, $D_j$ gives the total outgoing length at each start and $D_{n-j}$ gives the total incoming length at each finish, by testing the final span and its complement in $L$ respectively.

**Distinct starts or distinct finishes.** If the starts are distinct in the given tree, take the smallest remaining start. It has no incoming interval, so its outgoing count is known and equals one in every competitor. Its outgoing length then identifies its finish. In each row (7) the negative coefficient at this start gives the corresponding $N_E(r)$. Remove that interval and all its contributions and repeat. This works even if a finish coincides with a later start. If the finishes are distinct, use the greatest remaining finish instead. Peeling.lean proves the finite triangular count inversion for distinct starts. Reflection of the cost axis reverses the two cases.

Once $N_E$ is known, the original rooted transform of $E$ follows. After $i$ deletions the length still connecting its root to the remaining $j-i$ leaves is $w_E$ minus the first $i$ losses. Each remaining set occurs $i!(j-i)!$ times. Section 2 therefore recovers the rooted side with its stem. This supplies the induction step. After the last strict size, the maximal forest attaches to one hub, possibly obtained by contracting a balanced edge. Section 4 restores that edge. This proves Theorem 4.

**A useful two-side variant.** If the true list at one level has at most two intervals, then either a distinctness condition holds or both intervals have the very same start and finish. In the latter case the supports of outgoing and incoming length force these endpoints in every competitor. The count follows from the total length divided by the common positive difference. Equation (7) gives the sum of the two unshifted order laws. This last output is a mixture and may need a separate argument to separate its constituents.

**A unique star side.** Suppose an internal edge has a star side of size $a$ and there is only one oriented side of size $a$. This forces $a\ne n/2$. The count one is observable by Section 1, using the complementary size if necessary. Both unrooted side laws and the stem follow. To confirm the position of the root, for $2\le i<a$ the quantity $J(i,n-a)$ measures the total length of $i$-sides contained in this $a$-side multiplied by its stem. All these numbers vanish. Thus there is no internal child in any competitor. The marked formula gives the actual star palette and (1) applies. This argument includes a two-leaf side.

## 8. Five internal vertices

There are three shapes for a tree on five vertices. The path and the star as internal trees are covered by Theorems 3 and 1. The third has two terminal vertices adjacent to a hub, and a third terminal vertex attached to the hub through one middle vertex. Denote the terminal leaf counts by $a,b,d$, the hub's direct leaf count by $f\ge0$, and the middle vertex's direct leaf count by $c\ge1$, with $d$ at the more distant end. The nonterminal edge splits $a+b+f$ from $d+c$. Write $m=\min(a+b+f,d+c)$.

If any terminal side has a unique oriented size we are done by Section 7. In particular this disposes of any terminal group larger than half, since every other edge cuts off a proper subset of its complement away from that group. There can be only one balanced edge. Among the remaining terminal sizes strictly less than half, any size occurring only once among terminals must match $m$ to avoid uniqueness. Moreover $m>\min(a,b,d)$. Thus the cases still to consider are exactly the following, up to the indicated multiplicities.

* All three terminal groups have the same size $x$.
* One terminal group is balanced and the other two have size $x$.
* There are two terminal groups of size $x$ and one of size $y=m>x$ strictly below half. In this case there are two $y$-sides.

In the first case, a balanced middle cut is covered by Section 4. If $m>x+1$ is strict, the adjacent windows of sizes $x,x+1$ recover all $x$-stars. No larger internal side can finish in either window, so the calculation (3) applies. The unique $m$-side now follows from Section 7, which finishes reconstruction. If $m=x+1$, then $c=1$ and the smaller middle side is unique and strict. Within it there is an $x$-side, certified by $J(x,n-m)>0$. Every competitor has exactly one there since $2x>x+1$. There are no other possible internal sizes below $m$ except $x$. The root of this side therefore has one direct pendant and one $x$-star child. Its true pendant multiset is known from $B_m$. Its unrooted law from $D_m$ describes a star after suppressing the cut endpoint. Its pendant inventory replaces just the direct pendant of length $p$ by one of length $p+s$ where $s$ is the child stem. Comparing multisets identifies $p$ and $s$ even with coincidences. We have the full rooted side, and (1) applies with this side in place of a star.

In the second case, the two minimum stars are identified by Section 3 and the short window in Section 4. The only further strict internal size is $m>x$, with a unique side. Apply Section 7 and restore the balanced cut.

In the third case, recover the two minimum stars in the same way. The $y$-intervals are the only remaining level. Section 7 suffices unless their two starts and two finishes agree. In this last case we have their common stem and the sum of the two order laws before charging that stem. We explain why this mixture separates.

For a uniformly random order within a $y$-side let $Z_i$ now denote these **unshifted** losses. They charge the stems of completed $x$-stars inside the side. For the first block of $x$ positions take the contrast $Z_x-Z_1$. Conditional on the set of this block and the entire later order, its average is zero unless the block is a complete $x$-star. In that case the average is its stem. Indeed, the ordinary pendant terms cancel and no earlier charge can occur. Thus summing the two expectations and multiplying by $\binom yx$ gives the sum of stems of the $x$-stars contained in the two $y$-sides. The two positive stem lengths are already known. The result distinguishes zero, one or two contained stars and identifies a single contained one if the stems differ. If the stems agree but the palettes differ, Section 3 already determines the whole tree since each minimum palette occurs once.

If both are contained, test whether they lie together. This is impossible for $y<2x$. Otherwise take the mean of
$$
 (Z_x-Z_1)(Z_{2x}-Z_{x+1})
$$
summed over the two order laws. By first averaging the first block, then the second, the result is positive precisely when they lie together. Only two complete successive star blocks contribute, each with the product of their stems. In the original shape one of the $y$-sides is itself a star. Hence the contained stars, of which there is at least one, lie in just one $y$-side, in every competitor.

In the one-star case weight the distribution of the remaining ordered losses by the first contrast. In the two-star case weight the tail after $2x$ deletions by the product of contrasts. The same conditional averaging leaves a positive multiple of the order law of the remaining direct pendants in the nonstar $y$-side, possibly the empty list. This identifies the multiset of those pendants. We now know that entire rooted side. Subtract its order law from the mixture to obtain the other $y$-star. All strict rooted sides are known, finishing the proof. This proves the corollary without putting a vertex bound on competing trees.

## 9. Recovering the center without separating the largest sides

The largest strict internal size will be denoted by $m$. If no strict internal size occurs, Section 4 applies. Root at the leaf centroid, or at the midpoint of the balanced edge. For each strict side let $F_E$ be the rooted polynomial just inside its cut, with $F_E=1+x$ for a single pendant. Define
$$
 C_j=\sum_{|E|=j}(z^{s_E}-1)(F_E-1),
 \qquad C=\sum_{j<n/2} C_j .
$$
In particular $C_1=x\sum_i(z^{p_i}-1)$ when $n\ge3$. This singleton term is essential.

**Telescoping.** For any fixed nonempty sample, the sides containing it form the path from its span to the root, possibly with a final half edge. Along this path, extending a span of length $a$ by $s$ changes its monomial by $(z^s-1)z^a$. Summing over samples gives $F_{\rm root}=U_T+C$ in the absence of a balanced edge. In the balanced case let $e$ be its length, $t=z^{e/2}$, $U_*,F_*$ the sums of the two unrooted and the two endpoint-rooted transforms on its halves, respectively. The same telescoping inside the halves gives $F_*=U_*+C$. The term $U_*$ is known from $D_{n/2}$ by division by $e$ and adding the two constant terms if needed. Therefore
$$
 F_{\rm root}=U_T+C+(t-1)(U_*+C-2). \tag{8}
$$
All that is needed for reconstruction is the **sum** of the strict corrections.

**Linear evaluation of a mixed level.** Convert (7) to a signed array $G_j$ on words of length $j$ by replacing the last coordinate (the total) by that total less the sum of the preceding entries. For $1\le k\le j$,
$$
 [x^k]C_j =
 \frac{1}{k!(j-k)!}
 \sum_{\ell}G_j(\ell)\,z^{\ell_{j-k+1}+\cdots+\ell_j}. \tag{9}
$$
For each omitted side, the unshifted last $k$ entries sum to the length connecting the last $k$ surviving leaves to the root of that side. The positive term adds the stem. The surviving set occurs in $k!(j-k)!$ orders. Linearity proves (9) even if the signed array has cancellations. No independence of intervals is used.

It follows that **the largest strict size can be left entirely unresolved** whenever every smaller rooted side inventory has been recovered. The smaller corrections are then known and the baseline of Section 7 gives $G_m$. Use (9), followed by (8) or its one-hub version and the rooted reconstruction of Section 2. In particular, Theorem 4 only needs the distinctness assumption **below** $m$. If there are just two strict internal sizes $b<m$ with $m>b+1$, even the distinctness assumption at $b$ can be removed. The two windows of sizes $b,b+1$ see no larger group, so Section 4 recovers the minimum inventory.

**A band of unresolved levels.** Suppose all pendants have the same length $p$. Let $b$ be the smallest internal size, and let $a$ be any strict internal size for which $m-a<b$. Assume the smaller inventories below $a$ have been determined. This allows arbitrary coincidences and nesting throughout the levels $a$ through $m$.

For each $a\le j\le m$ subtract from the observed ordered $j$-loss array the baseline charging only sides of size less than $a$. Call the result $H_j$. To go from this baseline to the truth, switch on the charges one size at a time in increasing order. At size $i$ with $a\le i\le j$, there can be at most one completed $i$-side since $j-i<b\le i$. There are $j-i$ deletions outside it. No internal side disjoint from it can finish among these alone. All ancestors are larger and are still switched off. The outside deletions therefore charge only $p$.

For a signed word array $G$, let $L_{j,i}G$ insert $j-i$ copies of $p$ in all choices of positions preserving the old order, summing with multiplicity and multiplying by $(n-i)(n-i-1)\cdots(n-j+1)$. This multiplier counts ordered choices of the outside leaves. The preceding argument gives
$$
 H_j=G_j+\sum_{i=a}^{j-1} L_{j,i}G_i. \tag{10}
$$
A missing size contributes zero. This triangular system gives each $G_j$, hence every required correction by (9). This proves Theorem 5. For example, if $m<2b$ and the pendants are equal, take $a=b$. No strict internal side inventory needs to be separated in that case.

## 10. Symmetric completion and trees with at most nine leaves

### 10.1 A separation lemma for minimum stars

Let $b<n/2$ be the smallest internal size. The minimum stars can be recovered, including all multiplicities, whenever **at most $b$ distinct values** of $w_E$ occur at that size. There is no bound on the number of stars. The list of possible $w_E$ is known from $D_b$.

Fix a total $t$ in (7). Partition its signed coefficient array by the start $w$ of the contributing interval. Before the last-coordinate shift, a star gives the symmetric measure of all orders of its $b$ pendants, supported on the plane of total $w$. Both endpoints of its interval use this same measure with opposite signs, with the final pendant omitted. Thus the data at $t$ give the sum of the first $b-1$ coordinate projections of symmetric signed measures on the respective planes.

For uniqueness, take the differences between two decompositions and let $f_w(v)$ be the exponential transform of the difference on the plane $w$, with $v\in\mathbb R^b$. These are finite exponential sums. We have
$$
 f_w(v+c\mathbf 1)=e^{cw}f_w(v),\qquad
 \sum_w f_w(v)=0\quad\text{if any coordinate of }v\text{ is zero}.
$$
The second identity uses symmetry. For arbitrary $v$ apply it at $v-v_i\mathbf 1$ for every $i$. This gives
$$
 \sum_w e^{-v_iw}f_w(v)=0,\qquad 1\le i\le b.
$$
If there are $d\le b$ starts, the determinant using the first $d$ rows is nonzero on a dense open set. Indeed at $v_i=i-1$ the matrix is Vandermonde with distinct bases $e^{-w}$. The determinant is real analytic and not identically zero. By continuity each $f_w$ vanishes everywhere. The transforms separate finite signed measures, for example by restricting to a line with distinct projected support values. For each $t>w$ the positive part from that start therefore specifies exactly the star palettes with stem $t-w$. This proves the lemma.

In particular at most three cherries (two-leaf sides) are recoverable against unrestricted competitors. If their starts are all different, use Section 7. Otherwise there are at most two distinct starts and the lemma applies. For comparison, [Lin, Lemma J.3](https://arxiv.org/pdf/2612.02091) treats comparison between two multisets each containing at most three cherries via terminal differences. The argument here uses the additional side measures.

### 10.2 A triple with one proper internal child

If a unique strict side of size three contains a cherry, its two rooted branches are the cherry and a direct pendant. The argument of Section 8 with $m=x+1$ recovers it from the true pendant inventory and the pendant inventory after suppression. Positivity of $J(2,n-3)$ certifies the child. Equation (1) finishes. A unique three-side with no cherry is covered by the unique star argument.

We will also use the following case on **nine** leaves. Suppose the entire cherry inventory is known and two three-sides occur. Distinct starts or finishes at size three suffice by Section 7. Otherwise (7) gives the sum of their two order laws with common unshifted total $w$ and common stem. A three-side is either a star or has a cherry and a single pendant. In the second case the cherry with pendant lengths $p,r$ and stem $s$ contributes, in the antisymmetric part of the first two positions after summing over the third, the array
$$
 \delta_{(p,r+s)}+\delta_{(r,p+s)}
  -\delta_{(r+s,p)}-\delta_{(p+s,r)}.
$$
Orders starting with the extra leaf or with one cherry leaf and that extra leaf cancel in pairs. Use counts over the six orders. A three-star contributes zero.

Subtract this measured sum from the sum of the arrays of **all** cherries. At most one cherry lies outside the two triples since just three other leaves remain. A single array is nonzero and identifies its cherry. Indeed it gives $U=p+r+s$ from the common coordinate sum, and with $p\le r$ its positive-coordinate description is $e_p+e_r$ under the sign convention of Section 5.1. A one-coordinate coefficient of two means $r=p$, while a coefficient of one means $r=U/2$. In the two-coordinate case the relative sign identifies $r$. This is an equality test including multiplicities, so the proportional pair from Section 5.5 causes no ambiguity.

We thus know the multiset of cherries inside the triples. Each lies in its own triple with third pendant $w-p-r-s$. Remove the resulting order laws. Any remaining star triples are directly identified by the multisets of their three unshifted losses. The entire size-three inventory has been recovered.

### 10.3 Exhaustion of the small leaf counts

Up to seven leaves the degree sum gives at most five internal vertices. For eight leaves only sizes two and three are strict internal sizes. If just one occurs use Section 9. If both occur, a three-side must use at least one leaf outside every cherry. Indeed a cherry intersecting it is wholly contained in it. Thus there are at most three cherries. Recover them by Section 10.1 and apply Section 9 at size three.

For nine leaves the possible strict sizes are two, three and four. Four cherries leave only one other leaf. In that case any three-side must use this leaf and is unique, giving Section 10.2. If there is no three-side, Section 9 applies, using adjacent windows at two if both two and four occur.

Otherwise there are at most three cherries, all recoverable, including the possibility of none. If the largest strict size is at most three we are done by Section 9. If size four occurs, there cannot be three disjoint three-sides. They would partition the nine leaves and force a four-side to be a union of triples, by compatibility. Thus there are zero, one or two three-sides. Recover them by Section 10.2 when present, or finish directly there in the unique case. The largest remaining size four is handled by Section 9. All tests are against arbitrary competitors. For example, when the given tree has two triples the two-side argument of Section 7 forces the same number even before applying Section 10.2. This proves Theorem 6 through nine leaves.

## 11. Ten leaves

The following refinements extend Section 10 through ten leaves. Write $X$ for a cherry and $Y$ for a three-side. Intersecting strict sides are nested, so any $Y$ has at most one $X$. A four-side will be denoted by $R$. The only other possible internal size is a balanced cut.

### 11.1 Four cherries in the presence of a three-side

If there is no $Y$, either there is at most one strict internal size or the sizes are two and four. Section 9 applies in either case. If there is a $Y$, both trees have at most four cherries, since each $Y$ uses at least one leaf outside the cherries. We show how to recover all cherries. By Section 10.1 and distinct-start peeling, the only case still needed is four cherries having three starts $a<b<c$.

The smallest start has known count by (7). If its count is one, remove this cherry with its order law by Section 7 and use Section 10.1 on the rest. Otherwise it has count two and the other starts must each have count one, in either tree. Thus their stems are given by $D_2$. In (7) at total $b$, there can only be contributions from starts $a,b$. The two-plane argument of Section 10.1 separates them even when their projections overlap. The negative component from $b$ gives its only cherry. Remove this whole interval from (7), including its finish. Now at total $c$ only $a,c$ can contribute. Repeat to find the cherry starting at $c$. All remaining intervals have common start $a$ and can be read separately by finish. This recovers the entire inventory without assuming a count bound on the multiplicity of any particular pendant value.

### 11.2 Counting the triples

If there are no cherries, the forest below size three consists of pendants alone. Otherwise Section 11.1 supplies that forest. If there is no four-side, Section 9 finishes. Assume henceforth that at least one four-side occurs.

There are at most three $Y$'s. Their interval counts in (7) are determined. If all starts are distinct, Section 7 applies. Otherwise there are at most two possible starts known from $D_3$. Process finishes in decreasing order. At the largest remaining finish the net count is the incoming count, and its total incoming length is known. With at most two possible starts, these two numbers determine the multiplicities from each start by a linear system with distinct lengths. Subtract the resulting counts and lengths and repeat. This is only a count calculation, leaving open the separation of some order laws.

One $Y$ suffices by Section 10.2. We treat two and three separately.

### 11.3 Two triples

If the two intervals differ then Section 7 separates them, and Section 9 at four finishes. Assume the starts and finishes coincide. Whether any four-side contains a triple is tested by $J(3,6)>0$.

If so, at least one of the four leaves outside the triples is a singleton child alongside a triple in a four-side. It cannot belong to a cherry. Thus at most one cherry lies outside the triples. The argument of Section 10.2 for subtracting the missing cherry applies unchanged. Recover the two triples and use Section 9.

Otherwise the four-side is disjoint from both triples. The sizes $3,3,4$ partition the leaves and there is no further space for a four-side. A balanced split would have to partition those three blocks into parts of size five, which is impossible. After contracting the three blocks to leaves, the only possible connection is a single central vertex. These conclusions hold equally for competitors.

Let $Q$ be the six-leaf complement of $R$, rooted at that vertex. Write $s$ for the common triple stem and $P_1,P_2$ for the rooted transforms just inside the triples. Their sum is known from the mixture of unshifted order laws in Section 7. Put $B_i=1+z^s(P_i-1)$. From $D_3$ we know $U_{Y_1}+U_{Y_2}$ by division by $s$ with the constant terms restored. From the unique four-cut we know $U_Q$ and $U_R$. Cross subsets in $Q$ give
$$
 U_Q-U_{Y_1}-U_{Y_2}+1=(B_1-1)(B_2-1).
$$
Since $B_1+B_2$ is known, so is $B_1B_2=F_Q$. Equation (1) recovers $F_R$. Both rooted halves can now be joined along the known four-cut.

### 11.4 Three triples

The three disjoint triples leave one other leaf. A four-side must therefore consist of one triple and this leaf and is unique. Every cherry is inside one of the triples. Put $U_X=p_X+q_X+s_X$ for a cherry with pendant lengths $p_X,q_X$ and stem $s_X$.

Suppose first that some $U_X$ is unique among the cherries. In (7) for size three take the antisymmetric part in the first two losses separately at each total. Retain just records in which the first two losses sum to this $U_X$. By Section 10.2 the only surviving contribution is the nonzero array of that cherry times the signed interval of its containing triple. In particular both endpoints of this interval are identified. The direct pendant of the triple has length $w-U_X$ where $w$ is its start. Remove the entire triple contribution, and subtract its stem mass from the endpoint measures. There are two triples left. Distinct intervals are handled by Section 7. If identical, every remaining cherry belongs to one of them, so its direct companion pendant is again known by the common start. Remove those triple order laws and read the remaining star triples as in Section 10.2. The largest size four now follows from Section 9.

In the remaining case there are either no cherries or all their $U_X$ agree, since there are at most three cherries. We reconstruct the unique four-side directly. Its true pendant inventory is given by $B_4$ divided by its stem. The unrooted inventory is given by its side law $D_4$ after normalizing. The root has precisely two children, one direct leaf and a triple. Thus suppression replaces just one pendant length $p$ by $p+s_Y$. Multiset subtraction determines $p$ and the triple stem $s_Y$. This gives the three true pendant lengths in the triple. If $r$ is the stem of the four-side, $J(2,6)/r$ equals zero when there is no cherry inside and otherwise equals the unique inside cherry stem $s_X$. In the former case the triple is a star. In the latter, its two cherry pendants have known sum $U_X-s_X$. Among three lengths the sum determines the omitted length, even with ties. The entire rooted four-side is known. Its opposite unrooted law and (1) finish the reconstruction.

This proves Theorem 6 for ten leaves as well. The case analysis uses no integrality of the lengths.

## 12. Remaining limitation

A general tree can have multiple unresolved levels below the largest, with gaps wide enough that other branches complete in the extra deletion slots of (10). With unequal pendants even a single extra charge may depend on which side was completed. The telescoping formula does not by itself supply the separate baselines. A general branching tree also need not have a pair whose path covers every internal edge, the geometry used in Section 5. The unrestricted conjecture remains unresolved here.
