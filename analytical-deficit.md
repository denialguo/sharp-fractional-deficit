# A trace proof of the sharp deficit and its equality cases

Let $A,B$ be adjacency matrices of nonisomorphic simple undirected graphs of order $n$, and let $X$ be doubly stochastic with $AX=XB$. Write $D=n-\|X\|_F^2$.

**Theorem.** Every permutation matrix $P$ satisfies $n-\langle P,X\rangle\ge3$, and hence $D\ge3$. Equality in the Frobenius bound has the following complete description, up to independent relabeling of the two graphs.

* $X$ consists of identity entries and three blocks $J_2/2$.
* The singleton vertices induce the same graph on both sides. Each singleton sees either both or neither of the vertices of each pair, identically on both sides. Each pair has the same internal edge status on both sides.
* Between each two pairs there is a perfect matching. The three matchings compose around the triangle of pairs to the identity in one graph and the interchange in the other.

All these choices are permitted. In particular the graphs at equality differ by exactly two triangles and cannot be cospectral. The classification concerns nonisomorphic pairs with $D=3$.

## Alignment and the spectral shortcut

Write $a=A\mathbf1$ and $b=B\mathbf1$. Since $a=Xb$ and $b=X^Ta$, we have $\sum X_{ij}(a_i-b_j)^2=0$. Positive entries respect degrees. A maximum-weight assignment can be chosen degree-preserving since the positive entries used by an optimum can be completed within degree classes. Relabel to make this optimum the diagonal. Put $e_i=1-X_{ii}$ and $T=\sum e_i$. The Birkhoff decomposition gives $T\le D$ by averaging assignment weights. Transposition optimality gives $X_{ij}+X_{ji}\le X_{ii}+X_{jj}$.

If the graphs are noncospectral, cancel common eigenvalues with multiplicity. Their traces and their traces of squares agree, the latter by equality of degree sums. At least three eigenvalues on each side remain, since at most two real numbers are determined as an unordered multiset by their number, sum and sum of squares. The intertwining equation maps each eigenspace into its counterpart, so $\operatorname{rank}X\le n-3$. Every singular value of $X$ is at most one, since $\|X\|_2^2\le\|X\|_1\|X\|_\infty=1$ for a doubly stochastic matrix: the maximum column sum and the maximum row sum are both one. Consequently $\|X\|_F^2=\sum\sigma_i^2\le n-3$, and for every permutation matrix $P$, von Neumann's trace inequality gives $\langle P,X\rangle=\operatorname{tr}(P^TX)\le\sum\sigma_i\le n-3$.

## Where disagreement can occur

Color the edges of $A\setminus B$ red and those of $B\setminus A$ blue. Every vertex has equal red and blue degrees. On a red edge $ij$, $(AX)_{ij}\ge X_{jj}$ and $(XB)_{ij}\le1-X_{ii}$. The reverse comparison holds on a blue edge. Thus $e_i+e_j\ge1$ on every disagreement.

For $0<s<1/2$, round $e_i$ to $0,1/2,1$ according as it is below $s$, between $s$ and $1-s$, or above $1-s$. These weights cover every disagreement edge, and averaging uniformly over $s$ returns $e_i$. If $T<3$, some rounded cover weighs at most $5/2$.

With such a cover, either at most five vertices are active, or the disagreement graph is $K_{2,2h}$. Indeed, with zero or one weight-one vertex, a zero-weight vertex cannot be active since it would need two neighbors. With two weight-one vertices the remaining vertices form an independent set, since at most one has weight $1/2$. Every active vertex among them meets both centers in opposite colors. Balance at the centers excludes a disagreement between them and forces equal numbers of the two orientations.

Four active vertices form an alternating square. With five active vertices the degrees are two or four. The number of degree-four vertices is odd since the total number of edges is even. It cannot be three since each remaining vertex would meet all three. Thus the graph consists of two triangles sharing a center, or is $K_5$. In the former, the two edges opposite the center have opposite colors. In the latter, each color is a pentagon. Fewer than four active vertices cannot support a nonempty balanced disagreement.

## The common trace inequality

For a real matrix $W$, a pair $i,j$, and $\lambda\ge0$, put
$$
S=\lambda(\mathbf e_i-\mathbf e_j)(\mathbf e_i-\mathbf e_j)^T,\qquad H=AW-WB-S.
$$
Here $\mathbf e_i$ denotes a coordinate vector. Zero $S$ is allowed. Suppose $u_i+v_i=H_{ii}$ and $u_i+v_j-H_{ij}\le q$ for $i\ne j$. Double stochasticity and transposition optimality give
$$
\langle W,A-B\rangle-2\lambda
\le \langle H,I-X\rangle
=\sum_{i\ne j}X_{ij}(u_i+v_j-H_{ij})\le qT. \tag{1}
$$
The first inequality uses $\langle AW-WB,X\rangle=0$. All graph entries outside the support of $W$ can be bounded between zero and one. This yields inequalities uniform over the surrounding graph.

**Two centers.** Select the centers and four leaves, two of each orientation. Take $W=xy^T+yx^T$, where $x=(1,-1)$ on the centers, $y=(1,1,-1,-1)$ on the leaves, and both vanish elsewhere. Choose signs so that $W$ agrees with the disagreement on this rectangle. Then $\langle W,A-B\rangle=16$. For $H_0=AW-WB$ the diagonal is $4$ on the centers, $2$ on the leaves, and zero elsewhere. Every off-diagonal entry is at least $-2$ except the two center-to-center entries, which are $-4$. To see the cross-block bound, write $L$ for the common graph on the four leaves and $d\in\{0,1\}$ for the common center edge. The relevant quantities are $\pm((L+dI)y)_j$, of absolute value at most two because $y$ has two signs of each kind. Leaf-to-leaf entries are $2y_i y_j$. At an omitted vertex the bound follows from the same sign counts.

Let $c,l,t$ be the sums of $e_i$ on the centers, selected leaves, and remaining vertices, so $c+l+t=T$. If the centers are $p,r$, then
$$
16\le4c+2l+2T+2(X_{pr}+X_{rp})
\le4+4T-2t. \tag{2}
$$
The first inequality is the first step of (1) with $S=0$: $16=\langle W,A-B\rangle\le\langle H,I-X\rangle=\sum_iH_{ii}e_i-\sum_{i\ne j}H_{ij}X_{ij}$, where the diagonal contributes $4c+2l$, and $-H_{ij}\le2$ off the diagonal except $-H_{pr}=-H_{rp}=4$, which contributes at most $2T+2(X_{pr}+X_{rp})$. The second inequality uses transposition optimality, $X_{pr}+X_{rp}\le X_{pp}+X_{rr}=2-c$, and then $c+l=T-t$. In particular $T\ge3$, and equality makes every omitted vertex pure.

**Pentagons.** Set $W=A-B$ on the five vertices and zero elsewhere. On the core, $AW-WB=5I-J$. Indeed the two pentagon adjacency matrices are complementary and commute, and the square of their difference is $5I-J$. In (1) take $S=0$ and $u=v=\tfrac12\operatorname{diag}(AW-WB)$. The cost is five between core vertices and at most four between a core and an exterior vertex, since each row of $W$ has two entries of each sign. Thus $20\le5T$.

**Two triangles sharing a center.** Label the center $0$ and prescribe red edges $01,02,34$ and blue edges $03,04,12$. The sole free internal data are a common binary $2\times2$ block from $1,2$ to $3,4$. Three operations preserve the hypotheses, the value of $T$, and the colored bowtie. First, the relabelings $1\leftrightarrow2$ and $3\leftrightarrow4$ preserve both colors; they permute the rows, respectively the columns, of the block. Second, the relabeling $1\leftrightarrow3$, $2\leftrightarrow4$ interchanges the red and blue edge sets; followed by exchanging the two graphs, which replaces $X$ by $X^T$, it restores the colors and transposes the block. Third, complementing both graphs and then exchanging them preserves every color, because a red edge has $A=1$, $B=0$, and then $1-B=1$, $1-A=0$; it complements the block. Complementation preserves the intertwining equation because $JX=XJ=J$.

A binary $2\times2$ block either has a constant row or column, or is a perfect matching. In the first case, transpose if necessary so that a row is constant, move it to vertex $1$, and complement if it is all ones. This puts zeros in positions $13,14$ and gives the first estimate of the algebra below, $T\ge13/4$.

Otherwise the block is a perfect matching, and after $3\leftrightarrow4$ if necessary it is labeled $13,24$. Take $W=(A-B)/4$ on the core. In (1) use $S=0$ and $u=v=(1/2,1/4,1/4,1/4,1/4)$ on the core and zero elsewhere. Direct multiplication gives the core cost matrix $u_i+v_j-(AW-WB)_{ij}$:
$$
\begin{pmatrix}
0&1&1&1&1\\1&0&1/4&1&1/2\\1&1/4&0&1/2&1\\
1&1&1/2&0&1/4\\1&1/2&1&1/4&0
\end{pmatrix}.
$$
A transfer to or from an omitted vertex costs at most one at the center and at most $1/2$ at a leaf. Transfers between omitted vertices cost zero. Thus $3\le T$. At equality any omitted vertex with positive off-diagonal mass exchanges that mass solely with the center.

**Alternating square.** We need only the cospectral case. Write its red edges $02,13$ and its blue edges $03,12$. The opposite pairs are $01,23$. Each must be distinguished by an exterior vertex, since otherwise interchanging its endpoints is a graph isomorphism. A witness distinguishing both pairs sees exactly a red or a blue edge. Equality of triangle counts forces the two kinds of such witnesses to occur equally often. Indeed the square alone has the same triangle count on both sides, and an exterior vertex contributes a signed difference only when it sees exactly such an edge. If there is any double witness, select one of each kind. Otherwise select one witness distinguishing each opposite pair. Its neighborhood on the square is a singleton or its complement. After relabeling, exchanging graphs, and if needed complementing both, the two selected neighborhoods have one of the forms
$$
(\{0\},\{2\}),\qquad(\{0\},\{0,1,3\}),\qquad(\{0,2\},\{0,3\}).
$$
The normalization uses three operations, each of which preserves the hypotheses, $T$, and the colored square. The relabelings $0\leftrightarrow1,2\leftrightarrow3$ and $0\leftrightarrow2,1\leftrightarrow3$ preserve both colors. The relabeling $2\leftrightarrow3$ interchanges the colors; followed by exchanging the graphs, which replaces $X$ by $X^T$, it restores them. Complementing both graphs and then exchanging them preserves every color and replaces each exterior neighborhood on the square by its complement there. Complementation preserves the intertwining equation because $JX=XJ=J$.

Without a double witness, the selected neighborhoods are $N\in\{\{0\},\{1\},\{0,2,3\},\{1,2,3\}\}$ for the pair $01$ and $N'\in\{\{2\},\{3\},\{0,1,2\},\{0,1,3\}\}$ for the pair $23$. Complement if necessary so that $N$ is a singleton, and apply $0\leftrightarrow1,2\leftrightarrow3$ if necessary so that $N=\{0\}$. The color-reversing relabeling $2\leftrightarrow3$ fixes $\{0\}$ and carries $\{3\}$ to $\{2\}$ and $\{0,1,2\}$ to $\{0,1,3\}$. This gives the first two forms. With double witnesses, $N\in\{\{0,2\},\{1,3\}\}$ is red and $N'\in\{\{0,3\},\{1,2\}\}$ is blue. Apply $0\leftrightarrow1,2\leftrightarrow3$ if necessary so that $N=\{0,2\}$; then $0\leftrightarrow2,1\leftrightarrow3$ fixes $\{0,2\}$ and carries $\{1,2\}$ to $\{0,3\}$. This gives the third form. In all three forms (1) gives $T\ge7/2$.

### Symbolic algebra for the strict estimates

The following supplies the arithmetic in the two strict estimates above. It involves four fixed signed operators. All free common edges can vary continuously from zero to one in these estimates. There is no enumeration of their possible graphs.

Write $ij$ for the matrix unit with row $i$ and column $j$ in the expression for $W$. In the square rows below, the witnesses are vertices $4,5$ in the displayed neighborhood order. Potentials vanish outside the displayed vertices.

| Neighborhood condition | $W$ | $u$ | $v$ | $\lambda$, $q$ |
|---|---|---|---|---|
| Shared center, $13=14=0$ | $2(01)+3(02)+2(11)-4(12)-3(30)+2(34)+2(41)+(43)$ | $(-1,2,2,2,0)$ | $(0,4,0,2,2)$ | $1$ on $02$, $4$ |
| Two singletons | $2(02)+(04)-(12)+(13)-(14)+(20)+(25)-(30)+(31)-(35)-(40)-(52)$ | $(-1,1,0,1,1,1)$ | $(0,1,0,1,1,1)$ | $0$, $2$ |
| Singleton and triple | $3(02)+2(04)+(13)-(21)-2(25)-(30)+(31)-(40)+(52)$ | $(-3,0,2,0,1,0)$ | $(0,1,2,2,2,0)$ | $0$, $2$ |
| Red and blue edges | $2(02)-(03)+(04)-(12)+(13)-(25)-(30)+(31)-(34)+(35)+(41)-(50)$ | $(-1,0,1,0,0,1)$ | $(0,2,1,1,1,1)$ | $0$, $2$ |

Here is a short way to check the products by hand. Set the free common internal edges to zero in $C=A[U,U]$, $E=B[U,U]$. For each such free edge $ab$ let $F=ab+ba$ in matrix-unit notation. With $Z_-=\min(Z,0)$ entrywise, form
$$
M=CW-WE-S+\sum_F(FW-WF)_-.
$$
Then $H[U,U]\ge M$, with equality on the diagonal since all the commutator summands have zero diagonal. The free edges in the first row of the table are $23,24$, and in the last three rows they are $01,23,45$. In row order the diagonal of $M$ equals $u+v$, and the row maxima of $u_i+v_j-M_{ij}$ are respectively $(4,4,4,4,4)$ and $(2,2,2,2,2,2)$ in each square form. For example, in the first row the full matrix of these differences is
$$
\begin{pmatrix}
0&4&4&4&4\\2&0&1&4&4\\4&4&0&4&4\\4&4&4&0&1\\4&4&3&2&0
\end{pmatrix}.
$$
For exterior transfers the two upper bounds are $u_i+\sum_j(W_{ij})_+$ and $v_j+\sum_i(-W_{ij})_+$. Their maxima in the four rows are $4,2,2,2$ in each direction. These identities prove the hypotheses of (1) by addition and multiplication. The four numerators $\langle W,A-B\rangle-2\lambda$ are $13,7,7,7$.

This finishes the analytical lower bound. A nonisomorphic cospectral pair with $T<3$ would have one of the disagreement structures just excluded. The spectral shortcut covered all other pairs.

## Why equality has only six mixed vertices

Suppose $D=3$. The lower bound forces equality in the assignment average. Every supported permutation is therefore optimal: any such permutation can be given positive weight in a Birkhoff decomposition by subtracting a sufficiently small positive multiple first. Align along one of these supported permutations. All $e_i<1$. Call a vertex mixed if $e_i>0$, and write $m$ for their number.

Consider a putative cospectral extremizer with $m>6$. For sufficiently small positive $s$ the rounded cover weighs $m/2>3$. Its mean is exactly three, so some other threshold gives a cover weighing less than three. The preceding reduction and estimates apply. The square, pentagons and constant-row shared-center case all give strict bounds. Equation (2) leaves at most six mixed vertices. Only the perfect-matching shared-center case remains.

In this case a mixed exterior vertex $r$ exchanges mass solely with the center, so $X_{0r}=X_{r0}=e_r$. The transposition of $0,r$ is supported, hence is also optimal. Consequently $3e_r=1+X_{00}>1$. The core alone uses at least $5/2$ of the budget: take half the three edge inequalities on triangle $012$ and the full edge inequality on $34$. Thus the entire exterior has budget at most $1/2$ and contains at most one mixed vertex. This contradicts $m>6$.

## A six-vertex core cannot conceal a cospectral extremizer

Use the connected components of the bipartite support of $X$ as matched classes; the supported diagonal identifies their two sides. For a class indicator $f$, $Xf=X^Tf=f$. Hence $Af=XBf$ and $Bf=X^TAf$. The same sum-of-squares identity used for degrees shows that $Af$ and $Bf$ have identical constant values on corresponding classes. Thus each internal graph is regular, each cross graph biregular with the same degrees on the two sides, and each singleton attaches uniformly to each class. Triangle contributions involving singletons agree. It suffices to consider the nonsingleton classes, covering at most six vertices.

A single regular graph of order at most five is determined by its order and degree. At order six the only ambiguity is $C_6$ versus $2K_3$, or their complements, distinguished by their triangle counts. This follows by taking complements down to degree at most two and decomposing a two-regular graph into cycles.

For two classes the possible sizes are $2+2,2+3,3+3,2+4$. Apart from the last, the cross graph is empty, complete, a matching or its bipartite complement, and the internal graphs permit every permutation within each class. For $2+4$, the only nontrivial cross graph partitions the four vertices into two halves of size two, one per neighbor in the size-two class. An internal graph on four vertices that is neither empty nor complete is a perfect matching or its complement. A matching either stays within the two halves or crosses between them. The two possibilities differ by two in the number of triangles using two vertices in the size-four class and one in the other class. All other triangle contributions agree, also for the complemented internal matching.

Three classes must have sizes $2+2+2$. A nonconstant cross graph is a matching. Swapping the labels in a pair toggles the orientations of all its incident matchings. Matching orientations on a forest are therefore immaterial, by successively choosing the labels away from a root. If all three cross graphs are matchings, their cycle composition is the only invariant under these swaps. Its two values give two versus zero triangles meeting all three classes. Other triangles agree. Thus in every case equal triangle counts imply a class-preserving isomorphism. This excludes the remaining cospectral extremizers.

## Recovering the exact fractional map

Every extremizer is now known to be noncospectral, so $\operatorname{rank}X\le n-3$. Equality $\|X\|_F^2=n-3$ forces rank exactly $n-3$ and all nonzero singular values equal to one. Thus $XX^TX=X$. On each connected support component $XX^T$ is a connected stochastic projection. Its fixed vectors are constant by the maximum principle, so it has rank one there. Double stochasticity now makes the corresponding block of $X$ equal to $J_k/k$.

Each such block contributes $k-1$ to $D$. The nonsingleton block sizes can consequently only be $4$, $3+2$ or $2+2+2$. The first two always give a class-preserving isomorphism by the preceding argument. The third is nonisomorphic precisely in the opposite-parity configuration of the theorem. Conversely those configurations satisfy $AX=XB$ by their common class neighbor counts, and three $J_2/2$ blocks give $D=3$. This establishes necessity and sufficiency, including the form of $X$.

## Relation to the Lean development

The Lean development does not formalize the lower-bound argument of this document. Lean proves the lower bound through the 470 integer certificates of the [certificate proof](sharp-deficit.md). The spectral shortcut, inequality (1), and the dual certificates in the table above are checked here only by hand and by an independent exact-arithmetic recomputation over all binary values of the free edges. The Lean equality proof follows the reduction of the last three sections, with the finite six-vertex analysis replaced by a kernel-checked catalog and with a cube-trace version of the spectral step.
