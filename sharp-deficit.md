# The sharp deficit of a fractional graph isomorphism

Let $A,B$ be adjacency matrices of finite simple undirected graphs of the same order $n$. Let $X$ be a nonnegative doubly stochastic matrix with $AX=XB$. Write $D=n-\|X\|_F^2$.

**Theorem.** If the graphs are nonisomorphic, $D\ge 3$. Equality is attained. More strongly, for nonisomorphic graphs every permutation $P$ satisfies
$$
 n-\langle P,X\rangle\ge3.
$$
The proof uses an exhaustive finite lemma with integer certificates. The checker and certificates are in this directory.

## Choosing an alignment

Write $a=A\mathbf1$ and $b=B\mathbf1$. We have $a=Xb$ and $b=X^Ta$, so
$$
 \sum_{ij}X_{ij}(a_i-b_j)^2=0.
$$
Every positive entry therefore matches equal degrees. The degree classes on both sides have equal sizes by double stochasticity. Choose a globally maximum-weight assignment with weights $X_{ij}$ which also matches equal degrees. Such an optimum exists because the positive entries used by any optimum constitute a degree-preserving partial matching, which can be completed within each degree class without decreasing its weight. In particular, zero entries are allowed in the assignment.

Relabel the second graph and the columns of $X$ to make this assignment the identity. Write $e_i=1-X_{ii}$ and $T=\sum_i e_i$. By the Birkhoff–von Neumann decomposition, the average weight of the permutations in a convex decomposition of $X$, with the decomposition weights, is $\langle X,X\rangle$. Thus $T\le D$. Global optimality also gives
$$
 X_{ij}+X_{ji}\le X_{ii}+X_{jj}\quad(i\ne j).
$$
We prove that $T<3$ implies isomorphism.

## Structure of the disagreement graph

Color edges of $A\setminus B$ red and those of $B\setminus A$ blue. Each vertex has equal red and blue degrees. Every active vertex, meaning a vertex incident to a disagreement, has degree at least two in the disagreement graph. Each disagreement $ij$ also satisfies $e_i+e_j\ge1$. Indeed, for a red edge, $(AX)_{ij}\ge X_{jj}$ and $(XB)_{ij}\le1-X_{ii}$. For a blue edge, $(XB)_{ij}\ge X_{ii}$ and $(AX)_{ij}\le1-X_{jj}$.

For $T<3$ there is a vertex cover by half-integral weights of total weight at most $5/2$. To verify this, choose $s$ uniformly in $(0,1/2)$. Round $e_i$ to zero if $e_i<s$, to one if $e_i>1-s$, and to $1/2$ otherwise. Except at finitely many boundary points, the neighbor of any zero-weight endpoint of a disagreement has weight one. The expected rounded weight at each vertex is $e_i$, so some rounded cover has weight less than three.

Set aside inactive vertices. With no weight-one vertex, there are at most five active vertices. With one weight-one vertex, a zero-weight active vertex could have at most one neighbor, which is impossible. This leaves at most four active vertices. With two weight-one vertices there is at most one half-weight vertex, so the other active vertices form an independent set. Every such vertex must be joined to both centers by one edge of each color. The centers cannot be joined by a disagreement edge, since summing red degrees minus blue degrees over both centers already gives zero from their edges to the other vertices. The two possible red-blue orientations of these other vertices occur equally often by balance at either center. The disagreement graph is consequently $K_{2,2s}$ for some integer $s\ge1$.

Three or fewer active vertices cannot support a nonempty balanced disagreement graph. On four active vertices every degree is two, so the disagreements form an alternating four-cycle.

## The local inequality

Select the same set $U$ of $k$ indices on both sides. Set $C=A[U,U]$, $E=B[U,U]$, and $Y=X[U,U]$. Define
$$
 r_i=1-\sum_jY_{ij},\quad s_j=1-\sum_iY_{ij},\quad
 t=\sum_{i\notin U}e_i.
$$
Nonnegativity and double stochasticity give $Y,r,s,t\ge0$ and $t\ge k-\sum_{ij}Y_{ij}$. In fact the last right-hand side is the incoming mass from outside $U$, bounded by the total off-diagonal row mass outside $U$. The $U\times U$ block of the intertwining equation gives
$$
  -s_j\le(CY-YE)_{ij}\le r_i.
$$
The right inequality bounds the contribution of row $i$ outside $U$ and the left inequality bounds the contribution of column $j$ outside $U$. We also have the transposition inequalities
$$
 Y_{ij}+Y_{ji}\le Y_{ii}+Y_{jj}.
$$
The objective $k-\operatorname{tr}Y+t$ equals $T$ for the actual $X$. Minimizing it over the displayed necessary conditions gives a lower bound on $T$.

**Finite lemma.** This local objective is at least three for every pattern in the following table.

| Pattern | Enumeration | Count |
|---|---|---:|
| Four-cycle and a witness | Generate the unordered pairs of four-vertex graphs with identical labeled degree vectors and all four rows different. Let $j$ be the vertex opposite vertex zero in the disagreement cycle. Append a fifth vertex with the same neighborhood on both sides and different incidence to zero and $j$. | 96 |
| Five active vertices | Generate every unordered pair of five-vertex graphs with identical labeled degree vectors and all five rows different. | 246 |
| Two centers and four other vertices | Prescribe the four edges to each center in the disagreement graph, with two vertices of each red-blue orientation. Choose arbitrarily the common edge status of the center pair and of the six pairs among the other vertices. | 128 |

Here unordered pairs suffice because interchanging the graphs transposes $Y$, interchanges the row and column bounds, and preserves the objective. The centers pattern covers both graph orders by labeling the two orientations. Every pattern in the table is generated by bit masks on unordered vertex pairs.

**Exact verification of the lemma.** Write the inequalities as $Mz\le h$, $z\ge0$, with $z=(\operatorname{vec}Y,t)$ and objective $k+c^Tz$. For each pattern the data file supplies a positive integer $d$ and an integer vector $v\le0$. The checker verifies entrywise
$$
 M^Tv\le dc,\qquad kd+h^Tv\ge 3d.
$$
It follows by multiplication and addition that
$$
 d(k+c^Tz)\ge kd+v^TMz\ge kd+v^Th\ge3d.
$$
Running `python3 verify_deficit.py` regenerates the pattern list and constraint matrices, then checks all 470 certificates with integer arithmetic. It reports a minimum certified bound of three in each of the three families. A numerical solver was used to discover multipliers. The verification path uses only the Python standard library and integer comparisons for all proof obligations.

## Applying the finite lemma

If five vertices are active, all disagreements are internal to those five, so their two induced graphs have identical labeled degree vectors. The second family applies.

If there are at least six active vertices, the structure theorem gives two centers with at least two other vertices of each orientation. Taking the centers and two vertices of each orientation gives the third family, regardless of the adjacencies to omitted vertices.

If four vertices are active, transposing a pair of opposite vertices of the disagreement cycle changes its red edges into its blue edges. The only other two potential internal edges are the opposite pairs themselves and are preserved. If every exterior vertex has equal incidence to the chosen pair, this transposition is an isomorphism of the full graphs. Otherwise an exterior vertex distinguishes the pair. Both graphs have the same edges to this exterior vertex because all disagreements are internal to the four-cycle. This gives the first family.

Thus for $T<3$, either the aligned graphs agree or a single transposition yields an isomorphism. This proves both lower bounds. The proof is constructive: given a feasible $X$ with $D<3$, an isomorphism is obtained in $O(n^3)$ arithmetic operations by computing the maximum-weight degree-preserving assignment, comparing the aligned graphs, and in the four-cycle case swapping opposite vertices. This has no consequence for the complexity of graph isomorphism. By the theorem, such an $X$ exists only when the graphs are isomorphic, and no efficient method is known for finding a feasible $X$ with $D<3$ when one exists.

## Attainment

Index the vertices of $C_6$ cyclically by $0,\ldots,5$. Label the two triangles of $2K_3$ by $0,1,2$ and $3,4,5$. Set $X_{ij}=1/2$ when $i\equiv j\pmod3$, and zero otherwise. Each vertex has one neighbor in each of the other two residue classes in both graphs, giving $AX=XB$. Each row has two entries of $1/2$, so $D=6-12/4=3$. The graphs have different numbers of connected components. Adding the same isolated vertices to both graphs and identity entries to $X$ realizes equality at every order $n\ge6$.

## Related work

Ramana, Scheinerman and Ullman study the linear fractional-isomorphism relation. Section 4.4 of *Continuous optimization methods for the graph isomorphism problem* penalizes non-binary doubly stochastic matrices with the squared Frobenius norm; as we understand its Lemma 4.15, it shows that $\|X\|_F^2\le n$ with equality exactly at permutation matrices. This reading must be checked against the published text before it is cited. The supplied open-source attempt gives the explicit deficit guarantee $1/(4n^2)$. The search did not locate the sharp constant three or the stronger universal assignment-weight gap. Priority remains unverified. [Fractional isomorphism of graphs](https://www.sciencedirect.com/science/article/pii/0012365X94902410) · [Continuous optimization methods](https://academic.oup.com/imaiai/article/14/2/iaaf011/8114479) · [Supplied attempt](https://we-solve.github.io/contributions/graph-isomorphism-in-polynomial-time/attempt-1/r1/)
