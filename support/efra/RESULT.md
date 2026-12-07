# A full-population E365 exponent below one fifth

Let $S(X)=\#\{1\le n\le X:n,n+1\text{ are powerful}\}$. On the pinned E365 complementary count and ordinary determinant inputs, the argument below yields

$$
S(X)\ll_\varepsilon X^{\rho+\varepsilon},\qquad
\rho=\frac{792193}{3973536}=0.1993672638\ldots,
\qquad \varepsilon>0.
$$

The margin below $1/5$ is $12571/19867680$. In particular $S(X)=O(X^{0.1994})$. The eight residual bidegrees, including $(2,2)$, satisfy the uniform bound with exponent $1993/10000+\varepsilon$ across all remaining dyadic profiles and all realized skews. The inherited complement therefore determines the combined exponent. Independent ordinary review of the new argument, the inherited complement, the certificates and the global sum passed. Source-owner acceptance and end-to-end Lean verification are pending. [Independent review](REVIEW.md) · [E365 programme #334](https://github.com/CheyLoveday/erdos-code/issues/334) · [EFRA referral controller #33](https://github.com/CheyLoveday/EFRA/issues/33) · [Inherited complement](https://github.com/CheyLoveday/erdos-365-counting/blob/bb63b6d02333cd3a22db8d56e34e367b1289971c/qualification/m1-87-400/PROOF.md#L15-L35)

## 1. The original population and its complement

In a shell $x\le n<2x$ write the canonical positive squarefree-kernel representations $n=b^3u^2$, $n+1=d^3v^2$. The reduced ratios $s=b/d$, $t=v/u$ determine the four original coordinates. In a dyadic box write $b\asymp B$, $d\asymp E$, $A=B/E$, $BE=x^\psi$, $Q=1-3\psi/2$ and $m=9\psi Q/8$. Choose $B,E$ as powers of two at least one, with the first bin including kernel one. Then $u\asymp x^{1/2}B^{-3/2}$ and $v\asymp x^{1/2}E^{-3/2}$. The inherited compact-range producer assigns sources to the original angular grid with $M=\lceil x^{(1+\delta)m}\rceil$ and boundedly many factors per interval, of bounded degree and polynomial height. Here $\delta>0$ is chosen for the final error allowance. [Source and cover](https://github.com/CheyLoveday/erdos-365-counting/blob/bb63b6d02333cd3a22db8d56e34e367b1289971c/qualification/m1-87-400/PROOF.md#L5-L23)

The complement first charges sources with $bd\le x^\rho$ or $uv\le x^\rho$ by the Pell and Thue fibre bounds. The remaining boxes are in the compact range $\psi,Q\ge\rho/2$ for large $x$. The corrected independent Taylor-basis comparisons for $(5,4)$ and $(6,3)$ restrict each unpaid exact factor to bidegree at most $(5,3)$. Graph and ruling factors are then charged directly using the signed-level argument. Singular rational points and geometrically reducible factors cost boundedly many points per occurrence. For $\psi\le51/200$ or $\psi\ge463/1000$, the $(5,1)$ or $(1,4)$ auxiliary graph gives the whole count there. Each determinant comparison at a zero-slack bound of $\rho$ can use prime scale $x^{\rho+\delta}/M$, which exceeds $x^{\rho-m}$ by a factor of order $x^{\delta(1-m)}$. This absorbs fixed constants while charging at most $O_\varepsilon(x^{\rho+\varepsilon})$ per box. It leaves only $51/200\le\psi\le463/1000$ and the eight bidegrees $(2,2),(2,3),(3,2),(3,3),(4,2),(4,3),(5,2),(5,3)$ on primitive geometrically integral assigned factors. [Corrected complement](https://github.com/CheyLoveday/erdos-365-counting/blob/bb63b6d02333cd3a22db8d56e34e367b1289971c/qualification/m1-87-400/PROOF.md#L15-L35) · [Correction and ordinary review](https://github.com/CheyLoveday/erdos-365-counting/blob/bb63b6d02333cd3a22db8d56e34e367b1289971c/qualification/m1-87-400/INDEPENDENT_REVIEW.md#L5-L20)

Orient each box so $A\ge1$. If necessary invert both ratios and take the reciprocal polynomial. An occupied irreducible factor is divisible by neither coordinate, so reciprocity preserves its exact bidegree. The original starts and interval indices are retained and the signed gap after orientation is $\pm1$. The centered coordinates are $S=s/A$, $T=t/A^{3/2}$, $w=\sqrt S$ and $z=T-w^3$. They satisfy $|z|\ll x^{-1}$. Write $y$ for the positive seed of the original interval, or its inverse after reversal. Then $w=y+U$ with $|U|\ll 1/M$. With $\Delta=x^{-m}$ this gives $|U|\ll\Delta$. Use disjoint elementary cells $[y_j,y_{j+1})$ with $y_j=\sqrt{(1+j/M)/2}$ for $0\le j\le3M$, extending the formula by one step for the last cell. In the reversed orientation invert these cells. Each cell has length $\asymp 1/M$, lies at distance $O(1/M)$ from its seed and belongs to a common fixed compact subset of $(0,\infty)$. Their role is to measure the set of indices. The sources assigned to an index still have their original, possibly overlapping windows. [Original grid](https://github.com/CheyLoveday/erdos-365-counting/blob/bb63b6d02333cd3a22db8d56e34e367b1289971c/published/v1.0.3-preprint/source/MANUSCRIPT.md#L154-L170)

## 2. A lower bound from an integer cusp polynomial

Fix an occupied interval and its primitive integral factor $F(s,t)$ of exact bidegree $(r,q)$. Put $d_0=2r+3q$, $R=A^{1/2}$ and

$$
f(U,z)=R^{-d_0/2}F\bigl(A(y+U)^2,A^{3/2}((y+U)^3+z)\bigr),
\qquad K=\bigl\|f(\Delta\xi,x^{-1}\zeta)\bigr\|_{\rm coeff}.
$$

All coefficient norms below may be taken as the maximum norm. With the centered height $H=\max_{i,j}|[s^it^j]F|A^{i-r/2+3(j-q/2)/2}$ from M1.03, the unscaled polynomial $f/H$ has uniformly bounded coefficients. The integer polynomial $P(w)=F(w^2,w^3)$ has degree at most $d_0$. It is nonzero. The kernel of substitution is the principal ideal $(t^2-s^3)$, as follows by reducing to degree at most one in $t$ and separating even and odd powers of $w$. If an irreducible assigned factor is a multiple of that generator, it is associated to it. Such a factor carries no genuine source because the signed gap implies $t^2-s^3\ne0$.

Let $P^{\rm hom}(X_1,X_2)=X_2^{d_0}P(X_1/X_2)$, homogeneous of degree $d_0$. This includes every case where $\deg P<d_0$. For

$$
g_y=\begin{pmatrix}\sqrt{R\Delta}&Ry/\sqrt{R\Delta}\\0&1/\sqrt{R\Delta}\end{pmatrix},
\qquad
\lambda(y)=\min_{v\in\mathbb Z^2\setminus\{0\}}\|g_y^{-1}v\|_2,
$$

the determinant of $g_y$ is one and

$$
f(\Delta\xi,0)=\Delta^{d_0/2}(P^{\rm hom}\circ g_y)(\xi,1).
$$

For a shortest vector in $g_y^{-1}\mathbb Z^2$, choose an integral basis containing its preimage in $\mathbb Z^2$. That preimage is primitive by minimality. Subtract a multiple of the shortest vector from the second transformed basis vector to make its parallel component at most $\lambda(y)/2$. Its perpendicular component has magnitude $1/\lambda(y)$. The shortest length has an absolute upper bound. For instance, in the range $R\Delta\le1$ proved below, apply the pigeonhole principle to the fractional parts of multiples of $Ry$ with indices from $0$ to $\lceil(R\Delta)^{-1/2}\rceil$. The resulting nonzero $(p,q)$ has both $|(p-Ryq)/\sqrt{R\Delta}|$ and $|q\sqrt{R\Delta}|$ bounded. Thus the basis change $V\in\mathrm{GL}_2(\mathbb Z)$ has $\|g_y^{-1}V\|\ll1/\lambda(y)$. The polynomial $P^{\rm hom}\circ V$ has a nonzero integer coefficient. Expanding its substitution into $P^{\rm hom}\circ g_y$ proves

$$
  K\gg_{d_0}\Delta^{d_0/2}\lambda(y)^{d_0}.
  \tag{1}
$$

This estimate uses the actual assigned integral equation at each seed and is uniform in its coefficients, including arbitrary approaches to the cusp kernel. In the general binary-form bound the loss can occur. The polynomial $P(w)=(w-1)^{d_0}$ at $R=y=1$ has restricted coefficient norm $\Delta^{d_0}$ and $\lambda(y)=\sqrt\Delta$ for $0<\Delta<1$. This tests the pointwise estimate on integral forms without any source assignment.

## 3. The average over the original grid

On every nonempty box, $A\ll BE$ and $A\ll x^{2/3}/(BE)$ because the kernel sizes are at least 1 and at most a constant times $x^{1/3}$. This also holds if the lower endpoints are arbitrary positive real numbers, since an actual point in $[B,2B]\times[E,2E]$ forces $B,E\ge1/2$. Consequently $R\Delta\ll x^{\min(\psi,2/3-\psi)/2-m}\le x^{-m/9}$ up to a fixed factor. For $\psi\le1/3$ use $m\ge9\psi/16$, and for $\psi\ge1/3$ use $m\ge9(2/3-\psi)/16$. The compact residual has $m$ bounded away from zero, so $R\Delta\le1$ for sufficiently large $x$, uniformly.

For $0<v<1$, the event $\lambda(y)<v$ implies there are integers $p,q$ with

$$
1\le q\le v/\sqrt{R\Delta},\qquad
|p-Ryq|<v\sqrt{R\Delta}.
$$

The option $q=0$ has length at least 1. Change both signs if needed. For each admissible $q$ a fixed positive compact range of $y$ gives $O(Rq)$ possible $p$ since $R\ge1$. Each has a window of length at most $2v\sqrt{R\Delta}/(Rq)$. Summing gives measure $O(v^2)$, including the case where the bound on $q$ is below 1.

Across each elementary cell the map $g_{y'}^{-1}g_y$ is a shear with off-diagonal entry $(y-y')/\Delta=O(1)$, since $1/M\le\Delta$. Hence $\lambda(y')\ll\lambda(y)$ throughout the cell of $y$. The measure bound on these disjoint cells proves

$$
\#\{I:\lambda(y_I)<v\}\ll Mv^2\quad(0<v\le1),\qquad
\sum_I\lambda(y_I)^{-\alpha}\ll_\alpha M\quad(0<\alpha<2).
\tag{2}
$$

For thresholds within a fixed factor of 1 use the bound $O(M)$, and for the negative moment sum the dyadic bands below 1. This includes exceptionally short lattice vectors and uses the discrete number of assigned intervals. The two-dimensional rational-approximation count is related to the short-vector tails in Plymesser's use of Reuss lattices. Here the moment enters a coefficient lower bound on the original cusp polynomial. [Plymesser, Lemmas 6.1–6.2](https://hexagonmath.org/pdf/2611.00602v1#page=10)

## 4. The same tuple in the real and modular determinants

Take a fixed ambient rectangle $(a,c)$ containing $(r,q)$. Put

$$
\ell=(a-r+1)(c-q+1),\quad h=(a+1)(c+1)-\ell,\quad N=\binom h2,
\qquad C=h(a\psi+cQ)/2 .
$$

For a tuple of $h$ sources in one smooth class, consider the exterior vector of the $h$ evaluation rows on all columns. The integer columns are $b^i d^{a-i}v^j u^{c-j}$ for $0\le i\le a$, $0\le j\le c$. If the rank is $h$, the vector of integer minors is a nonzero integer multiple of the signed complementary minors of the $\ell$ monomial shifts of $F$. Those shift minors have gcd 1 because $F$ is primitive and multiplication by its nonzero reduction is injective over every residue field. Every evaluation minor is divisible by $p^N$ in a smooth class, so the integer multiple is divisible by $p^N$. Use the determinant-one diagonal change with entries $A^{i-a/2+3(j-c/2)/2}$ on the shift side and its inverse on evaluation rows. The centered shift norm is $\gg H^\ell$ because the common weights of the shift rows multiply to 1, and the wedge of shifts of every nonzero unit-norm coefficient vector has a positive minimum by compactness. On the evaluation rows this scaling leaves the real sections $S^i T^j$ times row clearing factors of order $x^{(a\psi+cQ)/2}$. Thus the centered exterior vector of the cleared evaluation rows is bounded below by $\gg p^NH^\ell$ at full quotient rank. This is the primitive quotient of M1.03. [Smooth classes and complementary minors](https://github.com/CheyLoveday/erdos-365-counting/blob/bb63b6d02333cd3a22db8d56e34e367b1289971c/qualification/m1-87-400/PROOF.md#L25-L35)

For a real upper bound, order the weights $im+j$ of all pairs of nonnegative integers $(i,j)$, with multiplicity, as $w_1\le w_2\le\cdots$. Adjoin the $\ell$ least-weight monomial shifts of $f/H$ in $U,z$ to any selected $h$ of the real sections. These are auxiliary columns in the real estimate. All the added columns vanish at the same $h$ actual points. Work in a fixed monomial coefficient space containing every section and shift for the selected rectangle and the compact range of $m$. Equip that space with the Euclidean inner product, taking wedges in that norm. It and the coefficient maximum norm are equivalent in the fixed dimension. In the scaled variables $(\xi,\zeta)$ the exterior norm of the added columns is

$$
\gg (K/H)^\ell x^{-\sum_{j=1}^{\ell}w_j}.
$$

Indeed the scaled polynomial divided by its coefficient norm has coefficient norm 1. Multiplication by it preserves independence of the distinct monomials, and compactness gives a uniform positive lower bound for the wedge at these fixed dimensions. The list of possible monomial choices as $m$ varies is finite because $m$ stays in a fixed positive compact range. The coefficients of the augmented columns before diagonal scaling in $(U,z)$ are uniformly bounded. A nonzero coefficient minor of the augmented wedge uses $h+\ell$ distinct monomial coordinates, so its norm after scaling is $O(x^{-\sum_{j=1}^{h+\ell}w_j})$.

Evaluation is a bounded linear functional on this fixed space because $|U/\Delta|$ and $|xz|$ are bounded. Project the original columns orthogonally off the span of the added ones. This leaves their evaluations unchanged, and the exterior norm of the projected columns equals the augmented wedge norm divided by the wedge norm of the added columns. Applying this to each set of $h$ real sections bounds the same cleared exterior vector from above by

$$
\ll x^{C-W}(H/K)^\ell,\qquad W=\sum_{j=\ell+1}^{h+\ell}w_j.
$$

Only the original ambient columns enter the modular determinant. Comparing its upper and lower bounds cancels $H^\ell$, and (1) gives the necessary full-rank condition

$$
p^N\ll x^{C-W+d_0 m\ell/2}\lambda(y)^{-d_0\ell} .
\tag{3}
$$

For each occurrence use the inherited bounded prime list at scale

$$
x^\gamma\max\bigl(1,x^{(C-W+d_0m\ell/2)/N}\lambda(y)^{-d_0\ell/N}\bigr)
$$

for an arbitrarily small fixed $\gamma>0$. The source-wise cleared derivative and denominator are nonzero integers of polynomial size, so a list of bounded length at this scale supplies a good prime for each nonsingular source. The lower bound $x^\gamma$ on the scale makes this uniform. Each class then has rank below $h$ by (3), including classes with fewer than $h$ points. Its kernel contains a polynomial not divisible by $F$ because the space of all multiples of $F$ inside the rectangle has dimension exactly $\ell$. Bézout and the injectivity of the original reduced ratios give boundedly many sources in a class, with constants depending on the fixed rectangle. The smooth labels across the prime list number at most a constant times the scale. Therefore, if $\alpha=d_0\ell/N<2$, (2) and the bounded number of factors per interval give the estimate for the whole box and shape with exponent

$$
  m+\max\left(0,\frac{C-W+d_0m\ell/2}{N}\right)+\varepsilon .
  \tag{4}
$$

The exponent of the grid slack is $m\delta$, and the prime slack is $\gamma$. Choose both within the final $\varepsilon$. The proof counts every source on the fixed original assignment. Distinct factors with identical cusp polynomials carry their own bounded contribution on each interval. Exceptional intervals use the full negative moment instead of a bound that requires a generic seed. [SPRoUT weighted occurrence transfer](https://github.com/CheyLoveday/sprout/blob/7e2e1c1ac9d03ea07a65a351abeb1f95480095b6/formal/specs/f2-weighted-v1.md)

## 5. Certified finite budgets and global sum

The number of weights $im+j$ at most $t$ is bounded by $(t+1+m)^2/(2m)$. The unit squares based at those pairs lie within the continuous triangle of weight at most $t+1+m$, with disjoint interiors. Consequently $w_j\ge\sqrt{2mj}-(1+m)$ and we may use the uniform lower bound

$$
W\ge h\bigl(\sqrt{2m\ell}-1-m\bigr).
$$

The certificate uses the ambient rectangle $(2048,1024)$ for $(2,2)$ and $(1536,1024)$ for every other shape. It partitions the complete interval $[51/200,463/1000]$ into 20,800 closed subintervals of width $1/100000$. The maximum of the linear clearing cost is taken at a cell endpoint. Concavity gives the lower and upper values of $m$ from the endpoints and the vertex $1/3$. The square root is bounded from below by an integer square root after scaling by $100000^2$. All comparisons use exact rationals. The table rounds the resulting upper bounds upward to eight decimal places. [Finite arithmetic certificate](check_budget.py)

| Exact shape | Quotient rank $h$ | Upper bound in (4) before $+\varepsilon$ |
| --- | ---: | ---: |
| $(2,2)$ | 6144 | 0.19919736 |
| $(2,3)$ | 6655 | 0.19756349 |
| $(3,2)$ | 6143 | 0.19839333 |
| $(3,3)$ | 7677 | 0.19625794 |
| $(4,2)$ | 7166 | 0.19686485 |
| $(4,3)$ | 8699 | 0.19525547 |
| $(5,2)$ | 8189 | 0.19571627 |
| $(5,3)$ | 9721 | 0.19446152 |

All eight moments have $0<\alpha<2$. Together with the complementary count from section 1, every dyadic box costs $O_\varepsilon(x^{\rho+\varepsilon})$. All constants can be chosen uniformly. The source producer has uniform constants on the compact product range, the residual has only eight shapes and two fixed rectangles, and estimates (1)–(4) are uniform in the oriented ratio and the assigned factor. For each $x$ the shell uses $O((1+\log x)^2)$ dyadic boxes, including those where a canonical squarefree kernel equals 1. The finite initial range and the sum of dyadic shells up to $X$ are absorbed in the stated bound. The combined exponent comes from the original complementary count. The uniform eight-shape bound supplies the full residual in this assembly.

## Sources and replay

The inherited counting revision is standalone `bb63b6d02333cd3a22db8d56e34e367b1289971c`, identical to canonical erdos-code `e20db2f57479595922242fdd24c8ec3243df9b3f:research/papers/p0365-counting` at tree `ebb6d4a23e1c26aef6d79dfebc2010eb6a652d42`. The ordinary inputs are M1.01–03, the complementary jet-basis certificate and the original graph/ruling proof, including the exact Stewart Thue input. [Canonical tree](https://github.com/CheyLoveday/erdos-code/tree/e20db2f57479595922242fdd24c8ec3243df9b3f/research/papers/p0365-counting) · [Complementary source review and certificate](https://github.com/CheyLoveday/erdos-365-counting/tree/bb63b6d02333cd3a22db8d56e34e367b1289971c/archive/erdos-code/var/validation/p0365-subquarter-deep-review-20261125/screened/review) · [Stewart, pp. 795–796](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s0894-0347-1991-1119199-x_0.pdf#page=3)

SnakeMath planned the full-population cover, coefficient bound, finite budget and aggregate at digest `1f4c4aba1280212bfc942db0a8beaed764024f8521c8f78ab41e501789ac4067`. The odskills map-first method kept the complementary bound and residual budgets on the same counted population. For a local replay use `python3 docs/e365-global-exponent/check_budget.py` from the EFRA root. [Attack plan](PLAN.md) · [SnakeMath manifest](Mathfile.yaml) · [Pinned map-first method](https://github.com/CheyLoveday/odskills-public/blob/d599f53fd5e5b4953a38fe51196941359b8f8fc6/skills/mathematics/reframe-mathematical-bottleneck/runbooks/map-quantitative-theorem-closure.md)

The local finite replay passed in all eight shapes. The inspected and pinned `frontier_global_profile.py` and `frontier_exact.py` reproduced both inherited independent-jet maxima and all four profile endpoints from fresh scratch copies. A separate exact symbolic check confirmed the skew normalization and the two directions of the cell shear on a nonzero integer cusp polynomial. The proof of the moment bound and its use in (3)–(4) are ordinary arguments above.
