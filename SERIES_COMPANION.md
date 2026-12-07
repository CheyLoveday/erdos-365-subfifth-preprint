# Erdős 365 — Three successive counting theorems

Comparative proof companion · Chey Loveday

The [series index](SERIES.md) links the three preprints, their repository archive DOIs, and their verification records.

## Three bounds for the same counting function

**Definition.** An integer $n\ge1$ is powerful if

```math
\forall p\text{ prime},\qquad p\mid n\Longrightarrow p^2\mid n.
```

Define

```math
S(X)=\#\{n\in\mathbb N:1\le n\le X,\  n,n+1\text{ powerful}\}.
```

The cutoff applies to the smaller endpoint. In particular, $n+1$ need not be at most $X$.

**THEOREM I.**

```math
\boxed{ \forall\varepsilon>0,\qquad S(X)\ll_\varepsilon X^{333/1400+\varepsilon}. }
```

**THEOREM II.**

```math
\boxed{ \forall\varepsilon>0,\qquad S(X)\ll_\varepsilon X^{87/400+\varepsilon}. }
```

**THEOREM III.**

```math
\boxed{ \forall\varepsilon>0,\qquad S(X)\ll_\varepsilon X^{792193/3973536+\varepsilon}. }
```

In particular,

```math
\boxed{S(X)=O(X^{997/5000})=O(X^{0.1994}).}
```

The unresolved Erdős conjecture is

```math
\exists A,C>0\quad\forall X\ge2,\qquad S(X)\le C(\log X)^A.
```

All three theorems count the complete original population.

The exposition below reconstructs the load-bearing arguments in hierarchical Lamport form. Large finite certificates and certain inherited analytic results remain explicitly identified source lemmas rather than being reproduced in their entirety.

## Part A. Common mathematical architecture

### A1. Canonical arithmetic reduction

**Assume** $n,n+1$ are positive powerful integers.

**Prove** There exist unique positive integers $b,d,u,v$, with $b,d$ squarefree, satisfying

```math
n=b^3u^2,\qquad n+1=d^3v^2.
```

#### ⟨1⟩1. Every powerful integer has a unique square–cube representation.

**Proof.** For each prime exponent $e\ge2$, write

```math
e=2a+3c,\qquad c\in\{0,1\}.
```

Parity determines $c$, and then

```math
a=\frac{e-3c}{2}\ge0
```

is uniquely determined.

Consequently,

```math
b=\prod_{e\text{ odd}}p, \qquad u=\prod_p p^{(e-3c)/2}.
```

The representation is unique. The integer $1$ corresponds to $b=u=1$.

#### ⟨1⟩2. Consecutiveness imposes cross-endpoint coprimality.

Since

```math
\gcd(n,n+1)=1,
```

we obtain

```math
\gcd(bu,dv)=1.
```

In particular,

```math
\gcd(b,d)=\gcd(u,v)=1.
```

No corresponding condition is imposed on $\gcd(b,u)$ or $\gcd(d,v)$.

#### ⟨1⟩3. The original Diophantine equation is

```math
\boxed{d^3v^2-b^3u^2=1.} \tag{A1}
```

**QED.** By ⟨1⟩1–3.

### A2. Exact geometric representation

Define

```math
s=\frac bd,\qquad t=\frac vu.
```

By A1, both fractions are reduced.

#### ⟨1⟩1. The map from original starts to rational points is injective.

A positive reduced rational pair $(s,t)$ uniquely recovers the four coordinates $b,d,v,u$.

These coordinates recover

```math
n=b^3u^2.
```

Thus counting admissible rational points gives an upper bound for the number of original starts.

#### ⟨1⟩2. The original gap becomes a normal displacement from the cusp.

Divide (A1) by $d^3u^2$:

```math
\boxed{ t^2-s^3=\frac{1}{d^3u^2}. } \tag{A2}
```

Equivalently,

```math
t^2=s^3\left(1+\frac1n\right).
```

The original rational points therefore lie close to the algebraic cusp

```math
t^2=s^3.
```

Equation (A2) gives the exact displacement of an original source from the cusp.

The geometry supplies upper bounds. The original integer coordinates supply divisibility, integrality and lower bounds.

### A3. Dyadic profiles and scale separation

**Take** a shell

```math
x\le n<2x.
```

Partition the squarefree kernels into dyadic boxes

```math
b\asymp B,\qquad d\asymp E.
```

Introduce

```math
BE=x^\psi,\qquad Q=1-\frac32\psi,
```

and

```math
U=x^{1/2}B^{-3/2},\qquad V=x^{1/2}E^{-3/2}.
```

Then

```math
u\asymp U,\qquad v\asymp V, \qquad UV=x^Q.
```

The two principal product scales are therefore

```math
\boxed{BE=x^\psi,\qquad UV=x^{1-3\psi/2}.}
```

The geometric interval exponent is

```math
m(\psi)=\frac98\psi Q =\frac98\psi-\frac{27}{16}\psi^2. \tag{A3}
```

Its maximum is

```math
\max_{0\le\psi\le2/3}m(\psi) =\frac3{16},
```

attained at $\psi=1/3$.

### A4. Two elementary counting complements

#### ⟨1⟩1. Fixed kernel product

Fix $D=bd$.

From (A1),

```math
(2n+1)^2-D(2Duv)^2=1. \tag{A4}
```

This is a Pell equation in the original source coordinates.

For fixed nonsquare $D$, positive norm-one units grow exponentially. Consequently, the number of starts in the field up to height $X$ is $O(1+\log X)$, uniformly in $D$.

The square $D$ case has no positive source, since the resulting difference of two squares equals one.

Summing over $D\le Y$ gives

```math
\boxed{ \#\{n\le X:bd\le Y\} \ll Y(1+\log X). }
```

#### ⟨1⟩2. Fixed multiplier product

Fix $u,v$. Then

```math
v^2d^3-u^2b^3=1
```

is a primitive binary cubic equation at a nonzero level.

Stewart's quantitative bound for content-one separable cubics at level 1 gives a coefficient-uniform count of primitive solutions. It allows separable reducible cubics. [Paper I proof notes](https://github.com/CheyLoveday/erdos-365-subquarter-preprint/blob/v1.0.3-preprint/PROOF_NOTES.md)

The number of positive pairs with $uv\le Y$ is

```math
O(Y(1+\log Y)).
```

Hence the multiplier complement also satisfies

```math
\boxed{ \#\{n\le X:uv\le Y\} \ll Y(1+\log Y). }
```

The implied constant here uses the stated quantitative Thue theorem.

#### ⟨1⟩3. Reduce to compact profiles.

For a proposed counting exponent $\theta>0$, charge the populations

```math
bd\le x^\theta \quad\text{or}\quad uv\le x^\theta
```

using ⟨1⟩1–2.

For sufficiently large $x$, the remaining actual boxes satisfy

```math
\psi,Q\ge\theta/2.
```

This compactness permits uniform degree choices, prime scales and analytic constants in the residual counting argument.

## Part B. Paper I: coupled real and modular determinants

### Theorem I

```math
S(X)\ll_\varepsilon X^{333/1400+\varepsilon}.
```

Construct an auxiliary curve containing the original arithmetic sources, then force a second polynomial relation by bounding the same integer determinant from above in the real metric and from below through prime-power divisibility.

The proof architecture is

Original arithmetic population

$d^3v^2-b^3u^2=1$

Common interval cover and coarse polynomial

$F(s,t)=0$

**Real estimate**

$|\mathcal D|<p^{28}$

**Modular estimate**

$p^{28}\mid\mathcal D$

Determinantal rank restriction

$\mathcal D=0$

Graph and ruling decomposition

$\zeta=A(\xi)/B(\xi)$

Resultant and Thue counting

$O_\varepsilon(x^\varepsilon)\text{ per class}$

### I.1. The common approximate determinant cover

**Assume** an actual dyadic box in the compact profile range.

Set

```math
M=\left\lceil x^{(1+\delta)m(\psi)}\right\rceil, \qquad \delta>0.
```

**Prove** the sources in each interval of a common $O(M)$-interval cover lie on a nonzero integer polynomial of uniformly bounded degree and polynomial height.

#### ⟨1⟩1. Establish small local coordinates.

For an interval

```math
a\le s\le a(1+1/M),
```

put

```math
z=(s/a)^{1/2}-1, \qquad \beta=t/a^{3/2}-(1+z)^3.
```

The original equation implies

```math
z=O(M^{-1}),\qquad \beta=O(x^{-1}).
```

#### ⟨1⟩2. Construct an integer evaluation matrix.

Take a rectangle of monomials

```math
0\le i\le a_0,\qquad 0\le j\le c_0,
```

with

```math
h=(a_0+1)(c_0+1).
```

For each original source, the integer row has entries

```math
b^id^{a_0-i}v^ju^{c_0-j}.
```

After restoring the local coordinates, the monomial functions are

```math
(1+z)^{2i} \big((1+z)^3+\beta\big)^j.
```

The integer clearing factor for an $h$-row determinant has exponent

```math
C=\frac h2(a_0\psi+c_0Q).
```

Crucially, this depends on the products of box scales, rather than requiring a bounded ratio $B/E$.

#### ⟨1⟩3. Bound the determinant through weighted monomials.

Each local monomial $z^i\beta^j$ has exponent weight

```math
(1+\delta)m(\psi)i+j.
```

Repeated exponent pairs contribute zero to an alternating determinant.

The sum of the first $h$ distinct-pair weights admits a quadratic-lattice counting estimate.

At leading order, the real determinant saving is

```math
\frac{2\sqrt2}{3} h^{3/2}\sqrt{(1+\delta)m}.
```

Choose the rectangle aspect ratio to balance $a_0\psi$ and $c_0Q$. At zero slack the critical equality is

```math
m=\frac98\psi Q.
```

The factor $1+\delta$ provides a strict margin.

Sufficiently large fixed rectangular degrees therefore force every relevant integer determinant to have absolute value below one.

#### ⟨1⟩4. Infer a single polynomial relation.

Every maximal minor vanishes. The complete evaluation matrix has rank below $h$.

A nonzero integer relation is obtained by cofactor completion, giving

```math
C_I(s,t)=0
```

for every original source assigned to the interval.

Its degree is bounded independently of $x$, and its coefficients have polynomial height in $x$.

**QED.** By ⟨1⟩1–4.

Fix the slack, then the degree and uniform height constants, then the large-height threshold. After these choices the profile, interval and actual source population may vary.

### I.2. Smooth residue classes

Factor $C_I$ into primitive rationally irreducible factors.

Singular rational points contribute $O(1)$ per factor. For each nonsingular source on a factor $F$, some partial derivative is nonzero.

Clear that derivative and the source denominators to form a nonzero integer witness of polynomial size in $x$.

Choose a bounded list of primes of size comparable to a scale $T$, whose product exceeds the witness bound.

Not every prime in the list can divide the witness. Therefore each nonsingular source has at least one good prime satisfying

```math
p\nmid du
```

and a nonvanishing reduced partial derivative.

Assign the source to its first good prime and its residue label.

Each fixed prime contributes $O(p)$ smooth residue labels. Thus the bounded prime list supplies

```math
O(T)
```

classes per factor.

Each subsequent determinant uses one interval, one factor, one prime and one residue class. Rows from independently selected primes cannot be combined.

### I.3. The eight-column determinant

Two alternative rectangles are used:

```math
(3,1),\qquad (1,3).
```

The direct integer row is

```math
\begin{aligned} R_D=\big(&d^3u,bd^2u,b^2du,b^3u,\\ &d^3v,bd^2v,b^2dv,b^3v\big). \end{aligned}
```

The inverse integer row is

```math
\begin{aligned} R_I=\big(&du^3,du^2v,duv^2,dv^3,\\ &bu^3,bu^2v,buv^2,bv^3\big). \end{aligned}
```

The corresponding clearing exponents are

```math
W_D(\psi)=4+6\psi,
```

```math
W_I(\psi)=12-14\psi.
```

Select the smaller:

```math
W(\psi)=\min(W_D,W_I).
```

#### ⟨1⟩1. Obtain the real determinant bound.

After local normalisation, each row takes the form

```math
r_0(w)+\beta r_1(w),
```

where $r_1$ is supported on four columns and

```math
|\beta|\ll x^{-1}.
```

Expand multilinearly according to the number $k$ of error rows.

When $k\ge5$, the determinant vanishes because the error rows lie in a four-dimensional subspace.

For $0\le k\le4$, alternation within the two row blocks gives the Vandermonde saving

```math
a_k=\binom{8-k}{2}+\binom{k}{2}.
```

Explicitly,

```math
(a_0,a_1,a_2,a_3,a_4) =(28,21,16,13,12).
```

Therefore

```math
\boxed{ |\mathcal D| \ll \sum_{k=0}^4 x^{W(\psi)-k}M^{-a_k}. } \tag{I1}
```

#### ⟨1⟩2. Obtain the modular divisibility of the identical determinant.

Because all rows lie on one smooth residue class, a unit partial derivative gives a local polynomial parametrisation modulo $p^{28}$.

After clearing the unit denominators, the evaluation columns are polynomials in a common displacement variable $z$, where

```math
z\equiv0\pmod p.
```

The determinant is therefore divisible by

```math
p^{0+1+\cdots+7}=p^{28}.
```

Thus

```math
\boxed{p^{28}\mid\mathcal D.} \tag{I2}
```

The critical fact is that (I1) and (I2) apply to the same integer determinant.

#### ⟨1⟩3. Force rank deficiency.

Whenever the real bound satisfies

```math
|\mathcal D|<p^{28},
```

integrality and (I2) give

```math
\mathcal D=0.
```

If this holds for every eight-tuple, the complete class has rank at most seven.

Hence there exists one nonzero polynomial relation of bidegree at most $(3,1)$ or $(1,3)$, vanishing on the entire original class.

### I.4. Derive the exponent 333/1400

This is the exact scalar optimisation that determines Paper I's result.

Set

```math
T=\frac{x^{\theta+\delta}}{M}.
```

Since there are $O(M)$ intervals and $O(T)$ classes per factor, the required determinant comparison at zero slack is

```math
W(\psi)-k-a_km(\psi) \le28(\theta-m(\psi)).
```

Equivalently,

```math
\theta\ge \frac{W(\psi)-k+(28-a_k)m(\psi)}{28}.
```

Thus it suffices to choose

```math
\theta= \max_{0\le\psi\le2/3} \max\left\{ m(\psi), \max_{0\le k\le4} \frac{W-k+(28-a_k)m}{28} \right\}. \tag{I3}
```

The one-error branch of (I3) attains the maximum at $\psi=2/5$.

#### ⟨1⟩1. Locate the maximal profile.

The direct and inverse clearing exponents meet at

```math
4+6\psi=12-14\psi,
```

so

```math
\boxed{\psi=2/5.}
```

Each scalar determinant branch is increasing to the left of this profile and decreasing to its right.

At $\psi=2/5$,

```math
m=\frac9{50}, \qquad W=\frac{32}{5}.
```

#### ⟨1⟩2. Evaluate every error branch.

| $k$ | $a_k$ | Counting exponent |
| ------- | --------- | ----------------- |
| 0       | 28        | $8/35$        |
| 1       | 21        | $333/1400$    |
| 2       | 16        | $41/175$      |
| 3       | 13        | $61/280$      |
| 4       | 12        | $33/175$      |

The maximum occurs at $k=1$:

```math
\frac{\frac{32}{5}-1+ 7\cdot\frac9{50}}{28} =\boxed{\frac{333}{1400}}.
```

The positive slack and explicit ceiling estimates absorb all fixed constants in the strict determinant comparison.

**QED.** The one-error term at the direct/inverse crossover determines Paper I's exponent.

### I.5. Arithmetic counting of graphs and coordinate rulings

The determinant step does not yet count the solutions. It supplies a polynomial relation on each smooth residue class.

**Assume** the class relation has bidegree at most $(3,1)$ in the selected orientation.

**Prove** the class contains $O_\varepsilon(x^\varepsilon)$ original starts.

#### ⟨1⟩1. Decompose the auxiliary relation.

Write

```math
G(\xi,\zeta)=P_0(\xi)+\zeta Q_0(\xi).
```

Remove the common polynomial factor $D_0$:

```math
G(\xi,\zeta) =D_0(\xi)\bigl(-A(\xi)+\zeta B(\xi)\bigr),
```

where $A,B$ are coprime over $\mathbb Q[\xi]$.

Every admissible point lies either on a coordinate ruling

```math
D_0(\xi)=0
```

or on the rational graph

```math
\zeta=\frac{A(\xi)}{B(\xi)}.
```

The rulings are counted using A4.

#### ⟨1⟩2. Control cancellation using the homogeneous resultant.

Homogenise $A,B$ at their common degree

```math
r=\max(\deg A,\deg B).
```

Let

```math
\mathcal R=\operatorname{Res}(A,B)\ne0.
```

For any primitive parameter pair $(Z,W)$, put

```math
g=\gcd(A(Z,W),B(Z,W)).
```

The homogeneous resultant identities express

```math
\mathcal R Z^{2r-1}, \qquad \mathcal R W^{2r-1}
```

as integral polynomial combinations of $A$ and $B$.

Since $\gcd(Z,W)=1$,

```math
\boxed{g\mid\mathcal R.} \tag{I4}
```

The full homogeneous resultant retains the divisibility at infinity needed in (I4).

#### ⟨1⟩3. Transport the original gap to a binary form equation.

In the direct chart, take $(Z,W)=(b,d)$. The graph representation gives

```math
(A(Z,W),B(Z,W)) =\pm g(v,u).
```

Consequently,

```math
H_D(Z,W) =W^3A(Z,W)^2-Z^3B(Z,W)^2
```

satisfies

```math
\boxed{H_D(b,d)=g^2.}
```

In the inverse chart,

```math
H_I(Z,W) =Z^2B(Z,W)^3-W^2A(Z,W)^3,
```

and

```math
\boxed{H_I(v,u)=\pm g^3.}
```

Thus the original gap-one condition becomes a finite collection of admissible signed levels.

The degrees are

```math
\deg H_D=2r+3, \qquad \deg H_I=3r+2.
```

For $1\le r\le3$, these are at most eleven.

#### ⟨1⟩4. Exclude degenerate low-degree powers.

A necessary factor-selection result is that the pullback cannot be merely a scalar power of one homogeneous form of degree at most two.

The argument first controls multiplicities at the coordinate axes. It then applies the polynomial Mason–Stothers inequality to the coprime summands.

A hypothetical representation $H=cL^k$, with $\deg L\le2$, would imply

```math
\deg H\le2r+2.
```

But

```math
2r+3>2r+2, \qquad 3r+2>2r+2.
```

This is a contradiction.

Consequently, the pullback contains either a suitable irreducible factor of degree at least three or two independent low-degree factors.

#### ⟨1⟩5. Count admissible signed levels.

For the high-degree branch, use the quantitative Stewart bound:

```math
\#\{(Z,W)\text{ primitive}:F(Z,W)=h\} \le2800d^{1+\omega(|h|)},
```

for the specified content-one separable binary forms of degree $3\le d\le11$, at nonzero signed level $h$.

For two independent low-degree factors, eliminate their fixed levels to obtain a nonzero homogeneous polynomial of degree at most two, yielding only boundedly many primitive parameter pairs.

Since $g\mid\mathcal R$, all admitted levels have prime support and valuation depths controlled by $\mathcal R$.

The resultant has polynomial height:

```math
1\le|\mathcal R|\ll x^{90}.
```

Standard divisor estimates therefore give

```math
\boxed{ \#\{\text{original starts in the class}\} \ll_\varepsilon x^\varepsilon. } \tag{I5}
```

**QED.** By ⟨1⟩1–5 and the original-source injection.

### I.6. Global assembly

There are

```math
O(M)
```

intervals per box, boundedly many factors per interval, and

```math
O(T)
```

smooth residue classes per factor.

By (I5), the residual count is

```math
O_\varepsilon(MTx^\varepsilon+M).
```

Since

```math
MT=x^{\theta+\delta},
```

we obtain

```math
S_{\mathrm{box}}(x) \ll_\varepsilon x^{333/1400+\varepsilon}.
```

The two small-product complements satisfy the same bound.

There are $O((1+\log x)^2)$ dyadic kernel boxes per shell and $O(1+\log X)$ shells. Absorb these logarithmic factors into the arbitrary positive exponent loss.

**QED — THEOREM I.**

```math
\boxed{S(X)\ll_\varepsilon X^{333/1400+\varepsilon}.}
```

Same-source real and modular determinant comparisons, followed by uniform arithmetic counting of the resulting graph relations.

[Paper I preprint and exact release](https://github.com/CheyLoveday/erdos-365-subquarter-preprint/releases/tag/v1.0.3-preprint) · [Paper I proof map](https://github.com/CheyLoveday/erdos-365-subquarter-preprint/blob/v1.0.3-preprint/source/PROOF_MAP.md)

## Part C. Paper II: arithmetic-geometric residual counting

### Theorem II

```math
S(X)\ll_\varepsilon X^{87/400+\varepsilon}.
```

Put

```math
\theta_0=\frac{333}{1400}, \qquad \theta_1=\frac{87}{400}, \qquad \rho=\frac{792193}{3973536}.
```

Paper I forces the original population onto countable geometric configurations. Paper II extracts stronger arithmetic restrictions from the integral equations defining those configurations.

The new argument does not treat an auxiliary curve as an arbitrary algebraic object. Its coefficients, roots, discriminants and resultants retain constraints inherited from the original powerful-number sources.

### II.1. Restrict the residual geometric population

Use the original interval cover and the common compact profile reduction.

The corrected independent Taylor-jet comparisons for the larger rectangles $(5,4)$ and $(6,3)$ yield complementary exponents

```math
\frac{8576}{43065}, \qquad \frac{792193}{3973536}.
```

Together with the graph, ruling, singularity and outer-profile payments, they restrict the difficult population to primitive geometrically integral factors of bidegree

```math
(r,q)\in\{2,3,4,5\}\times\{2,3\}.
```

The relevant profile interval is

```math
\frac{51}{200}\le\psi\le\frac{463}{1000}.
```

The subsequent proof charges these eight shapes by a combination of determinant, sieve and root-height arguments.

### II.2. The primitive exterior-minor mechanism

This is the structural extension of Paper I.

**Assume** an assigned primitive polynomial $F$ has exact bidegree $(r,q)$.

Consider a larger ambient rectangle $(a,c)$ containing that bidegree.

#### ⟨1⟩1. Determine the quotient dimension.

The ambient polynomial space has dimension

```math
k=(a+1)(c+1).
```

The space of multiples of $F$ lying inside the rectangle has dimension

```math
\ell=(a-r+1)(c-q+1).
```

Thus the effective evaluation rank is at most

```math
\boxed{h=k-\ell.} \tag{II1}
```

#### ⟨1⟩2. Use the original vanishing relations.

The $\ell$ monomial shifts of $F$ vanish on all original points assigned to $F$.

Because $F$ is primitive, its reduction is nonzero over every prime field. Polynomial multiplication by that reduction is injective.

Consequently, the shift matrix has full row rank modulo every prime, and its maximal minors have gcd one.

#### ⟨1⟩3. Relate the evaluation minors to the polynomial coefficients.

Suppose the evaluation matrix has full quotient rank $h$.

Its exterior vector must be an integer multiple of the complementary exterior vector of the shift matrix.

Write

```math
A=B/E
```

for the box skew and define the centred coefficient height

```math
H= \max_{i,j} |[s^it^j]F|\, A^{i-r/2+3(j-q/2)/2}.
```

After determinant-one diagonal rescaling, the exterior norm of the shift matrix is bounded below by

```math
\gg H^\ell.
```

The modular argument contributes divisibility by

```math
p^N, \qquad N=\binom h2.
```

Hence the original evaluation exterior vector satisfies the lower bound

```math
\boxed{\|\mathcal E\|\gg p^NH^\ell.} \tag{II2}
```

This is stronger than simply knowing that each determinant is divisible by a prime power. It couples modular divisibility to the arithmetic height of the assigned polynomial.

#### ⟨1⟩4. Infer a height restriction from the real estimate.

Suppose the corresponding real exterior estimate is

```math
\|\mathcal E\|\ll x^{C-W},
```

where $C$ is the integer clearing exponent and $W$ is the real monomial saving.

Combining with (II2),

```math
p^NH^\ell\ll x^{C-W}.
```

For $p\asymp x^\tau$,

```math
\boxed{ \log_x H \le\frac{C-W-\tau N}{\ell}+o(1). } \tag{II3}
```

**QED.**

This inequality converts an occupied geometric configuration into an arithmetic constraint on its defining integral coefficients.

### II.3. Tilted Taylor jets

Let

```math
S=s/A,\qquad T=t/A^{3/2}, \qquad w=\sqrt S,\qquad z=T-w^3.
```

About an original angular seed $y$, put

```math
\xi=w-y.
```

Then

```math
|\xi|\ll x^{-m}, \qquad |z|\ll x^{-1}.
```

Introduce a finite family of tilted coordinates

```math
\zeta=z+c_0\xi^6, \qquad c_0\in\{0,\ldots,q\}.
```

The effective normal weight becomes

```math
\omega=\min(1,6m).
```

#### ⟨1⟩1. Calculate the exact Taylor coefficient matrix.

At seed one,

```math
S^iT^j=(1+\xi)^{2i} \big((1+\xi)^3+z\big)^j.
```

Therefore

```math
[\xi^az^b]S^iT^j = \binom jb \binom{2i+3(j-b)}a. \tag{II4}
```

The actual rank of these coefficient vectors determines which Taylor terms can contribute independently to an evaluation determinant.

#### ⟨1⟩2. Bound the first surviving jet.

The exact rank calculations yield the following weighted cutoffs.

| Exact bidegree | Jet cutoff |
| -------------- | ---------- |
| $(2,3)$    | 8          |
| $(3,2)$    | 8          |
| $(3,3)$    | 10         |
| $(4,2)$    | 10         |
| $(4,3)$    | 12         |
| $(5,2)$    | 11         |
| $(5,3)$    | 13         |

For a surviving coefficient at a fixed weighted order, substitution $z=-c_0\xi^6$ gives a polynomial in $c_0$ of degree at most $q$.

At least one of the $q+1$ integer choices retains a nonzero coefficient.

#### ⟨1⟩3. Reduce the local fibre analytically.

Use a small complex disc enclosing the relevant local root cluster.

Rouché's theorem preserves the number of enclosed roots under sufficiently small parameter perturbations. Their monic polynomial has holomorphic coefficients, obtained through contour integrals and Newton identities.

Reduce the evaluation sections modulo this local monic fibre polynomial.

If the fibre degree is at most $d_0$, the remaining Taylor sections have angular powers

```math
0\le i<d_0.
```

The relevant determinant weights are therefore

```math
im+j\omega, \qquad 0\le i<d_0,
```

rather than the unrestricted two-dimensional weight inventory.

#### ⟨1⟩4. Convert improved weights into a counting bound.

For a proper rectangle, the resulting counting exponent is

```math
\boxed{ m+\max\left(0,\frac{C-W}{N}\right). } \tag{II5}
```

For an ambient rectangle, full quotient rank yields the coefficient-height restriction (II3).

Uniformity follows from compactness of the normalised coefficient and seed domains and a finite selection of tilted coordinate charts.

**QED.**

### II.4. Reduce to the narrow (3,2) band

The original-source biquadratic argument pays the $(2,2)$ population at exponent

```math
\frac{19999}{100000}=0.19999.
```

The corresponding tilted determinant argument pays the $(2,3)$ sector at

```math
\frac{131}{676}=0.193786\ldots.
```

For the biquadratic argument, the large-skew complement must also be included. The inherited mixed-fibre estimate is

```math
\min\{EU\log(2+U),BV\log(2+V)\}.
```

Writing $A=x^\sigma$, its power exponent becomes

```math
\frac12-\frac{\psi}{4}-\frac54|\sigma|.
```

This pays the sufficiently skew boxes before applying the remaining root-cluster bounds.

The finite proper-rectangle profile cover counts the higher shapes outside one narrow band. The repaired cover adds one closed cell $[49/125,197/500]$ for each of $(4,2)$, $(4,3)$, $(5,2)$ and $(5,3)$. Their payment is at exponent $15577097/72000000$ with a strict margin below $87/400$. [Paper II manuscript §6](https://github.com/CheyLoveday/erdos-365-fixed-denominator-preprint/blob/v1.0.0-preprint/MANUSCRIPT.md)

The final difficult population lies on exact $(3,2)$ curves with

```math
\boxed{ \frac{627}{2000}\le\psi\le\frac{71}{200}. } \tag{II6}
```

For sufficiently crowded residual occurrences, the ambient determinant gives

```math
\log_x H\le K_0+o(1), \qquad K_0=\frac{1409}{10000}.
```

For the arithmetic in the band, orient each box so $A=B/E\ge1$. Reversing the endpoints inverts both ratios, takes the reciprocal of the assigned factor at its exact bidegree and reverses the sign of the gap to $`\eta\in\{1,-1\}`$. Keep each original interval and count its smaller endpoint $n$.

Separate the occurrences for which the centered cusp restriction has small coefficient norm relative to $HR^6$, where $R=\sqrt A$. In bidegree $(3,2)$ the cusp kernel is spanned by $T^2-S^3$. Compactness gives a gradient bounded away from zero on the positive chart when the normalized restriction is sufficiently small, and the resulting regular occurrences are counted at exponent $59/300$. The exact cusp has no source because the signed gap is nonzero. On the remaining occurrences the coefficient norm of $`f(R\,\cdot)`$ is comparable to $HR^6$ and its value at the actual source is $O(HR^6/x)$. These two bounds supply the root-mass inequality in II.6.

### II.5. Fixed-denominator arithmetic and the square sieve

**Assume** an original source lies on an unpaid primitive geometrically integral $(3,2)$ curve

```math
F(s,t)=\sum_{i=0}^3\sum_{j=0}^2c_{ij}s^it^j.
```

Define its cusp polynomial

```math
f(W)=F(W^2,W^3).
```

The possible powers are

```math
\{2i+3j:0\le i\le3,\ 0\le j\le2\}.
```

The only collision between distinct monomials is at power six.

#### ⟨1⟩1. Low cusp degree forces fixed-coordinate divisibility.

If the cusp degree is at most seven, the high-support coefficients vanish and exact bidegree forces the relevant boundary coefficients $c_{30},c_{02}$ to be nonzero.

Clearing denominators in

```math
F(b/d,v/u)=0
```

and reducing modulo $d$ and $u$ gives

```math
d\mid c_{30}, \qquad u\mid c_{02}.
```

The cross-endpoint coprimality from A1 is essential.

Since the nonzero coefficients have polynomial height, the possible pairs $(d,u)$ have subpolynomial inventory.

At fixed $d,u$, the original gap equation gives an additional algebraic relation, counted by bounded intersection or the already controlled regular graph case.

#### ⟨1⟩2. At cusp degree eight, fix an original denominator.

Here

```math
c_{12}\ne0,\qquad c_{30}\ne0,
```

and

```math
d\mid c_{30}.
```

Fix such a denominator $d$. Write

```math
d^3F(b/d,t) =A_d(b)t^2+B_d(b)t+C_d(b),
```

with integral polynomial coefficients.

The number of eligible $d$'s is again subpolynomial.

#### ⟨1⟩3. Derive the square discriminant condition.

Substitute $t=v/u$ and clear denominators:

```math
A_d(b)v^2+B_d(b)vu+C_d(b)u^2=0.
```

Since $\gcd(u,v)=1$, reduction modulo $u$ implies

```math
u\mid A_d(b).
```

It follows that

```math
\begin{aligned} P_d(b) &=B_d(b)^2-4A_d(b)C_d(b)\\ &=\left(2A_d(b)\frac vu+B_d(b)\right)^2. \end{aligned}
```

The right-hand side is an integer square.

Therefore

```math
\boxed{P_d(b)\in\{k^2:k\in\mathbb Z\}.} \tag{II7}
```

Geometric integrality ensures that $P_d$ is nonzero and is not a constant times a square polynomial.

The sieve counts a necessary condition on the original source. Each eligible numerator can supply at most two actual ratio values because geometric integrality excludes a vertical fibre.

#### ⟨1⟩4. Count square values in the original short interval.

For fixed $d$, the original angular interval restricts $b$ to an interval of length

```math
L\ll1+Bx^{-m}.
```

For $L\le x^{\varepsilon/4}$, use the trivial interval count. Otherwise choose $J\gg\sqrt L/\log L$ good primes of order $\sqrt L$. Exclude 2 and the primes dividing the nonzero scalar numerators or denominators, relevant leading coefficients, discriminant of the odd-multiplicity squarefree part or pairwise resultants. Their products have polynomial height in $x$.

A nonzero square value in the interval is divisible by at most $O(\log x)$ panel primes. Its character equals one at every other panel prime. For sufficiently large $x$ this gives

```math
\sum_{p\in\mathcal P}\left(\frac{P_d(b)}p\right)\ge J/2,\qquad |\mathcal P|=J.
```

Squaring the character sum and summing over $b$ gives the square-sieve inequality

```math
\#\{b:P_d(b)\text{ square}\} \ll \frac{1}{|\mathcal P|^2} \sum_b \left| \sum_{p\in\mathcal P} \left(\frac{P_d(b)}p\right) \right|^2,
```

apart from separately controlled zeros.

The diagonal terms cost $O(|\mathcal P|L)$.

The off-diagonal terms reduce by CRT and Fourier completion to mixed additive/quadratic character sums, yielding the bound

```math
O\left( \sqrt{pq}\log(2pq)+\frac L{\sqrt{pq}} \right)
```

for a pair of good primes $p,q$.

With primes of size $\sqrt L$, the resulting square-value estimate is

```math
\boxed{ \#\{b:P_d(b)\text{ square}\} \ll_\varepsilon x^\varepsilon(1+\sqrt L). } \tag{II8}
```

This uses the precise external character-sum input identified in the ordinary proof.

#### ⟨1⟩5. Join the sieve to the determinant height restriction.

Because $c_{12}\ne0$, its centred coefficient weight implies

```math
|\sigma|\le\log_x H
```

in the oriented box.

Combining this bound with the square-sieve interval length yields the exponent

```math
m+\frac12\max\left( 0,\frac{\psi+\sigma}{2}-m \right).
```

The corresponding exact profile certificates bound this contribution by

```math
\frac{3218036829}{15104000000} <\frac{87}{400}.
```

**QED.** The degree-eight residual population is counted below the target exponent.

The important mathematical join is

```math
\boxed{ \text{determinant height} + \text{boundary divisibility} + \text{square discriminant} \Longrightarrow \text{short-interval saving}. }
```

Each condition is imposed on the same original assigned occurrence.

### II.6. Joint factor-height and root-mass constraints

The remaining cusp degrees are

```math
b_0\in\{9,10,12\}.
```

For an occupied residual curve, write

```math
f(W)=W^{a_0}c\prod_g g(W)^{e_g},
```

where the $g$'s are distinct primitive integral irreducible factors.

Put

```math
R=\sqrt A,\qquad Z=\log_x R,
```

and define the scaled factor-height exponents

```math
\nu_g= \log_x \left( \frac{\mathcal M(g(R\,\cdot))}{R^{d_g}} \right),
```

where $d_g=\deg g$ and $\mathcal M$ denotes Mahler measure.

#### ⟨1⟩1. Derive the joint height budget.

Multiplicativity of Mahler measure and integrality give

```math
\nu_g\ge0
```

and

```math
\boxed{ (b_0-6)Z+\sum_g e_g\nu_g \le K_0+o(1). } \tag{II9}
```

This is a total budget across all factors, rather than an independent height bound on each factor.

#### ⟨1⟩2. Derive the required root mass.

Let $\beta_i$ denote the distinct roots in the scaled variable. Define the depth of a root relative to the actual source $w$ by

```math
t_i= -\log_x \min\left( 1,\frac{|w-\beta_i|} {\max(1,|\beta_i|)} \right).
```

The comparison in II.4 bounds the value relative to the coefficient norm of the scaled polynomial by $O(x^{-1})$. Mahler measure and coefficient norm are comparable in bounded degree. The source stays in a fixed positive compact interval, so the monomial factor and the root normalization preserve the estimate up to a fixed constant. If a root is exact, charge it in the short windows below. For the remaining sources,

```math
\boxed{ \sum_i e_i t_i\ge1-o(1). } \tag{II10}
```

Thus a surviving source requires sufficient cumulative root proximity.

#### ⟨1⟩3. Use integral discriminants and resultants to bound root clustering.

Within one irreducible factor, the discriminant is a nonzero integer.

Between distinct factors, the resultant is a nonzero integer.

Their root-product representations impose lower bounds on the products of normalised root separations.

For roots $i,j$ near the same actual source,

```math
|\beta_i-\beta_j| \ll x^{-\min(t_i,t_j)}
```

after the appropriate normalisation.

Ordering the depths decreasingly and combining the discriminant and resultant constraints gives the joint inequality

```math
\begin{aligned} \sum_i e_i \left(\sum_{j<i}e_j\right)t_i \le{}& \sum_g e_g(D_0-e_g)\nu_g\\ &+Z\sum_{i<j}e_ie_j+o(1), \end{aligned} \tag{II11}
```

where $D_0=b_0-a_0$.

Equation (II11) limits the total clustering that can be purchased by the available arithmetic height.

#### ⟨1⟩4. Remove affordable root windows.

A root at depth at least $\lambda=4087/20000$ confines the source to a short angular window and is charged by the proper $(3,1)$ rectangle. The exact roots enter this case. This comparison costs at most $194823/896000$ in the count.

For a factor of degree $d$, its scaled coefficient inventory has exponent

```math
\Gamma= (d+1)\nu_g+\binom{d+1}{2}Z.
```

Low-height factors therefore admit a bounded catalogue of possible root windows.

The union of those windows is charged on the original interval grid, using their actual lengths and the inherited occurrence cap.

After removing the affordable windows, each remaining depth $t_i$ satisfies additional explicit linear upper bounds.

#### ⟨1⟩5. Prove infeasibility of the surviving joint system.

The residual population must satisfy simultaneously:

```math
\text{height budget (II9)},
```

```math
\text{required root mass (II10)},
```

```math
\text{integral separation budget (II11)},
```

and the root-window and factor-catalogue constraints.

The checker first excludes 4,147 of the 4,220 ordered root compositions with coarse caps. The remaining 73 give 5,165 refined partitions. For 5,163 of them a rational dual bounds the maximum feasible root mass by

```math
1-\frac{4003}{160000}.
```

The strict margin absorbs the asymptotic errors and gives the contradiction. The two other partitions are the pure cubes treated in the next step.

| Finite proof component | Coverage |
| --- | ---: |
| Repaired profile-cell keys | 1,932 |
| Ordered root compositions | 4,220 |
| Compositions excluded by coarse caps | 4,147 |
| Refined rational dual certificates | 5,163 |
| Refined pure-cube cases with separate proofs | 2 |

The ordinary reductions establish why each remaining original source enters this finite system. The certificates establish the indicated rational inequalities. [Paper II verification scope](https://github.com/CheyLoveday/erdos-365-fixed-denominator-preprint/blob/v1.0.0-preprint/FORMAL_VERIFICATION.md)

#### ⟨1⟩6. Exclude the two exceptional pure cubes.

Two partitions require separate mathematical arguments.

For a repeated cubic,

```math
g(W)=aW^3+bW^2+c,
```

the missing coefficient constrains the reciprocal roots. Its discriminant

```math
-4b^3c-27a^2c^2
```

is divisible by $c$, strengthening the separation bound.

For a repeated quartic,

```math
g(W)=aW^4+bW^2+c,
```

the opposite-root symmetry restricts clustering near a positive source. The squared roots satisfy a quadratic equation with nonzero integral discriminant.

Both arguments force the total available root mass strictly below one.

**QED.** No unpaid crowded higher-degree occurrence survives the joint arithmetic system.

### II.7. Global assembly

Every original source is charged through one of the following mathematical routes.

| Population                            | Counting mechanism                               |
| ------------------------------------- | ------------------------------------------------ |
| Small products                        | Pell and primitive Thue fibres                   |
| Exterior profiles and large bidegrees | Corrected Taylor-jet determinants                |
| Lower-degree shapes                   | Nodal and tilted-projection estimates            |
| Large skew                            | Mixed-fibre estimate                             |
| Light occurrences                     | Direct occurrence inventory                      |
| Low cusp degree                       | Boundary divisibility                            |
| Cusp degree eight                     | Fixed-denominator square sieve                   |
| Higher cusp degrees                   | Root-window counts and joint height obstructions |
| Exceptional pure cubes                | Separate algebraic contradictions                |

All charges lie below or at the required exponent, with uniform error allowances.

Summing over original boxes and shells establishes

**QED — THEOREM II.**

```math
\boxed{ S(X)\ll_\varepsilon X^{87/400+\varepsilon}. }
```

The conversion of determinantal rank into arithmetic coefficient-height restrictions, followed by fixed-denominator counting and joint root-height incompatibility.

[Paper II preprint and exact release](https://github.com/CheyLoveday/erdos-365-fixed-denominator-preprint/releases/tag/v1.0.0-preprint) · [Paper II proof map](https://github.com/CheyLoveday/erdos-365-fixed-denominator-preprint/blob/v1.0.0-preprint/PROOF_MAP.md)

## Part D. Paper III: integral cusp polynomials and lattice moments

### Theorem III

```math
S(X)\ll_\varepsilon X^{\rho+\varepsilon}, \qquad \rho=\frac{792193}{3973536}.
```

Integrality of the cusp polynomial gives a uniform coefficient lower bound.

The quality of the lower bound depends on a shortest lattice vector. Averaging over the original grid then controls the exceptional configurations collectively.

This changes the structure of the proof.

Paper II uses coefficient-height constraints to exclude individual configurations. Paper III uses an integral polynomial and a lattice statistic to bound the total inventory of configurations directly.

### III.1. The integral cusp invariant

**Assume** $F(s,t)$ is a primitive geometrically integral assigned factor of exact bidegree $(r,q)$, occupied by an original source.

Define

```math
d_0=2r+3q
```

and

```math
\boxed{P(w)=F(w^2,w^3)\in\mathbb Z[w].} \tag{III1}
```

#### ⟨1⟩1. Identify the kernel of cusp restriction.

Consider the homomorphism

```math
\varphi:\mathbb Q[s,t]\longrightarrow\mathbb Q[w],
```

```math
s\mapsto w^2,\qquad t\mapsto w^3.
```

We claim

```math
\boxed{\ker\varphi=(t^2-s^3).}
```

**Proof.** Divide a polynomial by the monic polynomial $t^2-s^3$, treating it as a polynomial in $t$.

The remainder has the form

```math
A(s)+tB(s).
```

After cusp substitution,

```math
A(w^2)+w^3B(w^2).
```

The first summand contains even powers of $w$, and the second contains odd powers. Their sum can vanish only when both summands vanish.

Thus the kernel is precisely the principal ideal generated by $t^2-s^3$.

#### ⟨1⟩2. Show that the actual cusp restriction is nonzero.

If $P=0$, then

```math
t^2-s^3\mid F.
```

Since $F$ is irreducible, it must be associated to $t^2-s^3$.

But every actual source satisfies

```math
t^2-s^3=\frac{\pm1}{d^3u^2}\ne0
```

in its selected orientation.

This contradicts occupation by an original source.

Therefore

```math
\boxed{P\ne0.} \tag{III2}
```

#### ⟨1⟩3. Homogenise without assuming full cusp degree.

Although

```math
\deg P\le d_0,
```

equality need not hold.

Define

```math
P^{\mathrm{hom}}(X_1,X_2) =X_2^{d_0}P(X_1/X_2).
```

This retains every degree-drop case through the homogeneous coordinates.

**QED.**

The nonzero integral binary form is the source of the new arithmetic lower bound.

### III.2. Construct the local unimodular lattice

Orient the original box so that $A=B/E\ge1$, and write

```math
R=A^{1/2}, \qquad \Delta=x^{-m}.
```

At an original seed $y$, introduce the local variables

```math
w=y+U,\qquad z=T-w^3.
```

Define the normalised assigned polynomial

```math
f(U,z) = R^{-d_0/2} F\left( A(y+U)^2, A^{3/2}\big((y+U)^3+z\big) \right).
```

Let

```math
K=\|f(\Delta\xi,x^{-1}\zeta)\|_{\mathrm{coeff}}.
```

The quantity $K$ measures the scaled coefficient norm of the polynomial on the local anisotropic box.

Introduce

```math
g_y= \begin{pmatrix} \sqrt{R\Delta}& \dfrac{Ry}{\sqrt{R\Delta}}\\[6pt] 0&\dfrac{1}{\sqrt{R\Delta}} \end{pmatrix}.
```

Then

```math
\det g_y=1.
```

Let

```math
\Lambda_y=g_y^{-1}\mathbb Z^2
```

and define

```math
\boxed{ \lambda(y)=\min_{v\in\Lambda_y\setminus\{0\}} \|v\|_2. } \tag{III3}
```

The key exact identity is

```math
\boxed{ f(\Delta\xi,0) = \Delta^{d_0/2} (P^{\mathrm{hom}}\circ g_y)(\xi,1). } \tag{III4}
```

This connects the local scaled polynomial directly to a unimodularly transformed integral binary form.

### III.3. The coefficient lower-bound theorem

**Prove**

```math
\boxed{ K\gg_{d_0} \Delta^{d_0/2}\lambda(y)^{d_0}. } \tag{III5}
```

#### ⟨1⟩1. Choose a shortest lattice vector.

Let $v_1\in\Lambda_y$ be a shortest nonzero vector.

Its length is

```math
\|v_1\|=\lambda(y).
```

The corresponding integral vector is primitive by minimality. Dividing a nonprimitive vector by a common factor would give a shorter nonzero lattice vector.

#### ⟨1⟩2. Complete to a reduced basis.

Extend its integral preimage to a basis of $\mathbb Z^2$.

After transforming to $\Lambda_y$, subtract an integer multiple of $v_1$ from the second basis vector $v_2$.

Its parallel component can then be assumed to have absolute value at most

```math
\frac{\lambda(y)}2.
```

Since the lattice has covolume one,

```math
|\det(v_1,v_2)|=1.
```

Consequently, the perpendicular component of $v_2$ has magnitude

```math
\frac1{\lambda(y)}.
```

There exists $V\in\mathrm{GL}_2(\mathbb Z)$ such that

```math
\|g_y^{-1}V\|\ll\lambda(y)^{-1}.
```

Here one uses the uniform absolute upper bound on the shortest vector.

#### ⟨1⟩3. Transfer integrality to a norm inequality.

The polynomial

```math
P^{\mathrm{hom}}\circ V
```

is a nonzero integral binary form.

Therefore at least one coefficient has absolute value at least one:

```math
\|P^{\mathrm{hom}}\circ V\|_{\mathrm{coeff}} \ge1.
```

But

```math
P^{\mathrm{hom}}\circ V = (P^{\mathrm{hom}}\circ g_y) \circ(g_y^{-1}V).
```

For a fixed homogeneous degree $d_0$, polynomial substitution gives

```math
1\ll_{d_0} \|P^{\mathrm{hom}}\circ g_y\|_{\mathrm{coeff}} \lambda(y)^{-d_0}.
```

Hence

```math
\|P^{\mathrm{hom}}\circ g_y\|_{\mathrm{coeff}} \gg_{d_0}\lambda(y)^{d_0}.
```

#### ⟨1⟩4. Return to the original scaled polynomial.

By (III4),

```math
K\ge\|f(\Delta\xi,0)\|_{\mathrm{coeff}}.
```

Consequently,

```math
K\gg_{d_0} \Delta^{d_0/2}\lambda(y)^{d_0}.
```

**QED.**

The lower bound is independent of the original polynomial's coefficient height. Its only potentially severe deterioration is through the shortest lattice vector.

### III.4. The quadratic short-vector tail

The preceding bound would be insufficient if extremely short vectors occurred too frequently.

The next theorem quantifies their distribution.

**Prove**

```math
\boxed{ \#\{I:\lambda(y_I)<v\} \ll Mv^2,\qquad 0<v\le1. } \tag{III6}
```

Here $I$ ranges over the original interval grid.

#### ⟨1⟩1. Verify the uniform box regime.

The original kernel bounds imply

```math
A\ll \min(x^\psi,x^{2/3-\psi}).
```

Hence

```math
R\Delta \ll x^{\min(\psi,2/3-\psi)/2-m}.
```

Using the common profile identity,

```math
m=\frac98\psi(1-3\psi/2),
```

one obtains

```math
R\Delta\ll x^{-m/9}.
```

Therefore, throughout the compact residual population,

```math
R\Delta\le1
```

for sufficiently large $x$.

#### ⟨1⟩2. Express a short vector as rational approximation.

The inverse lattice map is

```math
g_y^{-1} \binom pq = \binom{ \dfrac{p-Ryq}{\sqrt{R\Delta}} }{ q\sqrt{R\Delta} }.
```

Thus $\lambda(y)<v$ implies the existence of integers $p,q$ such that

```math
1\le q\le\frac{v}{\sqrt{R\Delta}},
```

and

```math
|p-Ryq|<v\sqrt{R\Delta}. \tag{III7}
```

The case $q=0$ is excluded for $v<1$ by $R\Delta\le1$.

#### ⟨1⟩3. Measure the approximation windows.

For fixed $q$, the compact range of $y$ permits $O(Rq)$ possible numerators $p$.

Each numerator defines an interval of length

```math
O\left( \frac{v\sqrt{R\Delta}}{Rq} \right).
```

Therefore the union of windows for fixed $q$ has measure

```math
O(v\sqrt{R\Delta}).
```

Summing over

```math
q\le\frac{v}{\sqrt{R\Delta}}
```

gives

```math
\boxed{ \operatorname{meas}\{y:\lambda(y)<v\} \ll v^2. } \tag{III8}
```

#### ⟨1⟩4. Transfer the continuum estimate to the actual discrete grid.

Use disjoint elementary cells associated with the original seeds.

Within one cell,

```math
|y-y'|\ll M^{-1}\le\Delta.
```

The transition between the two lattices is a bounded shear:

```math
g_{y'}^{-1}g_y= \begin{pmatrix} 1&(y-y')/\Delta\\ 0&1 \end{pmatrix}.
```

Hence

```math
\lambda(y')\asymp\lambda(y)
```

uniformly throughout each cell.

Every seed with $\lambda(y_I)<v$ therefore contributes a cell of measure comparable to $1/M$ inside a continuum short-vector set with threshold $O(v)$.

Apply (III8) at a fixed multiple of $v$. For thresholds within that multiple of 1 use the total inventory $O(M)$. Thus

```math
\frac1M \#\{I:\lambda(y_I)<v\} \ll v^2.
```

**QED.**

### III.5. Negative moments: control the exceptional seeds

**Prove**

```math
\boxed{ \sum_I\lambda(y_I)^{-\alpha} \ll_\alpha M \quad\text{for }0<\alpha<2. } \tag{III9}
```

#### ⟨1⟩1. Decompose by shortest-vector depth.

For $j\ge0$, consider the band

```math
2^{-j-1}\le\lambda(y_I)<2^{-j}.
```

By (III6), its inventory is at most

```math
O(M2^{-2j}).
```

Each member contributes at most

```math
2^{\alpha(j+1)}
```

to the negative moment.

#### ⟨1⟩2. Sum the contributions.

Therefore

```math
\begin{aligned} \sum_{\lambda(y_I)<1}\lambda(y_I)^{-\alpha} &\ll_\alpha M\sum_{j\ge0}2^{(\alpha-2)j}\\ &\ll_\alpha M, \end{aligned}
```

provided

```math
\alpha<2.
```

The seeds with $\lambda(y_I)\ge1$ contribute $O(M)$.

**QED.**

For illustration, at $\alpha=3/2$ the normalized geometric sum of the band bounds is $\sum_{j\ge0}2^{-j/2}=(1-2^{-1/2})^{-1}\approx3.41$. This is the sum of the displayed envelope. The argument controls exceptional seeds through their total negative moment.

### III.6. Couple the lattice bound to the original exterior determinant

Retain the ambient rectangle notation

```math
\ell=(a-r+1)(c-q+1),
```

```math
h=(a+1)(c+1)-\ell,
```

```math
N=\binom h2, \qquad C=\frac h2(a\psi+cQ).
```

#### ⟨1⟩1. Retain the modular lower bound.

By II.2, full quotient rank implies

```math
\|\mathcal E\|\gg p^NH^\ell. \tag{III10}
```

The exterior vector is constructed from the original integer evaluation rows.

#### ⟨1⟩2. Augment the real polynomial sections.

Let

```math
w_1\le w_2\le\cdots
```

be the ordered monomial weights $im+j$, with multiplicity.

Adjoin to the $h$ original real sections the $\ell$ least-weight monomial shifts of the normalised assigned polynomial $f/H$.

All added columns vanish on the same actual evaluation points.

Their exterior norm has lower bound

```math
\gg (K/H)^\ell x^{-\sum_{j=1}^{\ell}w_j}.
```

The complete augmented exterior vector has upper bound

```math
O\left( x^{-\sum_{j=1}^{h+\ell}w_j} \right).
```

Projecting the original sections away from the span of the vanishing sections does not alter their evaluation at the original points.

Dividing the two exterior bounds and restoring the integer clearing factor gives

```math
\|\mathcal E\| \ll x^{C-W}(H/K)^\ell,
```

where

```math
W=\sum_{j=\ell+1}^{h+\ell}w_j. \tag{III11}
```

#### ⟨1⟩3. Cancel the coefficient height.

Combine (III10) and (III11):

```math
p^NH^\ell \ll x^{C-W}(H/K)^\ell.
```

Cancel $H^\ell$:

```math
p^N\ll x^{C-W}K^{-\ell}.
```

Using the integral cusp coefficient bound (III5),

```math
K^{-\ell} \ll x^{d_0m\ell/2}\lambda(y)^{-d_0\ell}.
```

Therefore full rank requires

```math
\boxed{ p^N\ll x^{C-W+d_0m\ell/2} \lambda(y)^{-d_0\ell}. } \tag{III12}
```

This is the central determinant inequality of Paper III.

#### ⟨1⟩4. Select a seed-dependent prime scale.

Write

```math
\beta= \frac{C-W+d_0m\ell/2}{N}, \qquad \alpha=\frac{d_0\ell}{N}.
```

Choose the good-prime list at a scale comparable to

```math
x^\gamma \max\left( 1,x^\beta\lambda(y)^{-\alpha} \right),
```

with fixed small positive slack $\gamma$.

This strictly exceeds the full-rank threshold from (III12) for large $x$.

Hence every resulting smooth residue class has deficient quotient rank.

#### ⟨1⟩5. Count each deficient class.

The kernel now contains a polynomial relation not belonging to the $\ell$-dimensional space of multiples of $F$.

Since $F$ is irreducible, the new relation has bounded proper intersection with $F$.

Bézout's theorem gives $O(1)$ original rational points per class, and the original source injection transfers this directly to the counting population.

#### ⟨1⟩6. Sum over the original grid.

At seed $y$, the number of smooth classes is controlled by the selected prime scale.

Summing over all seeds and using (III9),

```math
\sum_I \max(1,x^\beta\lambda(y_I)^{-\alpha}) \ll M\max(1,x^\beta),
```

provided $\alpha<2$.

Since $M\ll x^{(1+\delta)m}$, choose the grid loss $\delta m$ and the prime loss $\gamma$ inside the requested $\varepsilon$. The resulting box-and-shape exponent is

```math
\boxed{ m+ \max\left( 0, \frac{C-W+d_0m\ell/2}{N} \right) +\varepsilon. } \tag{III13}
```

**QED.**

This proves a uniform counting mechanism across all remaining shapes, provided the selected rectangles satisfy the strict moment-integrability condition.

### III.7. The exact exponent optimisation

The remaining problem is finite and quantitative.

For each exact shape $(r,q)$, choose an ambient rectangle such that

```math
\frac{d_0\ell}{N}<2
```

and the scalar expression in (III13) is below the required threshold throughout the complete residual profile interval.

#### ⟨1⟩1. Bound the weighted monomial inventory.

The number of monomial pairs satisfying

```math
im+j\le t
```

is at most

```math
\frac{(t+1+m)^2}{2m}.
```

Therefore the $j$-th ordered weight satisfies

```math
w_j\ge\sqrt{2mj}-(1+m).
```

In particular,

```math
\boxed{ W\ge h\big(\sqrt{2m\ell}-1-m\big). } \tag{III14}
```

This gives an explicit scalar bound depending only on the box profile and the chosen rectangle.

#### ⟨1⟩2. Select fixed ambient rectangles.

For exact shape $(2,2)$, take

```math
(a,c)=(2048,1024).
```

For the seven other shapes, take

```math
(a,c)=(1536,1024).
```

The dimensions are large but fixed before the numerical height varies.

#### ⟨1⟩3. Certify the complete residual profile.

Partition

```math
\left[\frac{51}{200},\frac{463}{1000}\right]
```

into 20,800 closed rational cells.

Use exact rational arithmetic to bound the clearing term, the concave profile function $m$, the square root in (III14), and the resulting exponent.

The certified bounds are:

| Exact bidegree | Quotient rank $h$ | Certified upper exponent |
| -------------- | --------------------- | ------------------------ |
| $(2,2)$    | 6,144                 | 0.19919736               |
| $(2,3)$    | 6,655                 | 0.19756349               |
| $(3,2)$    | 6,143                 | 0.19839333               |
| $(3,3)$    | 7,677                 | 0.19625794               |
| $(4,2)$    | 7,166                 | 0.19686485               |
| $(4,3)$    | 8,699                 | 0.19525547               |
| $(5,2)$    | 8,189                 | 0.19571627               |
| $(5,3)$    | 9,721                 | 0.19446152               |

All eight moment exponents satisfy

```math
0<\alpha<2.
```

Consequently, the complete eight-shape residual population satisfies the common bound

```math
\boxed{ S_{\mathrm{residual}}(X) \ll_\varepsilon X^{1993/10000+\varepsilon}. } \tag{III15}
```

#### ⟨1⟩4. Recover the global exponent.

The inherited complementary count has exponent

```math
\rho=\frac{792193}{3973536}.
```

Since

```math
\frac{1993}{10000}<\rho,
```

the combined population is bounded at exponent $\rho$.

The corrected $(6,3)$ independent Taylor-jet comparison is the limiting term in the global exponent.

**QED — THEOREM III.**

```math
\boxed{ S(X)\ll_\varepsilon X^{792193/3973536+\varepsilon}. }
```

Finally, choose

```math
\varepsilon_*= \frac{997}{5000} -\frac{792193}{3973536} = \frac{81299}{2483460000}>0.
```

The theorem at this particular fixed positive loss gives

```math
\boxed{S(X)=O(X^{0.1994}).}
```

[Paper III preprint and exact release](https://github.com/CheyLoveday/erdos-365-subfifth-preprint/releases/tag/v1.0.0-preprint) · [Paper III proof map](https://github.com/CheyLoveday/erdos-365-subfifth-preprint/blob/v1.0.0-preprint/PROOF_MAP.md)

## Part E. The unconditional signed-level supplier

The ordinary proof in Paper III uses Stewart's signed-level theorem. The Lean development supplies its own signed-level proof through degree 17, and uses it to obtain the final unconditional count.

### E1. Exact theorem

**Assume**

- $f\in\mathbb Z[T]$ has degree $d$, with $3\le d\le17$.
- Its full-degree homogenisation $F$ has content one.
- $f$ is separable over $\mathbb Q$.
- $`h\in\mathbb Z\setminus\{0\}`$.

**Prove**

```math
\boxed{ \#\{(a,b)\in\mathbb Z^2: \gcd(a,b)=1,\ F(a,b)=h\} \le2800d^{1+\omega(|h|)}. }
```

The corresponding formal theorem proves finiteness as well as the cardinality bound.

The maintained proof architecture uses projective prime-power classes, reduction to signed-unit levels, small-height counting and a large-height comparison obtained from auxiliary polynomials and a Wronskian argument.

The complete derivation of the Wronskian and root-comparison estimates is a separate substantial proof chain. It is retained here as an explicitly identified, discharged supplier rather than reconstructed without its full source dependencies.

The extension to degree seventeen is required because graph relations through degree five produce pullback degrees

```math
2(5)+3=13,
```

and

```math
3(5)+2=17.
```

The precise formal consequence is a uniform subpolynomial count of original graph occurrences under the stated irreducibility, primitivity and polynomial-height hypotheses.

This eliminates the external `StewartPrimitiveThue` premise from the final Lean counting theorem.

[Exact unconditional Lean declarations](https://github.com/CheyLoveday/erdos-365-subfifth-preprint/blob/v1.0.0-preprint/lean/E365Global/Unconditional.lean)

## Part F. Mathematical synthesis

### F1. The three distinct mechanisms

Paper I — determinantal rigidity

```math
0\ne\mathcal D\Longrightarrow p^{28}\le|\mathcal D|
```

```math
|\mathcal D|<p^{28}\Longrightarrow\mathcal D=0
```

Force an auxiliary relation on the original source.

Paper II — arithmetic-geometric incompatibility

```math
p^NH^\ell\ll x^{C-W}
```

```math
\text{available root mass}<1\le\text{required root mass}
```

Eliminate residual configurations through their joint arithmetic budgets.

Paper III — uniform lattice-averaged counting

```math
K\gg\Delta^{d_0/2}\lambda^{d_0}
```

```math
\sum_I\lambda(y_I)^{-\alpha}\ll_\alpha M
```

Count the collective contribution of exceptional configurations.

| Mathematical property | I                    | II                                       | III                          |
| --------------------- | -------------------- | ---------------------------------------- | ---------------------------- |
| Principal object      | Integer determinant  | Assigned integral curve                  | Integral cusp binary form    |
| Controlling invariant | Rank                 | Height, divisibility and root mass       | Shortest lattice vector      |
| Arithmetic input      | Modular divisibility | Square values, discriminants, resultants | Integrality and covolume     |
| Geometric input       | Cusp proximity       | Tilted analytic fibres                   | Anisotropic lattice geometry |
| Counting mechanism    | Graphs and rulings   | Arithmetic sieves and incompatibility    | Negative moments             |
| Exact global exponent | $333/1400$       | $87/400$                             | $792193/3973536$         |

### F2. Mathematical dependency hierarchy

**Common source**

$d^3v^2-b^3u^2=1$

**Common coarse determinant cover**

Original intervals, integral factors, smooth classes

**Paper I**

Direct/inverse graph relations and arithmetic counting $333/1400$

**Extended determinant suppliers**

Primitive exterior minors and corrected independent Taylor-jet complement

**Paper II**

Fixed-denominator sieves and joint root-height constraints $87/400$

**Paper III**

Integral cusp restriction and lattice moments $792193/3973536$

Papers II and III use the shared complement and the primitive exterior-minor comparison. Paper II counts the remaining factors through denominators and root heights. Paper III counts them through an integral cusp restriction and a lattice moment.

### F3. Where the mathematical frontier lies

Three distinct barriers are now visible.

**Barrier 1: inherited complementary exponent.**

The newly controlled eight-shape residual population costs at most

```math
X^{0.1993+\varepsilon},
```

while the global bound is limited by

```math
X^{0.1993672638\ldots+\varepsilon}.
```

Any further improvement through this decomposition must also reduce the limiting complementary Taylor-jet count.

**Barrier 2: the negative-moment threshold.**

The lattice estimate provides

```math
\#\{\lambda<v\}\ll Mv^2.
```

Consequently the direct moment argument requires

```math
\alpha=\frac{d_0\ell}{N}<2.
```

A new arithmetic restriction on occupied seeds, or a stronger weighted lattice estimate on the actual source population, could potentially alter this limitation. That would require a new proof.

**Barrier 3: the logarithmic conjecture.**

Even substantial improvements to the positive counting exponent do not establish

```math
S(X)\ll(\log X)^A.
```

The separate canonical Pell-field birth programme addresses that stronger target directly.

## Part G. Claim and assurance ledger

| Claim                                            | Ordinary mathematical evidence            | Formal status                                  |
| ------------------------------------------------ | ----------------------------------------- | ---------------------------------------------- |
| Canonical source correspondence                  | Proved                                    | Checked                                        |
| Paper I determinant and graph count              | Published proof                           | Original formalisation retains Stewart premise |
| Paper II fixed-denominator and root-height proof | Repaired, independently AI-reviewed and accepted by the author | Original method partially formalised, with `CompactResidualBoxCount` still an input |
| Paper III integral cusp and lattice-moment count | Independently agent-reviewed              | Included in unconditional verified theorem     |
| Signed-level supplier through degree 17          | Retained mathematical proof chain         | Proved in Lean                                 |
| Full sub-fifth theorem                           | Complete maintained proof                 | Unconditional; six-checker replay passed       |
| Fixed-polylogarithmic E365 conjecture            | Open                                      | Open                                           |

The canonical final declarations are

```
E365Global.primitive_signed_level
E365Global.assigned_graph_occurrences
E365Global.real_count_unconditional
E365Global.real_count_1994
```

Paper III's retained export covers 256 project modules. The protected statements report the standard axioms **propext**, **Classical.choice** and **Quot.sound**. [Paper III verification record](https://github.com/CheyLoveday/erdos-365-subfifth-preprint/blob/v1.0.0-preprint/FORMAL_VERIFICATION.md)

### Source and verification boundary

This exposition follows the ODskills Lamport Plus proof hierarchy and mathematical-claim audit principles. It preserves the original counted population, exact exponents, principal mathematical dependencies and distinct proof routes.

For the finite certificate systems, Paper II's inherited nodal arguments, the complete signed-level root-comparison proof and external analytic inputs, follow the paired proof maps and their exact source locators. The three preprints supply the full statements and source-specific qualifications.

The citations below give the source and toolchain for each edition's retained verification evidence.

[Paper I verification](https://github.com/CheyLoveday/erdos-365-subquarter-preprint/blob/v1.0.3-preprint/FORMAL_VERIFICATION.md) · [Paper II verification](https://github.com/CheyLoveday/erdos-365-fixed-denominator-preprint/blob/v1.0.0-preprint/FORMAL_VERIFICATION.md) · [Paper III verification](https://github.com/CheyLoveday/erdos-365-subfifth-preprint/blob/v1.0.0-preprint/FORMAL_VERIFICATION.md)
