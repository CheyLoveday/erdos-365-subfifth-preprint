> Generated reading copy. Edit the Lamport companion and rebuild.

<!-- Source: LAMPORT_COMPANION.md
Source SHA-256: f21b86423d60421c0b12408c94511b1794facc0944d4a88cc47ba60528929293
Generation: python3 -B render.py --out-dir .
-->

# Paper III proof notes

## Goal and proof structure

**Goal.** At every real cutoff $`X\ge1`$ count the original positive integers $`n\le X`$ with $`n`$ and $`n+1`$ powerful. For each $`\varepsilon>0`$, choose the constant before $`X`$. Obtain exponent $`\rho+\varepsilon`$ for $`\rho=792193/3973536`$.

1.  Fix the original square–cube source, shell, box, interval and assigned factor. Pay the products and the inherited determinant complement.
2.  On an occupied residual factor, restrict the integral polynomial to the cusp. Its homogeneous coefficient norm is bounded below in terms of the shortest vector.
3.  Average the reciprocal power over the actual seed grid. Compare real and modular estimates of the same original minors.
4.  Sum the bounded class populations, the eight certified profiles and the inherited complement. Include the finite initial range and the real floor.

[Theorem, dependencies and formal targets](PROOF_MAP.md)

## LP1. The original complement

**1.1.** Use the unique squarefree kernels and the two reduced ratios. When inverting, preserve the interval assignment, invert the ratios together, reverse the sign of the gap and retain the smaller endpoint.

**1.2.** Count small $`bd`$ or $`uv`$ using Pell and primitive signed levels. Compactness in the other boxes gives uniform positive lower bounds for the two product exponents and for the mesh. The common grid costs $`O(M)`$, with boundedly many factors per original interval. Pay singular and geometrically split rational sources by proper intersections.

**1.3.** Order the actual Taylor coefficient rows by weight and insert precisely rows that raise rank. The $`(5,4)`$ and $`(6,3)`$ full-profile maxima are $`8576/43065`$ and $`\rho`$. At the two exterior profiles use proper intersection when the assigned factor lies outside the graph rectangle. Inside, apply the signed graph or coordinate-ruling estimate. The residual has $`r\in\{2,3,4,5\}`$ and $`q\in\{2,3\}`$. Pay all eight shapes on the closed outer-profile interval.

## LP2. Integral cusp restriction

**2.1.** An irreducible assigned factor $`F(s,t)`$ on a genuine source gives $`P(w)=F(w^2,w^3)\ne0`$. Divide by the monic relation $`t^2-s^3`$ and distinguish even and odd powers of $`w`$ to identify the kernel. The signed gap keeps actual sources off this kernel curve.

**2.2.** Homogenize $`P`$ to degree $`d_0=2r+3q`$ even if its affine degree drops. The matrix $`g_y`$ has determinant one, and the cusp part of the scaled equation equals $`\Delta^{d_0/2}(P^{\mathrm{hom}}\circ g_y)(\xi,1)`$.

**2.3.** Extend a shortest primitive preimage to an integral basis and reduce the other vector along the first. The inverse-basis norm is $`O(1/\lambda(y))`$. A nonzero integer coefficient survives the unimodular substitution. Comparing coefficient norms gives $`K\gg\Delta^{d_0/2}\lambda(y)^{d_0}`$ for the actual occupied factor.

## LP3. The discrete moment

**3.1.** Since $`A\ll x^{\min(\psi,\,2/3-\psi)}`$ in a nonempty box, $`R\Delta\le1`$ uniformly for large shells on the compact residual. A vector shorter than $`v<1`$ has $`q`$ nonzero. Up to simultaneous sign,
```math

1\le q\le v/\sqrt{R\Delta},
\qquad |p-Ryq|<v\sqrt{R\Delta}.

```
For each denominator there are $`O(Rq)`$ possible numerators on the positive compact interval. Their total length is $`O(v\sqrt{R\Delta})`$. Summing over $`q`$ gives measure $`O(v^2)`$, including an empty denominator range.

**3.2.** The seed-counting cells have disjoint interiors, comparable lengths and a shear bounded by a constant on each cell. Include the terminal cell and the reciprocals. The original intervals that contain assigned starts may overlap. The shear transfers the length estimate to $`\#\{I:\lambda(y_I)<v\}\ll Mv^2`$. The dyadic bands contribute a geometric series with ratio $`2^{-(2-\alpha)}`$, giving the moment for $`0<\alpha<2`$.

## LP4. The same original integer minors

**4.1.** For a fixed containing rectangle use $`\ell`$ shifted copies of the primitive factor and quotient dimension $`h`$. The shift minors have gcd 1. A full-rank actual $`h`$-tuple in one smooth class has integer exterior vector divisible by $`p^{\binom h2}`$ and a lower bound after the centred rescaling proportional to $`p^{\binom h2}H^\ell`$. Test good primes for the actual denominators of the chosen orientation.

**4.2.** On the real side adjoin the $`\ell`$ least-weight monomial shifts of the normalized equation. These evaluate to zero. The projection off their wedge preserves the actual determinant. The augmented wedge and the cusp coefficient lower bound give
```math

p^{\binom h2}\ll x^{C-W+d_0m\ell/2}\lambda(y)^{-d_0\ell}

```
whenever the quotient rank is full.

**4.3.** Take a seed-wise prime scale exceeding the right-hand side raised to $`1/\binom h2`$ with positive slack. A bounded prime list pays for smoothness, and each class then has a relation outside the multiples of $`F`$. Bézout bounds the original starts in a class. Sum the scales with LP3 and the certified strict moment threshold for each fixed rectangle.

## LP5. The global sum

The eight closed profile checks bound the residual exponent by $`1993/10000<\rho`$. The maximum of the complement is attained by the $`(6,3)`$ jet estimate. Absorb cover and prime slack, then the dyadic logarithms, within the prescribed loss. Include the finite head and last partial shell. Counting at the real cutoff is counting at its floor. Substitute $`\varepsilon_*=81299/2483460000`$ to reach $`997/5000`$ with a single constant.

## LP6. Signed levels in the ordinary and Lean proofs

The ordinary signed-level input is Stewart's specialization for primitive separable full-degree forms. In the Lean supplier the prime-power classes put each primitive point in one of at most $`d`$ classes per distinct prime. The signed unit count works in short and long ranges after height normalization. The large range uses a linear-in-$`Y`$ auxiliary polynomial and the Wronskian at actual same-root approximants. In application the common-degree resultant controls cancellation in both graph orientations, the nonzero gap supplies signed levels, and factor dispatch handles low degrees. The graph degree cap is five and the pullback bound is seventeen. [Full formal types and scope](FORMAL_VERIFICATION.md)

## Reconstruction checks

- For $`P(w)=(w-1)^{d_0}`$ at $`R=y=1`$, compare $`\Delta^{d_0}`$ with LP2.3. Identify the coefficient estimate tested by this example.
- Check the shear in the reciprocal orientation and verify which denominators must be tested when choosing a prime.
- Identify the finite profile statement established by the checker and the analytic steps that attach it to the original start.
