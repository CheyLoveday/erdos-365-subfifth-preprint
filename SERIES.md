# Erdős 365 — Counting consecutive powerful numbers

For real $X\ge1$, let $S(X)$ count positive starts $n\le X$ for which both $n$ and $n+1$ are powerful. The cutoff applies to the smaller endpoint. Each base exponent below gives $S(X)\ll_\varepsilon X^{\theta+\varepsilon}$ for every $\varepsilon>0$. Paper III also gives the fixed exponent $0.1994$. Erdős's fixed-power logarithmic question remains open. [Problem #365](https://www.erdosproblems.com/365)

## Start here

| Paper | Base exponent | Main counting step | Read and cite |
| --- | ---: | --- | --- |
| I. *A Subquarter Exponent for Consecutive Powerful Numbers* | $333/1400$ | A real estimate and modular divisibility force the same integer determinant to vanish. Graphs and coordinate rulings count the resulting classes. | [Preprint v1.0.3](https://github.com/CheyLoveday/erdos-365-subquarter-preprint/releases/tag/v1.0.3-preprint) · [Repository archive DOI](https://doi.org/10.5281/zenodo.24575546) |
| II. *Fixed-Denominator Sieves and an Improved Exponent for Consecutive Powerful Numbers* | $87/400$ | Tilted determinant estimates bound the heights of the occupied factors. A square sieve at fixed denominators and joint root-height bounds count the remaining occurrences. | [Preprint v1.0.0](https://github.com/CheyLoveday/erdos-365-fixed-denominator-preprint/releases/tag/v1.0.0-preprint) · [Repository archive DOI](https://doi.org/10.5281/zenodo.24939574) |
| III. *A Sub-Fifth Exponent for Consecutive Powerful Numbers* | $792193/3973536$ | An integral cusp polynomial and a shortest-vector moment count the eight remaining bidegrees. The inherited $(6,3)$ comparison sets the global exponent. | [Preprint v1.0.0](https://github.com/CheyLoveday/erdos-365-subfifth-preprint/releases/tag/v1.0.0-preprint) · [Repository archive DOI](https://doi.org/10.5281/zenodo.24939572) |

- **Follow the proofs.** The [comparative companion](SERIES_COMPANION.md) develops the common source coordinates, then follows each paper's counting argument.
- **Inspect the verification.** [Paper I](https://github.com/CheyLoveday/erdos-365-subquarter-preprint/blob/v1.0.3-preprint/FORMAL_VERIFICATION.md), [Paper II](https://github.com/CheyLoveday/erdos-365-fixed-denominator-preprint/blob/v1.0.0-preprint/FORMAL_VERIFICATION.md), and [Paper III](https://github.com/CheyLoveday/erdos-365-subfifth-preprint/blob/v1.0.0-preprint/FORMAL_VERIFICATION.md) each record the precise checked statements and evidence.
- **Reproduce a result.** Each preprint release provides its PDF and source. Papers II and III also provide an exact reproduction ZIP. The version DOI for each paper identifies its tagged GitHub repository archive in Zenodo.

## How the arguments fit together

~~~mermaid
flowchart TD
    S["Square–cube source coordinates and common interval cover"]
    D["Integer determinant and smooth residue classes"]
    I["Paper I · graphs, coordinate rulings and signed levels"]
    C["Shared product and Taylor-jet complement"]
    II["Paper II · tilted jets, fixed-denominator sieve and joint root heights"]
    III["Paper III · integral cusp polynomial and lattice moment"]
    T["Degree-17 signed levels for assigned graphs"]
    S --> D
    D --> I
    D --> C
    I --> C
    C --> II
    C --> III
    T --> III
~~~

The graph and ruling estimates from Paper I and the extended determinant comparisons supply shared inputs. Papers II and III take separate routes through the residual cases. Paper III's eight-shape lattice argument reaches $0.1993+\varepsilon$, and the $(6,3)$ complementary estimate sets the global base exponent.

## Verification and dates

- **Paper I.** Its historical Lean count takes Stewart's signed-level bound as a premise. The ordinary proof supplies that premise from the literature. The public v1.0.3 preprint appeared on 23 November 2026, and the linked repository archive on 27 November 2026.
- **Paper II.** The repaired ordinary proof has independent AI review and author acceptance. The original-method Lean count still takes a compact residual count and named inputs. The exact rational checks cover the profile cells and root system described in the paper.
- **Paper III.** The Lean real-cutoff count supplies the signed-level argument internally. The selected 256-module export passed all six checkers. The ordinary paper cites Stewart for its signed-level calculation.

Papers II and III appeared on 7 December 2026. Paper III's GitHub release became public first that day. Both repository archive DOIs refer to immutable archive tags from the same day. The paper numbers follow the order of the mathematical improvements.
