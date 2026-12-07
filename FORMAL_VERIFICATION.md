# Paper III formal verification

## Final real-count types

The following are the declarations in the checked `E365Global.Unconditional` entry point.

~~~lean
theorem real_count_unconditional :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (PairCount (Nat.floor X) : ℝ) ≤ C * X ^ ((792193 / 3973536 : ℝ) + ε)

theorem real_count_1994 :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (PairCount (Nat.floor X) : ℝ) ≤ C * X ^ (997 / 5000 : ℝ)
~~~

`PairCount` is the original nonzero natural-start count with both endpoints powerful. The cutoff is on the smaller endpoint. The floor implements the real bound, including the last start when its successor exceeds the cutoff. The constant in the first type can depend on the fixed positive loss. The second type fixes the exponent. Both proofs supply the signed-level argument internally.

## Signed levels and graph scope

The protected signed-level statement takes an integer polynomial of degree $3\le d\le17$, content one for its degree-$d$ homogenisation and a separable rational polynomial. For any nonzero signed integer $h$, the set of ordered primitive pairs at level $h$ is finite and its cardinal is at most $2800d^{1+\omega(|h|)}$. The finite-set interface `StewartThroughSeventeen` is also proved.

The assigned-graph statement chooses $X_0$ and $K$ after a positive error, a natural envelope exponent $N$ and positive envelope constant $C$. It takes an irreducible primitive integral assigned polynomial with coefficient bound $C X^N$. Both bidegrees are at most five and at least one bidegree is exactly one. Every start in the finite population satisfies `PairSource`, satisfies $n\le2X$, and is a zero of the assigned factor on its original ratio coordinates. The population has cardinal at most $K X^\eta$. [Selected formal sources](SUPPORT.md#formal-sources)

## Receipt scopes

The protected types and their transitive axiom lists were read in the focused odProof execution `c1a34f6c736e3b01e54ac8ebea3cfbfa`. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. The later full export used run `05b2e32cb9e8ba2cad48d4f0f1b851ed` and accepted the dependency closure in Lean native, Lean paranoid, Lean4Lean, Nanoda, Con-Leche and Con-Ron. The strict export-wide axiom audit passed. The source inventory has 256 project modules and three build inputs. The uncompressed source tar SHA-256 is `831ac1735ecce30864fd84c5e3499f213cc63ac8bb2ca2924a93dc985c512422`. The matches to the focused source cover the same selected modules and build inputs.

Lean/Lake is 4.35.0. Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The hosted evidence records the source and checker runs at their pinned revisions. The EFRA ordinary proof received its own independent review. The new manuscript is subject to independent correspondence review on its actual source bytes.

See [reproduction](REPRODUCING.md) for the ordinary checks and the selected native replay target.
