# Paper III theorem and proof map

The ordinary source is the EFRA proof at `3d0ba64c8d1fa13593169dde02651f369d8e81d2`, SHA-256 `1b443f68f8bba94888791105d0eb2f44442a11ea92217e309884604082000522`, and the selected complementary proof. The Lean source is the exact `E365Global.Unconditional` dependency closure. Read the [publication source](MANUSCRIPT.md), [Lamport companion source](LAMPORT_COMPANION.md) and [supporting proofs](SUPPORT.md).

| Article and notes | Ordinary supplier and scope | Formal supplier within the checked closure |
| --- | --- | --- |
| §2 and LP1 | Canonical source, original cover, both orientations and the product, graph/ruling, singular, split and rectangle complement at $\rho$ | `E365Global.Complements`, `E365Global.GeometricComplement` and `E365Global.AssignedGraphs` |
| §3 and LP2 | Nonzero homogeneous cusp restriction on an occupied factor, including degree drop | Cusp restriction, lattice and coefficient modules imported by `E365Global.ActualShapeBox` |
| §4 and LP3 | Assignment windows, disjoint measure cells, short-vector tail and moment for $0<\alpha<2$ | Grid tail and lattice moment modules imported by `E365Global.ActualShapeBox` |
| §5 and LP4 | Augmented real wedge and primitive modular minor for the identical original tuple | `E365Global.RankAtPrimeScale` and `E365Global.ActualShapeBox` |
| §6 and LP5 | Eight closed ranges, box and shell sum, finite head, real floor and fixed positive epsilon | `E365Global.ProfileBudget`, `E365Global.real_count_unconditional` and `E365Global.real_count_1994` |
| §7 and LP6 | Stewart's signed-level specialization and assigned graphs through degree five | `E365Global.stewart_through_seventeen`, `E365Global.primitive_signed_level` and `E365Global.assigned_graph_occurrences` |

[Full types, protected comparison and axioms](FORMAL_VERIFICATION.md) · [Arithmetic and source reproduction](REPRODUCING.md)
