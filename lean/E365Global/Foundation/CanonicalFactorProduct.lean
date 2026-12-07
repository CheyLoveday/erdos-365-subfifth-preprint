import E365Global.Foundation.CanonicalFactorProductField
import E365Global.Foundation.CanonicalFactorMaps

/-!
# Canonical discriminants of specified linear-factor products

Prove the identity first on independent integral coefficient variables.
The fraction-field step has nonzero first coefficients; specialization does not.
Every final identity therefore includes zero coefficients and factors at infinity.
-/

namespace StewartFoundation

open Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The fixed-degree determinant equals the canonical wedge product for every supplied
factor list, including zero factors and factors at infinity, over any commutative ring. -/
theorem fixedDegreeDiscr_prod_linear (hn : 2 ≤ n) (l : Fin n → R × R) :
    Polynomial.fixedDegreeDiscr (∏ i, (C (l i).1 * X + C (l i).2)) n =
      splitDiscr l := by
  classical
  let U := MvPolynomial (Fin n × Fin 2) ℤ
  let K := FractionRing U
  let ι : U →+* K := algebraMap U K
  let q : Fin n → U × U := fun i ↦ (MvPolynomial.X (i, 0), MvPolynomial.X (i, 1))
  have hι : Function.Injective ι := FaithfulSMul.algebraMap_injective U K
  have hfirst : ∀ i : Fin n, ι (q i).1 ≠ 0 := by
    intro i hi
    apply MvPolynomial.X_ne_zero (R := ℤ) (i, (0 : Fin 2))
    exact hι (hi.trans ι.map_zero.symm)
  have hfield := fixedDegreeDiscr_prod_linear_of_nonzero hn
    (fun i ↦ (ι (q i).1, ι (q i).2)) hfirst
  have huniversal :
      Polynomial.fixedDegreeDiscr (∏ i, (C (q i).1 * X + C (q i).2)) n =
        splitDiscr q := by
    apply hι
    rw [← Polynomial.fixedDegreeDiscr_map, ← splitDiscr_map]
    simpa only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul,
      map_C, map_X] using hfield
  let e : U →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (fun ik ↦ if ik.2 = 0 then (l ik.1).1 else (l ik.1).2)
  have he : ∀ i : Fin n, (e (q i).1, e (q i).2) = l i := by
    intro i
    simp [e, q, MvPolynomial.eval₂Hom]
  have he1 (i : Fin n) : e (q i).1 = (l i).1 := congrArg Prod.fst (he i)
  have he2 (i : Fin n) : e (q i).2 = (l i).2 := congrArg Prod.snd (he i)
  have hspecial := congrArg e huniversal
  rw [← Polynomial.fixedDegreeDiscr_map, ← splitDiscr_map] at hspecial
  simpa only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_mul,
    map_C, map_X, he1, he2] using hspecial

/-- The same equality on the actual homogeneous product, not merely its coefficient list. -/
theorem fixedDegreeDiscr_splitForm (hn : 2 ≤ n) (l : Fin n → R × R) :
    MvPolynomial.fixedDegreeDiscr (splitForm l) n = splitDiscr l := by
  unfold MvPolynomial.fixedDegreeDiscr MvPolynomial.affineChartLeft
  rw [splitForm_chart_X_one]
  exact fixedDegreeDiscr_prod_linear hn l

end StewartFoundation
