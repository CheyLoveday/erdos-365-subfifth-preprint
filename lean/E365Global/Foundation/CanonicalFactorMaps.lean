import E365Global.Foundation.SplitDiscriminant
import E365Global.Foundation.HomogeneousDiscriminant

namespace StewartFoundation

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

/-- Coefficient specialization keeps the ordered wedge product and its sign. -/
theorem splitDiscr_map (φ : R →+* S) (l : Fin n → R × R) :
    splitDiscr (fun i ↦ (φ (l i).1, φ (l i).2)) = φ (splitDiscr l) := by
  simp [splitDiscr, pairWedge]

/-- A specified factor product commutes with every coefficient ring homomorphism. -/
theorem splitForm_map (φ : R →+* S) (l : Fin n → R × R) :
    splitForm (fun i ↦ (φ (l i).1, φ (l i).2)) = MvPolynomial.map φ (splitForm l) := by
  simp [splitForm]

end StewartFoundation

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Actual fixed-degree substitution commutes with coefficient specialization.
The supplied degree is not recomputed after a top coefficient vanishes. -/
theorem homogeneousLinearTransform_map (p : R[X]) (n : ℕ) (a b c d : R)
    (φ : R →+* S) :
    homogeneousLinearTransform (p.map φ) n (φ a) (φ b) (φ c) (φ d) =
      (homogeneousLinearTransform p n a b c d).map φ := by
  rw [homogeneousLinearTransform_eq_sum, homogeneousLinearTransform_eq_sum]
  simp [Polynomial.map_sum]

end Polynomial
