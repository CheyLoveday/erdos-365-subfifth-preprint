import PaperTargets.ThueLevels

/-! M1 uses Stewart's primitive Thue bound through degree seventeen. -/
namespace E365M1
open P0365Subquarter

/-- The full-divisor specialization of Stewart's Theorem 1, in the original
signed and homogenized coordinates, up to the largest degree used in M1. -/
def StewartThroughSeventeen : Prop :=
  ∀ f : Polynomial ℤ, binaryContent (f.homogenize f.natDegree) = 1 →
    (rationalPolynomial f).Separable → 3 ≤ f.natDegree → f.natDegree ≤ 17 →
    ∀ h : ℤ, h ≠ 0 → ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, primitiveBinaryPoint z ∧ MvPolynomial.eval z (f.homogenize f.natDegree) = h) →
      S.card ≤ 2800 * f.natDegree ^ (1 + primeSupportCount h.natAbs)

theorem stewart_through_seventeen_to_published (h : StewartThroughSeventeen) :
    StewartPrimitiveThue := by
  intro f hc hs hl hu
  exact h f hc hs hl (hu.trans (by decide))

end E365M1
