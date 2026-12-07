import E365Global.Foundation.FixedDegreeDiscriminantSmallDegrees
import E365Global.Foundation.ProjectiveSeparability

namespace Polynomial

variable {K : Type*} [Field K]

/-- Quadratic projective nonsingularity includes a simple infinity root, not two such roots. -/
theorem fixedDegreeDiscr_two_ne_zero_iff_separable {f : K[X]} (hf : f.natDegree ≤ 2) :
    fixedDegreeDiscr f 2 ≠ 0 ↔ f.Separable ∧ 1 ≤ f.natDegree := by
  simpa using fixedDegreeDiscr_ne_zero_iff_separable (by decide : 2 ≤ 2) hf

/-- Cubic projective nonsingularity includes affine degree two when infinity is simple. -/
theorem fixedDegreeDiscr_three_ne_zero_iff_separable {f : K[X]} (hf : f.natDegree ≤ 3) :
    fixedDegreeDiscr f 3 ≠ 0 ↔ f.Separable ∧ 2 ≤ f.natDegree := by
  simpa using fixedDegreeDiscr_ne_zero_iff_separable (by decide : 2 ≤ 3) hf

end Polynomial
