import E365Global.StewartUnitReduction
import E365Global.AssignedGraphs

namespace E365Global
open P0365Subquarter
noncomputable section
set_option autoImplicit false

theorem real_count_of_signed_units (h : Stewart.signedUnitBound) : RealCount :=
  real_count_of_stewart (Stewart.stewart_of_signed_unit_bound h)

theorem real_count_1994_of_signed_units (h : Stewart.signedUnitBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (PairCount (Nat.floor X) : ℝ) ≤ C*X^(997/5000 : ℝ) :=
  real_count_1994_of_stewart (Stewart.stewart_of_signed_unit_bound h)

end
end E365Global
