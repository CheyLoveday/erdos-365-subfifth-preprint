import E365Global.StewartUnitHeight
import E365Global.StewartRootHeights
import E365Global.SignedUnitCount

namespace E365Global
open P0365Subquarter
noncomputable section

theorem large_units_of_root_comparison (h : Stewart.highRootComparison) : Stewart.largeNormalizedUnits := by
  intro F G d hd hu σ hσ hrep hD S hS
  exact Stewart.large_points_of_root_comparison h G d hrep.1 hd hu σ hσ hrep.2.1 hD S hS

theorem stewart_of_root_comparison (h : Stewart.highRootComparison) : E365M1.StewartThroughSeventeen :=
  Stewart.stewart_of_signed_unit_bound (Stewart.signed_units_of_large_normalized (large_units_of_root_comparison h))

theorem real_count_of_root_comparison (h : Stewart.highRootComparison) : RealCount :=
  real_count_of_stewart (stewart_of_root_comparison h)

theorem real_count_1994_of_root_comparison (h : Stewart.highRootComparison) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → (PairCount (Nat.floor X) : ℝ) ≤ C*X^(997/5000:ℝ) :=
  real_count_1994_of_stewart (stewart_of_root_comparison h)

end
end E365Global
