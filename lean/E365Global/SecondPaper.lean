import E365Global.Complements
import E365M1.Complements
import E365M1.StewartInput
import Mathlib.Tactic.NormNum

/-! The two residuals have the same compact profile and strict product
guards. Only the exponent in their finite original-population estimate
changes. -/
namespace E365Global
noncomputable section

theorem secondPaper_residual_of_global (h : CompactResidualBoxCount) :
    E365M1.CompactResidualBoxCount := by
  intro ε hε
  let δ := E365M1.exponent + ε - exponent
  have hdiff : exponent < E365M1.exponent := by norm_num [exponent, E365M1.exponent]
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨X₀, K, hX₀, hK, hcount⟩ := h δ hδ
  refine ⟨X₀, K, hX₀, hK, ?_⟩
  intro X B E ψ hX hB hE hBE hψ hQ S b d u v hS hBox hProd
  have he : exponent+δ = E365M1.exponent+ε := by dsimp [δ]; ring
  simpa only [he] using hcount X B E ψ hX hB hE hBE hψ hQ S b d u v hS hBox hProd

theorem secondPaper_realCount_of_global (hThue : E365M1.StewartThroughSeventeen)
    (hResidual : CompactResidualBoxCount) : E365M1.RealCount :=
  E365M1.realCount_of_compactResidual (E365M1.stewart_through_seventeen_to_published hThue)
    (secondPaper_residual_of_global hResidual)

end
end E365Global
