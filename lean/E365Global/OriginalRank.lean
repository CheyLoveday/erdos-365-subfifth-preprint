import E365M1.ActualCenteredAmbientHeight

/-! Rank loss on an ordered smooth class in the paper's radius convention.
The coefficient height, row clearing factor and upper bound use the same tuple. -/
namespace E365Global

universe uCol uCoeff
open P0365Subquarter
noncomputable section

theorem original_rank_loss {n : ℕ} {μ : Type uCoeff} {κ : Type uCol}
    [finiteCoeff : Fintype μ] [finiteCol : Fintype κ] [orderCol : LinearOrder κ] (hn : 0 < n) (B a c r q : ℕ)
    (shifts : κ → Fin 2 →₀ ℕ) (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (shiftLayout : E365M1.CenteredRectangleEnumeration κ a c shifts)
    (coeff : μ → Fin 2 →₀ ℕ) (hinj : Function.Injective coeff)
    (col : (Fin n ⊕ κ) → Fin 2 →₀ ℕ)
    (colLayout : E365M1.CenteredRectangleEnumeration (Fin n ⊕ κ) (a+r) (c+q) col)
    (select : μ → κ → Fin n ⊕ κ) (hselect : ∀ t i, col (select t i) = shifts i + coeff t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SourcePolynomial) (p : ℕ) (b d u v : Fin n → ℕ) (R T : ℝ),
      let Z : ℂ := Real.sqrt R
      F ≠ 0 → coarseIntegralPrimitive F → p.Prime → 0 < R →
      (∀ t ∈ F.support, ∃ j, coeff j = t) → (∀ i, 0 < d i) → (∀ i, 0 < u i) →
      (∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
      (∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p) →
      (∀ i j, sourceReduction (b i) (d i) (u i) (v i) p =
        sourceReduction (b j) (d j) (u j) (v j) p) →
      E365M1.OriginalAmbientAnalyticBound Z b d u v col T →
      ‖(∏ i, (d i : ℂ)^(a+r) * (u i : ℂ)^(c+q)) * (Z^(2*(a+r)+3*(c+q)))^n‖ * T <
        (p : ℝ)^n.choose 2 * (C * ‖E365M1.centeredCoefficients F Z r q coeff‖ ^ Fintype.card κ) →
      ∀ cols : Fin n → Fin n ⊕ κ, Function.Injective cols →
        ((E365M1.clearedAmbientRows (a+r) (c+q) b d u v col).submatrix id cols).det = 0 := by
  obtain ⟨C, hC, height⟩ := E365M1.actual_centered_ambient_height_inequality hn B a c r q
    shifts horder shiftLayout coeff hinj col colLayout select hselect
  refine ⟨C, hC, ?_⟩
  intro F p b d u v R T Z hF hpF hp hR hcover hd hu hroot hgood hres hupper hlt cols hcols
  have hZ : Z ≠ 0 := by
    change ((Real.sqrt R : ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.2 hR).ne'
  by_contra hdet
  exact (not_le_of_gt hlt) (height F p b d u v Z T hF hpF hp hZ hcover hd hu hroot
    hgood hres ⟨cols, hcols, hdet⟩ hupper)

end
end E365Global
