import E365Global.GraphFiveCount
import E365Global.GeometricComplement

/-! A source factor linear in either variable is counted on the whole original
occurrence. The polynomial height parameters are fixed before X and the factor. -/
namespace E365Global
open P0365Subquarter
noncomputable section
set_option autoImplicit false

theorem small_graph_occurrence_of_stewart (h : E365M1.StewartThroughSeventeen) :
    SmallGraphOccurrenceCount := by
  intro ε hε N C hC
  let k := N+1
  have hk : 0 < k := Nat.succ_pos N
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨K,hK,count⟩ := GraphFive.bounded_graph_ruling_class_subpower_five h
    (ε/(k : ℝ)) (div_pos hε hkR)
  refine ⟨max 192 C,K, (by norm_num : (32 : ℝ) ≤ 192).trans (le_max_left _ _),hK,?_⟩
  intro X hX F hIrred _hPrim hCoeff h0 h1 hGraph S b d u v hSource hStart hZero
  have h192 : 192 ≤ X := (le_max_left _ _).trans hX
  have hCX : C ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  let Y := X^k
  have hXY : X ≤ Y := by
    calc
      X = X^1 := (pow_one _).symm
      _ ≤ X^k := pow_le_pow_right₀ hX1 hk
  have hY : 192 ≤ Y := h192.trans hXY
  have hY1 : 1 ≤ Y := hX1.trans hXY
  have hF : F ≠ 0 := by
    intro hz
    exact hIrred.ne_zero (by simp [hz,coarseRationalPolynomial])
  have hBound (e) : |(F.coeff e : ℝ)| ≤ Y^(14 : ℕ) := by
    calc
      _ ≤ C*X^N := hCoeff e
      _ ≤ X*X^N := mul_le_mul_of_nonneg_right hCX (pow_nonneg hX0 _)
      _ = Y := by dsimp [Y,k]; rw [pow_succ,mul_comm]
      _ = Y^1 := (pow_one _).symm
      _ ≤ Y^14 := pow_le_pow_right₀ hY1 (by decide)
  have hDeg (e : Fin 2 →₀ ℕ) (he : e ∈ F.support) :
      e 0 ≤ (factorBidegree F).1 ∧ e 1 ≤ (factorBidegree F).2 := by
    have he' : e ∈ (coarseRationalPolynomial F).support := by
      unfold coarseRationalPolynomial
      rwa [MvPolynomial.support_map_of_injective F (Int.cast_injective (α := ℚ))]
    exact ⟨MvPolynomial.monomial_le_degreeOf 0 he', MvPolynomial.monomial_le_degreeOf 1 he'⟩
  obtain ⟨inverse,rel⟩ : ∃ inverse : Bool, GraphFive.boundedSourceRelationFive inverse Y F := by
    rcases hGraph with hl | hl
    · exact ⟨true,hF,hBound,fun e he => ⟨(hDeg e he).2.trans h1,hl ▸ (hDeg e he).1⟩⟩
    · exact ⟨false,hF,hBound,fun e he => ⟨(hDeg e he).1.trans h0,hl ▸ (hDeg e he).2⟩⟩
  obtain ⟨D,A,B,hSections,_,onGraph⟩ :=
    GraphFive.actual_graph_ruling_decomposition_five inverse Y F hY rel
  have hCount := count Y D A B (by linarith) hSections inverse S (by
    intro i hi
    exact ⟨(hStart i hi).trans (by linarith),b i,d i,u i,v i,hSource i hi,
      onGraph i (b i) (d i) (u i) (v i) (hSource i hi) (hZero i hi)⟩)
  have he : Y^(ε/(k : ℝ)) = X^ε := by
    dsimp [Y]
    rw [← Real.rpow_natCast_mul hX0]
    congr 1
    field_simp
  simpa only [he] using hCount

theorem real_count_of_stewart (h : E365M1.StewartThroughSeventeen) : RealCount :=
  real_count_of_small_graphs h (small_graph_occurrence_of_stewart h)

theorem real_count_1994_of_stewart (h : E365M1.StewartThroughSeventeen) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (PairCount (Nat.floor X) : ℝ) ≤ C*X^(997/5000 : ℝ) :=
  real_count_1994_of_small_graphs h (small_graph_occurrence_of_stewart h)

end
end E365Global
