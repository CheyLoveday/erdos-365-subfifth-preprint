import E365Global.StewartDirectRoot
import E365Global.StewartResidual
import Mathlib.Data.Set.Card

/-! Both requested inputs and the original real-cutoff powerful-pair bound. -/
namespace E365Global
open P0365Subquarter
noncomputable section
set_option autoImplicit false

theorem stewart_through_seventeen : E365M1.StewartThroughSeventeen :=
  stewart_of_root_comparison Stewart.high_root_comparison

/-- The entire primitive level is finite, with the same signed bound. -/
theorem primitive_signed_level (f : Polynomial ℤ) (hc : binaryContent (f.homogenize f.natDegree)=1)
    (hs : (rationalPolynomial f).Separable) (hd : 3 ≤ f.natDegree) (hu : f.natDegree ≤ 17)
    (h : ℤ) (hh : h ≠ 0) :
    let S := {z : Fin 2 → ℤ | primitiveBinaryPoint z ∧ MvPolynomial.eval z (f.homogenize f.natDegree)=h}
    S.Finite ∧ S.ncard ≤ 2800*f.natDegree^(1+primeSupportCount h.natAbs) := by
  classical
  let S := {z : Fin 2 → ℤ | primitiveBinaryPoint z ∧ MvPolynomial.eval z (f.homogenize f.natDegree)=h}
  let K := 2800*f.natDegree^(1+primeSupportCount h.natAbs)
  have bound (T : Finset (Fin 2 → ℤ)) (hsT : (↑T : Set (Fin 2 → ℤ)) ⊆ S) : T.card ≤ K :=
    stewart_through_seventeen f hc hs hd hu h hh T (fun z hz => hsT hz)
  have fin : S.Finite := by
    by_contra hi
    obtain ⟨T,hsub,hcard⟩ := Set.Infinite.exists_subset_card_eq (s:=S) hi (K+1)
    have hle := bound T hsub
    omega
  refine ⟨fin,?_⟩
  change S.ncard ≤ K
  rw [Set.ncard_eq_toFinset_card S fin]
  exact bound fin.toFinset (by simp)

theorem assigned_graph_occurrences :
    ∀ η : ℝ, 0 < η → ∀ (N : ℕ) (C : ℝ), 0 < C → ∃ X₀ K : ℝ, 32 ≤ X₀ ∧ 0 < K ∧
      ∀ X : ℝ, X₀ ≤ X → ∀ F : SourcePolynomial, Irreducible (coarseRationalPolynomial F) →
        coarseIntegralPrimitive F → (∀ e, |(F.coeff e : ℝ)| ≤ C*X^N) →
        (factorBidegree F).1 ≤ 5 → (factorBidegree F).2 ≤ 5 →
        ((factorBidegree F).1 = 1 ∨ (factorBidegree F).2 = 1) →
        ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
          (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
          (∀ n ∈ S, (n : ℝ) ≤ 2*X) →
          (∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0) →
          (S.card : ℝ) ≤ K*X^η :=
  small_graph_occurrence_of_stewart stewart_through_seventeen

theorem real_count_unconditional :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      (PairCount (Nat.floor X) : ℝ) ≤ C*X^((792193/3973536:ℝ)+ε) :=
  real_count_of_stewart stewart_through_seventeen

theorem real_count_1994 :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → (PairCount (Nat.floor X) : ℝ) ≤ C*X^(997/5000:ℝ) :=
  real_count_1994_of_stewart stewart_through_seventeen

end
end E365Global
