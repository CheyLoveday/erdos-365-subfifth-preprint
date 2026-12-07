import E365Global.ActualIntervalCount

/-! Sum every original source assigned to a fixed residual bidegree across
the original grid, using the proved interval bound. -/
namespace E365Global

open P0365Subquarter
noncomputable section

theorem actual_shape_box_count (r q D : ℕ) (hp : (r,q) ∈ shapes)
    (H C δ γ : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hγ : 0 < γ) :
    ∃ X₀ K : ℝ, 1 ≤ X₀ ∧ 0 < K ∧
      ∀ (X B E ψ : ℝ) (S : Finset ℕ) (b d u v : ℕ → ℕ) (factors : ℕ → Finset SourcePolynomial)
        (starts : ℕ → SourcePolynomial → Finset ℕ),
        let M := roundedHeight X ψ δ
        X₀ ≤ X → 0 < B → 0 < E → B*E = X^ψ → 51/200 ≤ ψ → ψ ≤ 463/1000 →
        (∀ i ∈ S, PairSource i (b i) (d i) (u i) (v i)) →
        (∀ i ∈ S, actualRealBox X B E i (b i) (d i)) →
        (∀ j ∈ Finset.range (3*M+1), (factors j).card ≤ D) →
        (∀ i ∈ S, ∃ j ∈ Finset.range (3*M+1), ∃ F ∈ factors j, i ∈ starts j F) →
        (∀ j ∈ Finset.range (3*M+1), ∀ F ∈ factors j,
          F.totalDegree ≤ r+q ∧ Irreducible (coarseRationalPolynomial F) ∧ coarseIntegralPrimitive F ∧
          (coarseRationalPolynomial F).degreeOf 0 = r ∧ (coarseRationalPolynomial F).degreeOf 1 = q ∧
          (∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) ∧
          (∀ e, |(F.coeff e : ℝ)| ≤ C*X^H) ∧
          (∀ i ∈ starts j F, i ∈ S ∧ actualDirectInterval ((B/E)*E365M1.gridLeft M j) M (b i) (d i) ∧
            polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0)) →
        (S.card : ℝ) ≤ K * X^(1993/10000+δ*(3/16)+γ) := by
  obtain ⟨A,x₀,hA,hx₀,count⟩ := actual_interval_factor_count r q hp H C γ hH hC hγ
  let cost : ℝ := 2*(D : ℝ)*A*(4+|momentConstant (moment r q : ℝ)|)
  refine ⟨max x₀ ((2 : ℝ)^(100 : ℕ)), cost+1, hx₀.trans (le_max_left _ _), by dsimp [cost]; positivity,?_⟩
  intro X B E ψ S b d u v factors starts M hX hB hE hBE hlo hhi hs hb hcard hcover hfactor
  have hx := (le_max_left x₀ ((2 : ℝ)^(100 : ℕ))).trans hX
  have hXp : 0 < X := zero_lt_one.trans_le (hx₀.trans hx)
  by_cases hS : S.Nonempty
  · obtain ⟨i,hi⟩ := hS
    have hsum := shape_box_of_factor_counts X B E ψ δ γ A D
      ((le_max_right x₀ ((2 : ℝ)^(100 : ℕ))).trans hX) hB hE hBE hlo hhi hδ hA.le
      i (b i) (d i) (u i) (v i) (hs i hi) (hb i hi) (decide (B<E)) (r,q) hp S factors starts hcard hcover
      (fun j hj F hF => by
        obtain ⟨hdeg,hir,hprim,hr,hq,hsupp,hcoeff,hstart⟩ := hfactor j hj F hF
        have hm : profileM0 ψ = mesh ψ := by unfold profileM0 mesh; ring
        rw [hm]
        exact count X B E ψ δ j F (starts j F) b d u v hx hB hE hBE hδ hlo hhi hj hdeg hir hprim hr hq
          hsupp hcoeff (fun k hk => hs k (hstart k hk).1) (fun k hk => hb k (hstart k hk).1)
          (fun k hk => (hstart k hk).2.1) (fun k hk => (hstart k hk).2.2))
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hXp.le _))
  · have hS' := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hS',Finset.card_empty,Nat.cast_zero]
    have hcost : 0 ≤ cost := by dsimp [cost]; positivity
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hXp.le _)

end
end E365Global
