import E365Global.OccupiedMinor

/-! The bounded rectangle contains every term of the scaled original
sections and every term of each shifted factor. -/
namespace E365Global
open Polynomial P0365Subquarter
noncomputable section

theorem scaled_original_section_degrees (y t h : ℝ) (ht : 0 ≤ t) (i j : ℕ) :
    let P := chartDilation t h (originalSection y i j)
    P.natDegree ≤ j ∧ ∀ k, (P.coeff k).natDegree ≤ 2*i+3*j := by
  intro P
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  let Q : SourcePolynomial := MvPolynomial.monomial e 1
  have hQ : ∀ f ∈ Q.support, f 0 ≤ i ∧ f 1 ≤ j := by
    intro f hf
    have he : f = e := (show e = f by simpa [Q] using hf).symm
    subst f
    simp [e]
  have hrep : P = scaledEquation (Real.sqrt t) y h Q := by
    dsimp [P,Q]
    simp only [scaledEquation, MvPolynomial.eval₂Hom_monomial]
    rw [e.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [e, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, one_mul,
      Real.sq_sqrt ht, originalSection, map_mul, map_pow, map_add, dilation_C, dilation_X,
      X_comp, C_comp]
  rw [hrep]
  exact equation_degrees Q i j hQ (Real.sqrt t) y h

theorem scaled_shifted_factor_degrees (F : SourcePolynomial) (r q : ℕ)
    (hs : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (Xshell m R y H : ℝ)
    (hX : 0 < Xshell) (hR : 0 < R) (s : Fin 2 →₀ ℕ) :
    let D := 2*r+3*q
    let P := C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)
    let Q := chartDilation (Xshell^(-m)) Xshell⁻¹ (chartMonomial s * P)
    Q.natDegree ≤ s 1+q ∧ ∀ j, (Q.coeff j).natDegree ≤ s 0+D := by
  intro D P Q
  let t := Xshell^(-m)
  let V := chartDilation t Xshell⁻¹ P
  obtain ⟨hV,hv⟩ := occupied_chart_degrees F r q hs Xshell m R y H hX hR
  have hn : V.natDegree ≤ q := hV
  have htd (j : ℕ) : (V.coeff j).natDegree ≤ D := hv j
  have hrep : Q = C (C (t^(s 0)*Xshell⁻¹^(s 1))) *
      (C ((X : Polynomial ℝ)^(s 0))*(X^(s 1)*V)) := by
    change chartDilation t Xshell⁻¹ (chartMonomial s*P) = _
    rw [map_mul,dilation_chart_monomial,chartMonomial]
    simp only [mul_assoc,V]
  rw [hrep]
  refine ⟨(natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans
    (natDegree_mul_le_of_le (by simp) hn)), ?_⟩
  intro j
  rw [coeff_C_mul,coeff_C_mul,coeff_X_pow_mul']
  apply (natDegree_C_mul_le _ _).trans
  split_ifs with h
  · exact natDegree_mul_le_of_le (by simp) (htd (j-s 1))
  · simp

end
end E365Global
