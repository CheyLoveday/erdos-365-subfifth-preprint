import E365M1.PlaneSieveFactor
import Mathlib.Data.Int.NatAbs

/-! Read the cleared top-eight equation and its coefficient heights directly
from the original rational point on the assigned bivariate polynomial. -/
namespace E365M1
open Polynomial P0365Subquarter
noncomputable section

private def rectangleExponent (t : Fin 4 × Fin 3) := planeIndex t.1.val t.2.val

private theorem inject_rectangle : Function.Injective rectangleExponent := by
  intro s t h
  have hx := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have hy := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  exact Prod.ext (Fin.ext (by simpa [rectangleExponent,planeIndex] using hx))
    (Fin.ext (by simpa [rectangleExponent,planeIndex] using hy))

private theorem rectangle_expansion (F : SourcePolynomial) (hs : ∀ e ∈ F.support, e 0 ≤ 3 ∧ e 1 ≤ 2) :
    (∑ t : Fin 4 × Fin 3, MvPolynomial.monomial (rectangleExponent t) (F.coeff (rectangleExponent t)))=F := by
  classical
  ext e
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ F.support
  · obtain ⟨hi,hj⟩ := hs e he
    let t : Fin 4 × Fin 3 := (⟨e 0,by omega⟩,⟨e 1,by omega⟩)
    have ht : rectangleExponent t=e := by ext k; fin_cases k <;> simp [t,rectangleExponent,planeIndex]
    rw [←ht]
    simp [inject_rectangle.eq_iff]
  · have hz := MvPolynomial.notMem_support_iff.mp he
    rw [hz]
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with hh
    · simpa [hh] using hz
    · rfl

/-- The cleared homogeneous equation holds at the same original rational
zero, with the two original denominators. -/
theorem top_eight_source_equation (F : SourcePolynomial) (hs : ∀ e ∈ F.support, e 0 ≤ 3 ∧ e 1 ≤ 2)
    (b d u v : ℕ) (hd : 0 < d) (hu : 0 < u) (hz : polynomialValue F (sourcePoint b d u v)=0) :
    homogeneous32 (planeCoefficients F) b d u v=0 := by
  classical
  have hac : polynomialValue F (sourcePoint b d u v) =
      ∑ t : Fin 4 × Fin 3, (planeCoefficients F t.1 t.2 : ℚ)*((b:ℚ)/d)^t.1.val*((v:ℚ)/u)^t.2.val := by
    conv_lhs => rw [←rectangle_expansion F hs]
    simp only [polynomialValue,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_monomial]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp [rectangleExponent,planeIndex,planeCoefficients,Fin.prod_univ_two,sourcePoint,mul_assoc]
  rw [hac,Fintype.sum_prod_type] at hz
  simp [Fin.sum_univ_succ] at hz
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hu' : (u:ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  field_simp [hd',hu'] at hz
  change (denominatorSection _ 2 _ _)*_ + _ + _=0
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp only [denominatorSection,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  linear_combination hz

/-- Exact first degree three and the top exclusions identify the
nonzero coefficient which all source denominators divide. -/
theorem top_eight_denominator_coefficient (F : SourcePolynomial)
    (hs : ∀ e ∈ F.support, e 0 ≤ 3 ∧ e 1 ≤ 2) (ht : ∃ e ∈ F.support, e 0=3)
    (h9 : cuspCoefficient (planeCoefficients F) 9=0) (h12 : cuspCoefficient (planeCoefficients F) 12=0) :
    planeCoefficients F 3 0 ≠ 0 := by
  obtain ⟨e,he,hi⟩ := ht
  have hh := MvPolynomial.mem_support_iff.mp he
  have hq := (hs e he).2
  have hre : planeIndex 3 (e 1)=e := by ext k; fin_cases k <;> simp [planeIndex,hi]
  have hn : planeCoefficients F 3 (e 1) ≠ 0 := by simpa only [planeCoefficients,hre] using hh
  obtain ⟨_,hc9,_,hc12⟩ := high_cusp_coefficients (planeCoefficients F)
  have hj : e 1=0 ∨ e 1=1 ∨ e 1=2 := by omega
  rcases hj with h | h | h
  · simpa [h] using hn
  · exact False.elim ((h ▸ hn) (hc9.symm.trans h9))
  · exact False.elim ((h ▸ hn) (hc12.symm.trans h12))

private theorem section_height (c : ℕ → ℕ → ℤ) (H d : ℕ) (h1 : 1 ≤ H) (hd : d ≤ H)
    (hc : ∀ i j, (c i j).natAbs ≤ H) (j k : ℕ) :
    ((denominatorPolynomial c j d).coeff k).natAbs ≤ 4*H^4 := by
  rw [denominatorPolynomial,finsetSum_coeff]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range 4, H^4 := by
      apply Finset.sum_le_sum
      intro i _
      rw [coeff_C_mul_X_pow]
      split_ifs
      · rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
        have hh := Nat.mul_le_mul ((Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right (by omega : 0 < H) (Nat.sub_le 3 i))) (hc i j)
        simpa only [show H^4=H^3*H by ring] using hh
      · simp
    _ = _ := by simp

private theorem convolution (f g : Polynomial ℤ) (T k : ℕ)
    (hf : ∀ i, (f.coeff i).natAbs ≤ T) (hg : ∀ i, (g.coeff i).natAbs ≤ T) :
    ((f*g).coeff k).natAbs ≤ (k+1)*T^2 := by
  rw [coeff_mul]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _x ∈ Finset.antidiagonal k, T*T := by
      apply Finset.sum_le_sum
      intro x _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hf x.1) (hg x.2)
    _ = _ := by simp [pow_two]

/-- When d divides the nonzero degree-three boundary coefficient, the
coefficient height of the actual discriminant is bounded by 400 H⁸. -/
theorem top_eight_discriminant_height (c : ℕ → ℕ → ℤ) (H d : ℕ) (h1 : 1 ≤ H) (hd : d ≤ H)
    (hc : ∀ i j, (c i j).natAbs ≤ H) (h9 : cuspCoefficient c 9=0) (h10 : cuspCoefficient c 10=0)
    (h12 : cuspCoefficient c 12=0) (k : ℕ) :
    ((denominatorDiscriminant c d).coeff k).natAbs ≤ 400*H^8 := by
  by_cases hk : k ≤ 4
  · let T := 4*H^4
    have u := section_height c H d h1 hd hc
    have h (f g : Polynomial ℤ) (hf : ∀ i, (Polynomial.coeff f i).natAbs ≤ T) (hg : ∀ i, (Polynomial.coeff g i).natAbs ≤ T) :
        ((f*g).coeff k).natAbs ≤ 5*T^2 :=
      (convolution f g T k hf hg).trans (Nat.mul_le_mul_right (T^2) (show k+1 ≤ 5 by omega))
    rw [denominatorDiscriminant,pow_two,mul_assoc,coeff_sub,coeff_C_mul]
    have hr := h _ _ (u 1) (u 1)
    have hl := h _ _ (u 2) (u 0)
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul]
    change _ + 4*_ ≤ _
    calc
      _ ≤ 5*T^2+4*(5*T^2) := Nat.add_le_add hr (Nat.mul_le_mul_left _ hl)
      _ = _ := by dsimp [T]; ring
  · rw [coeff_eq_zero_of_natDegree_lt ((top_eight_discriminant_degree c d h9 h10 h12).trans_lt (lt_of_not_ge hk))]
    simp

end
end E365M1
