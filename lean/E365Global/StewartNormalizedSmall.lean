import E365Global.StewartUnitReduction
import E365Global.Foundation.SignedSmallSolutionCounting
import E365Global.Foundation.GeneralProjectiveLaws
import E365Global.Foundation.DiscriminantSeparable
import Mathlib.Algebra.MvPolynomial.Funext

namespace E365Global.Stewart
open Polynomial StewartFoundation P0365Subquarter
noncomputable section
set_option autoImplicit false

/-- A nonzero scalar and an invertible rational coordinate change in the
signed descent preserve regularity at the fixed homogeneous degree. -/
theorem transformed_discriminant_ne_zero (f q : Polynomial ℤ)
    (hs : (rationalPolynomial f).Separable) (hd : 3 ≤ f.natDegree)
    (htransform : fromSource f q f.natDegree) :
    MvPolynomial.fixedDegreeDiscr (q.homogenize f.natDegree) f.natDegree ≠ 0 := by
  let d := f.natDegree
  have hdq : (rationalPolynomial f).natDegree = d :=
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) f
  have hreg : MvPolynomial.fixedDegreeDiscr (f.homogenize d) d ≠ 0 := by
    change (MvPolynomial.aeval ![Polynomial.X,1] (f.homogenize d)).fixedDegreeDiscr d ≠ 0
    rw [aeval_homogenize_X_one f (by rfl : f.natDegree ≤ d)]
    intro he
    have hr := Polynomial.fixedDegreeDiscr_map f d (Int.castRingHom ℚ)
    change (rationalPolynomial f).fixedDegreeDiscr d = _ at hr
    rw [he,map_zero,← hdq,Polynomial.fixedDegreeDiscr_natDegree] at hr
    exact (Polynomial.discr_ne_zero_iff_separable (f := rationalPolynomial f) (by rw [hdq]; dsimp [d]; omega)).mpr hs hr
  obtain ⟨a,b,c,e,t,hdet,_,hw⟩ := htransform
  have he : MvPolynomial.linearChange (f.homogenize d) a b c e = MvPolynomial.C t * q.homogenize d := by
    apply MvPolynomial.funext
    intro v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hv,MvPolynomial.eval_linearChange]
    conv_rhs => rw [hv,map_mul,MvPolynomial.eval_C]
    exact hw _ _
  have h := (Polynomial.isHomogeneous_homogenize f (n := d)).fixedDegreeDiscr_linearChange (by dsimp [d]; omega) a b c e
  rw [he,MvPolynomial.fixedDegreeDiscr_C_mul _ (by dsimp [d]; omega)] at h
  intro hz
  rw [hz,mul_zero] at h
  exact mul_ne_zero (pow_ne_zero _ hdet) hreg h.symm

/-- Raising the absolute determinant to 41 supplies the published
discriminant-to-level hypothesis at either signed unit. -/
theorem determinant_41_estimate (F : MvPolynomial (Fin 2) ℤ) (d : ℕ)
    (hd : 3 ≤ d) (hF : F.IsHomogeneous d) (hD : MvPolynomial.fixedDegreeDiscr F d ≠ 0)
    (a b c e : ℤ) (hdet : |a*e-b*c|=41) :
    (41:ℝ)^(d*(d-1)) ≤ ‖((MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c e) d : ℤ) : ℂ)‖ := by
  rw [hF.fixedDegreeDiscr_linearChange (by omega),Int.cast_mul,Int.cast_pow,norm_mul,norm_pow,Complex.norm_intCast]
  have hh : |((a*e-b*c : ℤ):ℝ)|=41 := by exact_mod_cast hdet
  rw [hh]
  have h1 : 1 ≤ ‖((MvPolynomial.fixedDegreeDiscr F d : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hD
  exact le_mul_of_one_le_right (by positivity) h1

private theorem one_fifth_le_theta (d : ℕ) (hd : 3 ≤ d) : (1/5 : ℝ) ≤ smallTheta d 1 := by
  have hdr : (3:ℝ) ≤ d := by exact_mod_cast hd
  apply le_min
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · have hB : 1 < smallMahlerBase := (by norm_num : (1:ℝ)<7/2).trans seven_halves_lt_smallMahlerBase
    have hlog := Real.log_le_log (x := (7/2:ℝ)^5) (y := (41:ℝ)^2/3) (by norm_num) (by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at hlog
    have hb : Real.log smallMahlerBase = (1/2:ℝ)*Real.log 41-(1/4:ℝ)*Real.log 3 := by
      unfold smallMahlerBase
      rw [Real.log_div (by positivity) (by positivity),Real.log_rpow (by norm_num),Real.log_rpow (by norm_num)]
    have hr : Real.log (7/2) / Real.log smallMahlerBase ≤ (4/5:ℝ) := by
      apply (div_le_iff₀ (Real.log_pos hB)).mpr
      rw [hb]
      norm_num at hlog
      linarith
    dsimp [smallThetaOne]
    linarith

/-- On an occupied, discriminant-enlarged unit chart, choose a unimodular
representative and count both signs of its second coordinate up to M squared. -/
theorem unit_small_representative (F : MvPolynomial (Fin 2) ℤ) (d : ℕ)
    (hF : F.IsHomogeneous d) (hd : 3 ≤ d) (σ : ℤ) (hσ : σ=1 ∨ σ= -1)
    (x y : ℤ) (hc : IsCoprime x y) (hx : MvPolynomial.eval ![x,y] F = σ)
    (hD : (41:ℝ)^(d*(d-1)) ≤ ‖((MvPolynomial.fixedDegreeDiscr F d : ℤ) : ℂ)‖) :
    ∃ a b c e : ℤ, (a*e-b*c=1 ∨ a*e-b*c= -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c e) d σ ∧
      let G := MvPolynomial.linearChange F a b c e
      let M := integerMahlerMeasure (MvPolynomial.affineChartLeft G)
      (signedSmallSolutions G σ (M^2)).Finite ∧ (signedSmallSolutions G σ (M^2)).ncard ≤ 22*d+2 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> omega
  have hn : ‖(σ:ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hD' : (41*‖(σ:ℂ)‖^(2/(d:ℝ)+(1:ℝ)))^(d*(d-1)) ≤ ‖((MvPolynomial.fixedDegreeDiscr F d:ℤ):ℂ)‖ := by simpa only [hn,Real.one_rpow,mul_one] using hD
  obtain ⟨a,b,c,e,hdet,hrep,_,hf,hbd⟩ := exists_minimumMahlerRepresentative_signed_small_count_of_primitive_value
    hF hd (ε := 1) (by norm_num) hσ0 hc hx hD'
  refine ⟨a,b,c,e,hdet,hrep,hf,?_⟩
  have ht := one_fifth_le_theta d hd
  have hr : (0:ℝ) ≤ d := by positivity
  have he : 2*(d:ℝ)/smallTheta d 1 ≤ 10*d := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg hr (sub_nonneg.mpr ht)]
  have hnum : (2:ℝ)*(2*d/smallTheta d 1+d+1) ≤ 22*d+2 := by linarith
  exact_mod_cast hbd.trans hnum

end
end E365Global.Stewart
