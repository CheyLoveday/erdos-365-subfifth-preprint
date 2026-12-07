/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.FixedDegreeDiscriminantSmallDegrees
import E365Global.Foundation.HomogeneousCharts

/-!
# Fixed-degree discriminant covariance in degrees two and three

These identities retain the supplied degree when leading coefficients vanish.
The substitution is the actual algebra evaluation of the homogenized polynomial
at two linear forms. No nonsingularity or characteristic hypothesis is used.
-/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Substitute two affine linear polynomials into the fixed-degree homogenization. -/
noncomputable def homogeneousLinearTransform (p : R[X]) (n : ℕ) (a b c d : R) : R[X] :=
  MvPolynomial.aeval ![C a * X + C b, C c * X + C d] (p.homogenize n)

/-- The actual substitution is the finite sum of transformed homogeneous monomials. -/
lemma homogeneousLinearTransform_eq_sum (p : R[X]) (n : ℕ) (a b c d : R) :
    homogeneousLinearTransform p n a b c d =
      ∑ k ∈ Finset.range (n + 1),
        C (p.coeff k) * (C a * X + C b) ^ k * (C c * X + C d) ^ (n - k) := by
  simp only [homogeneousLinearTransform, homogenize, MvPolynomial.aeval_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro k _
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two,
    mul_assoc]

/-- Explicit coefficients of the actual quadratic substitution, including degree drops. -/
lemma homogeneousLinearTransform_two_eq (p : R[X]) (a b c d : R) :
    homogeneousLinearTransform p 2 a b c d =
      C (p.coeff 0 * d ^ 2 + p.coeff 1 * b * d + p.coeff 2 * b ^ 2) +
      C (2 * p.coeff 0 * c * d + p.coeff 1 * (a * d + b * c) + 2 * p.coeff 2 * a * b) * X +
      C (p.coeff 0 * c ^ 2 + p.coeff 1 * a * c + p.coeff 2 * a ^ 2) * X ^ 2 := by
  rw [homogeneousLinearTransform_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    pow_zero, pow_one, mul_one, zero_add, map_add, map_mul, map_pow, C_ofNat]
  ring

/-- Explicit coefficients of the actual cubic substitution, including degree drops. -/
lemma homogeneousLinearTransform_three_eq (p : R[X]) (a b c d : R) :
    homogeneousLinearTransform p 3 a b c d =
      C (p.coeff 0 * d ^ 3 + p.coeff 1 * b * d ^ 2 + p.coeff 2 * b ^ 2 * d + p.coeff 3 * b ^ 3) +
      C (3 * p.coeff 0 * c * d ^ 2 + p.coeff 1 * (a * d ^ 2 + 2 * b * c * d) +
        p.coeff 2 * (2 * a * b * d + b ^ 2 * c) + 3 * p.coeff 3 * a * b ^ 2) * X +
      C (3 * p.coeff 0 * c ^ 2 * d + p.coeff 1 * (2 * a * c * d + b * c ^ 2) +
        p.coeff 2 * (a ^ 2 * d + 2 * a * b * c) + 3 * p.coeff 3 * a ^ 2 * b) * X ^ 2 +
      C (p.coeff 0 * c ^ 3 + p.coeff 1 * a * c ^ 2 + p.coeff 2 * a ^ 2 * c + p.coeff 3 * a ^ 3) *
        X ^ 3 := by
  rw [homogeneousLinearTransform_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    pow_zero, pow_one, mul_one, zero_add, map_add, map_mul, map_pow, C_ofNat]
  ring

/-- Fixed-degree reflection preserves the quadratic discriminant without a degree hypothesis. -/
lemma fixedDegreeDiscr_reflect_two (p : R[X]) :
    fixedDegreeDiscr (p.reflect 2) 2 = fixedDegreeDiscr p 2 := by
  simp only [fixedDegreeDiscr_two, coeff_reflect, revAt_le (by decide : 0 ≤ 2),
    revAt_le (by decide : 1 ≤ 2), revAt_le (by decide : 2 ≤ 2), Nat.reduceSub]
  ring

/-- Fixed-degree reflection also preserves the cubic discriminant without a degree hypothesis. -/
lemma fixedDegreeDiscr_reflect_three (p : R[X]) :
    fixedDegreeDiscr (p.reflect 3) 3 = fixedDegreeDiscr p 3 := by
  simp only [fixedDegreeDiscr_three, coeff_reflect, revAt_le (by decide : 0 ≤ 3),
    revAt_le (by decide : 1 ≤ 3), revAt_le (by decide : 2 ≤ 3),
    revAt_le (by decide : 3 ≤ 3), Nat.reduceSub]
  ring

/-- Quadratic substitution multiplies the fixed-degree discriminant by the determinant squared. -/
lemma fixedDegreeDiscr_homogeneousLinearTransform_two (p : R[X]) (a b c d : R) :
    fixedDegreeDiscr (homogeneousLinearTransform p 2 a b c d) 2 =
      (a * d - b * c) ^ 2 * fixedDegreeDiscr p 2 := by
  simp only [fixedDegreeDiscr_two, homogeneousLinearTransform_two_eq, coeff_add,
    coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num
  ring

/-- Cubic substitution multiplies the fixed-degree discriminant by the sixth determinant power. -/
lemma fixedDegreeDiscr_homogeneousLinearTransform_three (p : R[X]) (a b c d : R) :
    fixedDegreeDiscr (homogeneousLinearTransform p 3 a b c d) 3 =
      (a * d - b * c) ^ 6 * fixedDegreeDiscr p 3 := by
  simp only [fixedDegreeDiscr_three, homogeneousLinearTransform_three_eq, coeff_add,
    coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num
  ring

end Polynomial

namespace MvPolynomial.IsHomogeneous

variable {R : Type*} [CommRing R] {F : MvPolynomial (Fin 2) R}

/-- The two homogeneous quadratic charts have the same fixed-degree discriminant. -/
lemma fixedDegreeDiscr_affineCharts_two (hF : F.IsHomogeneous 2) :
    Polynomial.fixedDegreeDiscr (MvPolynomial.affineChartRight F) 2 =
      Polynomial.fixedDegreeDiscr (MvPolynomial.affineChartLeft F) 2 := by
  rw [hF.affineChartRight_eq_reflect]
  exact Polynomial.fixedDegreeDiscr_reflect_two _

/-- The two homogeneous cubic charts have the same fixed-degree discriminant. -/
lemma fixedDegreeDiscr_affineCharts_three (hF : F.IsHomogeneous 3) :
    Polynomial.fixedDegreeDiscr (MvPolynomial.affineChartRight F) 3 =
      Polynomial.fixedDegreeDiscr (MvPolynomial.affineChartLeft F) 3 := by
  rw [hF.affineChartRight_eq_reflect]
  exact Polynomial.fixedDegreeDiscr_reflect_three _

end MvPolynomial.IsHomogeneous
