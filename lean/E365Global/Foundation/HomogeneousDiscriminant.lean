/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.SmallDegreeCovariance

/-!
# A fixed-degree discriminant evaluator on homogeneous forms

The definition below evaluates the chosen left affine chart. In arbitrary degree
it is not yet asserted to be an intrinsic binary-form discriminant. The proved
chart and linear-substitution invariance laws here have degrees two and three.
They include leading-coefficient loss, singular substitutions, and every
characteristic. No new bundled binary-form structure is introduced.
-/

namespace MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The supplied-degree determinant evaluated on the left chart `F(X,1)`.
Its intrinsic chart and covariance laws are proved below in degrees two and three. -/
noncomputable def fixedDegreeDiscr (F : MvPolynomial (Fin 2) R) (n : ℕ) : R :=
  Polynomial.fixedDegreeDiscr (affineChartLeft F) n

/-- Substitute `(a*X₀+b*X₁,c*X₀+d*X₁)` into a bivariate polynomial. -/
noncomputable def linearChange (F : MvPolynomial (Fin 2) R) (a b c d : R) :
    MvPolynomial (Fin 2) R :=
  aeval ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1] F

/-- The left chart commutes with multiplication by a coefficient. -/
lemma affineChartLeft_C_mul (F : MvPolynomial (Fin 2) R) (t : R) :
    affineChartLeft (C t * F) = Polynomial.C t * affineChartLeft F := by
  simp [affineChartLeft]

/-- Changing the coefficient ring does not change which affine chart is used. -/
lemma affineChartLeft_map (F : MvPolynomial (Fin 2) R) (φ : R →+* S) :
    affineChartLeft (map φ F) = (affineChartLeft F).map φ := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [affineChartLeft]
  | add F G hF hG => simp [affineChartLeft] at hF hG ⊢; rw [hF, hG]
  | mul_X F i hF =>
    fin_cases i <;> simp [affineChartLeft] at hF ⊢ <;> rw [hF]

/-- Scaling the coefficients has discriminant weight `2*(n-1)` for positive degree. -/
lemma fixedDegreeDiscr_C_mul (F : MvPolynomial (Fin 2) R) {n : ℕ}
    (hn : 0 < n) (t : R) :
    fixedDegreeDiscr (C t * F) n = t ^ (2 * (n - 1)) * fixedDegreeDiscr F n := by
  unfold fixedDegreeDiscr
  rw [affineChartLeft_C_mul, Polynomial.fixedDegreeDiscr_C_mul _ hn]

/-- Negating coefficients preserves this evaluator for positive supplied degree. -/
lemma fixedDegreeDiscr_neg (F : MvPolynomial (Fin 2) R) {n : ℕ} (hn : 0 < n) :
    fixedDegreeDiscr (-F) n = fixedDegreeDiscr F n := by
  unfold fixedDegreeDiscr
  simp only [affineChartLeft, map_neg]
  exact Polynomial.fixedDegreeDiscr_neg _ hn

/-- The determinant evaluator commutes with every coefficient ring homomorphism. -/
lemma fixedDegreeDiscr_map (F : MvPolynomial (Fin 2) R) (n : ℕ) (φ : R →+* S) :
    fixedDegreeDiscr (map φ F) n = φ (fixedDegreeDiscr F n) := by
  unfold fixedDegreeDiscr
  rw [affineChartLeft_map, Polynomial.fixedDegreeDiscr_map]

/-- The zero form has zero evaluator in degrees at least two. -/
lemma fixedDegreeDiscr_zero {n : ℕ} (hn : 2 ≤ n) :
    fixedDegreeDiscr (0 : MvPolynomial (Fin 2) R) n = 0 := by
  unfold fixedDegreeDiscr
  simpa [affineChartLeft] using Polynomial.fixedDegreeDiscr_zero (R := R) hn

/-- Ordinary discriminant agreement explicitly requires the left chart's actual degree. -/
lemma fixedDegreeDiscr_eq_discr {F : MvPolynomial (Fin 2) R} {n : ℕ}
    (hdeg : (affineChartLeft F).natDegree = n) :
    fixedDegreeDiscr F n = (affineChartLeft F).discr :=
  Polynomial.fixedDegreeDiscr_eq_discr hdeg

namespace IsHomogeneous

variable {F : MvPolynomial (Fin 2) R} {n : ℕ}

/-- A linear substitution preserves the specified homogeneous degree, even when singular. -/
lemma linearChange (hF : F.IsHomogeneous n) (a b c d : R) :
    (MvPolynomial.linearChange F a b c d).IsHomogeneous n := by
  simpa only [MvPolynomial.linearChange, one_mul] using
    hF.aeval ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1] (n := 1) (by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X d 1))

/-- Taking the left chart of a changed form is the actual homogenized affine substitution. -/
lemma affineChartLeft_linearChange (hF : F.IsHomogeneous n) (a b c d : R) :
    affineChartLeft (MvPolynomial.linearChange F a b c d) =
      Polynomial.homogeneousLinearTransform (affineChartLeft F) n a b c d := by
  unfold affineChartLeft MvPolynomial.linearChange
  rw [comp_aeval_apply]
  have he : (fun i : Fin 2 ↦ MvPolynomial.aeval ![(Polynomial.X : Polynomial R), 1]
      (![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1] i)) =
      ![Polynomial.C a * Polynomial.X + Polynomial.C b,
        Polynomial.C c * Polynomial.X + Polynomial.C d] := by
    funext i
    fin_cases i <;> simp
  rw [he]
  change _ = MvPolynomial.aeval _ ((affineChartLeft F).homogenize n)
  rw [hF.homogenize_affineChartLeft]

/-- The chosen evaluator is also the right-chart evaluator on homogeneous quadratics. -/
lemma fixedDegreeDiscr_eq_rightChart_two (hF : F.IsHomogeneous 2) :
    MvPolynomial.fixedDegreeDiscr F 2 = Polynomial.fixedDegreeDiscr (affineChartRight F) 2 :=
  hF.fixedDegreeDiscr_affineCharts_two.symm

/-- The chosen evaluator is also the right-chart evaluator on homogeneous cubics. -/
lemma fixedDegreeDiscr_eq_rightChart_three (hF : F.IsHomogeneous 3) :
    MvPolynomial.fixedDegreeDiscr F 3 = Polynomial.fixedDegreeDiscr (affineChartRight F) 3 :=
  hF.fixedDegreeDiscr_affineCharts_three.symm

/-- Quadratic forms have determinant-squared covariance under actual bivariate substitution. -/
lemma fixedDegreeDiscr_linearChange_two (hF : F.IsHomogeneous 2) (a b c d : R) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) 2 =
      (a * d - b * c) ^ 2 * MvPolynomial.fixedDegreeDiscr F 2 := by
  unfold MvPolynomial.fixedDegreeDiscr
  rw [hF.affineChartLeft_linearChange]
  exact Polynomial.fixedDegreeDiscr_homogeneousLinearTransform_two _ a b c d

/-- Cubic forms have determinant-sixth-power covariance under actual bivariate substitution. -/
lemma fixedDegreeDiscr_linearChange_three (hF : F.IsHomogeneous 3) (a b c d : R) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) 3 =
      (a * d - b * c) ^ 6 * MvPolynomial.fixedDegreeDiscr F 3 := by
  unfold MvPolynomial.fixedDegreeDiscr
  rw [hF.affineChartLeft_linearChange]
  exact Polynomial.fixedDegreeDiscr_homogeneousLinearTransform_three _ a b c d

/-- Swapping coordinate names preserves the quadratic evaluator. -/
lemma fixedDegreeDiscr_rename_swap_two (hF : F.IsHomogeneous 2) :
    MvPolynomial.fixedDegreeDiscr (rename (Equiv.swap (0 : Fin 2) 1) F) 2 =
      MvPolynomial.fixedDegreeDiscr F 2 := by
  unfold MvPolynomial.fixedDegreeDiscr
  rw [affineChartLeft_rename_swap]
  exact hF.fixedDegreeDiscr_affineCharts_two

/-- Swapping coordinate names preserves the cubic evaluator. -/
lemma fixedDegreeDiscr_rename_swap_three (hF : F.IsHomogeneous 3) :
    MvPolynomial.fixedDegreeDiscr (rename (Equiv.swap (0 : Fin 2) 1) F) 3 =
      MvPolynomial.fixedDegreeDiscr F 3 := by
  unfold MvPolynomial.fixedDegreeDiscr
  rw [affineChartLeft_rename_swap]
  exact hF.fixedDegreeDiscr_affineCharts_three

/-- Determinants `1` and `-1` preserve the quadratic evaluator over every commutative ring. -/
lemma fixedDegreeDiscr_linearChange_two_of_det_eq_one_or_neg_one
    (hF : F.IsHomogeneous 2) (a b c d : R) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) 2 =
      MvPolynomial.fixedDegreeDiscr F 2 := by
  rw [hF.fixedDegreeDiscr_linearChange_two]
  rcases hdet with hdet | hdet <;> norm_num [hdet]

/-- Determinants `1` and `-1` preserve the cubic evaluator over every commutative ring. -/
lemma fixedDegreeDiscr_linearChange_three_of_det_eq_one_or_neg_one
    (hF : F.IsHomogeneous 3) (a b c d : R) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) 3 =
      MvPolynomial.fixedDegreeDiscr F 3 := by
  rw [hF.fixedDegreeDiscr_linearChange_three]
  rcases hdet with hdet | hdet <;> norm_num [hdet]

end IsHomogeneous

end MvPolynomial
