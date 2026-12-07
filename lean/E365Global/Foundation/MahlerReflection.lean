/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.MahlerRepresentative
import Mathlib.Tactic.Ring

/-!
# Mahler measure under sign and second-coordinate reflection

The polynomial identities include zero and repeated roots.
The binary chart uses the supplied homogeneous degree, not its affine degree.
Only this special coordinate change preserves the chart's Mahler measure.
-/

open Polynomial

namespace Polynomial

/-- A constant of norm one does not change Mahler measure, including at zero. -/
lemma mahlerMeasure_C_mul_of_norm_eq_one (p : ℂ[X]) {a : ℂ} (ha : ‖a‖ = 1) :
    (C a * p).mahlerMeasure = p.mahlerMeasure := by
  rw [mahlerMeasure_mul, mahlerMeasure_const, ha, one_mul]

/-- Changing the sign of a complex polynomial does not change its Mahler measure. -/
lemma mahlerMeasure_neg (p : ℂ[X]) : (-p).mahlerMeasure = p.mahlerMeasure := by
  simpa using mahlerMeasure_C_mul_of_norm_eq_one p (a := -1) (by simp)

/-- Reflection negates every root and changes the leading coefficient by a unit. -/
lemma mahlerMeasure_comp_neg_X (p : ℂ[X]) :
    (p.comp (-X)).mahlerMeasure = p.mahlerMeasure := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
    comp_neg_X_leadingCoeff_eq, roots_comp_neg_X]
  simp [norm_pow, Multiset.map_map]

private lemma homogeneousLinearTransform_reflectSecond {R : Type*} [CommRing R]
    (p : R[X]) {r : ℕ} (hp : p.natDegree ≤ r) :
    homogeneousLinearTransform p r 1 0 0 (-1) = C ((-1 : R) ^ r) * p.comp (-X) := by
  rw [homogeneousLinearTransform_eq_sum]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree < r + 1)]
  simp only [C_1, C_0, one_mul, add_zero, zero_mul, zero_add,
    sum_comp, mul_comp, C_comp, pow_comp, X_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkr : k ≤ r := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
  have hs : (-1 : R) ^ (r - k) = (-1 : R) ^ r * (-1 : R) ^ k := by
    have he : (-1 : R) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    calc
      (-1 : R) ^ (r - k) = (-1 : R) ^ (r - k) * (-1 : R) ^ (k + k) := by rw [he, mul_one]
      _ = (-1 : R) ^ r * (-1 : R) ^ k := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  rw [← C_pow, hs, map_mul]
  rw [neg_pow (X : R[X]) k]
  simp only [C_pow, C_neg, C_1]
  ring

end Polynomial

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- Reflect only the second coordinate; the represented target is unchanged. -/
noncomputable def reflectSecond (F : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  linearChange F 1 0 0 (-1)

/-- The actual reflected form evaluates at the negated second coordinate. -/
lemma eval_reflectSecond (F : MvPolynomial (Fin 2) R) (x y : R) :
    eval ![x, y] (reflectSecond F) = eval ![x, -y] F := by
  simp [reflectSecond, eval_linearChange]

/-- Second-coordinate reflection is an involution on forms. -/
lemma reflectSecond_reflectSecond (F : MvPolynomial (Fin 2) R) :
    reflectSecond (reflectSecond F) = F := by
  unfold reflectSecond
  rw [linearChange_comp]
  simp only [zero_mul, mul_zero, add_zero, zero_add, neg_mul_neg, mul_one]
  unfold linearChange
  have he : (![C (1 : R) * X 0 + C 0 * X 1,
      C 0 * X 0 + C 1 * X 1] : Fin 2 → MvPolynomial (Fin 2) R) = X := by
    funext i
    fin_cases i <;> simp
  rw [he, aeval_X_left_apply]

namespace IsHomogeneous

variable {F : MvPolynomial (Fin 2) R} {r : ℕ}

/-- Reflection retains the specified homogeneous degree, even for the zero form. -/
lemma reflectSecond (hF : F.IsHomogeneous r) :
    (MvPolynomial.reflectSecond F).IsHomogeneous r := hF.linearChange 1 0 0 (-1)

/-- The chart sign depends on the supplied homogeneous degree, including degree loss. -/
lemma affineChartLeft_reflectSecond (hF : F.IsHomogeneous r) :
    affineChartLeft (MvPolynomial.reflectSecond F) =
      Polynomial.C ((-1 : R) ^ r) * (affineChartLeft F).comp (-Polynomial.X) := by
  rw [MvPolynomial.reflectSecond, hF.affineChartLeft_linearChange]
  exact Polynomial.homogeneousLinearTransform_reflectSecond _ hF.natDegree_affineChartLeft_le

/-- The first matrix column is unchanged, so the supplied top coefficient is unchanged. -/
lemma coeff_affineChartLeft_reflectSecond (hF : F.IsHomogeneous r) :
    (affineChartLeft (MvPolynomial.reflectSecond F)).coeff r = (affineChartLeft F).coeff r := by
  rw [MvPolynomial.reflectSecond, hF.coeff_affineChartLeft_linearChange,
    hF.coeff_affineChartLeft_eq_eval_one_zero]

/-- The determinant-minus-one law preserves the canonical discriminant. -/
lemma fixedDegreeDiscr_reflectSecond (hF : F.IsHomogeneous r) (hr : 2 ≤ r) :
    fixedDegreeDiscr (MvPolynomial.reflectSecond F) r = fixedDegreeDiscr F r :=
  hF.fixedDegreeDiscr_linearChange_of_det_eq_one_or_neg_one hr 1 0 0 (-1)
    (Or.inr (by ring))

end IsHomogeneous
end MvPolynomial

namespace StewartFoundation

/-- The integral wrapper uses the actual map into the complex coefficients. -/
lemma integerMahlerMeasure_neg (p : ℤ[X]) :
    integerMahlerMeasure (-p) = integerMahlerMeasure p := by
  simp only [integerMahlerMeasure, Polynomial.map_neg, Polynomial.mahlerMeasure_neg]

/-- Reflecting the variable commutes with the actual coefficient map. -/
lemma integerMahlerMeasure_comp_neg_X (p : ℤ[X]) :
    integerMahlerMeasure (p.comp (-X)) = integerMahlerMeasure p := by
  simp only [integerMahlerMeasure, Polynomial.map_comp, Polynomial.map_neg,
    Polynomial.map_X, Polynomial.mahlerMeasure_comp_neg_X]

/-- The supplied-degree sign has norm one, so the two actual charts have equal measure. -/
lemma integerMahlerMeasure_affineChartLeft_reflectSecond
    {G : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hG : G.IsHomogeneous r) :
    integerMahlerMeasure (MvPolynomial.affineChartLeft (MvPolynomial.reflectSecond G)) =
      integerMahlerMeasure (MvPolynomial.affineChartLeft G) := by
  rw [hG.affineChartLeft_reflectSecond]
  unfold integerMahlerMeasure
  rw [Polynomial.map_mul, Polynomial.map_C]
  have hnorm : ‖(Int.castRingHom ℂ) ((-1 : ℤ) ^ r)‖ = 1 := by simp
  rw [Polynomial.mahlerMeasure_C_mul_of_norm_eq_one _ hnorm,
    Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X,
    Polynomial.mahlerMeasure_comp_neg_X]

/-- Reflection has determinant minus one, so it gives exactly the same chart orbit. -/
lemma unimodularChartOrbit_reflectSecond (G : MvPolynomial (Fin 2) ℤ) :
    unimodularChartOrbit (MvPolynomial.reflectSecond G) = unimodularChartOrbit G :=
  unimodularChartOrbit_linearChange G 1 0 0 (-1) (Or.inr (by ring))

/-- Equal chart measures and equal orbits transport the minimum on the same coefficient fiber. -/
lemma mahler_minimum_reflectSecond {G : MvPolynomial (Fin 2) ℤ} {r : ℕ}
    (hG : G.IsHomogeneous r) {n : ℤ}
    (hmin : ∀ p ∈ unimodularChartOrbit G, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft G) ≤ integerMahlerMeasure p) :
    ∀ p ∈ unimodularChartOrbit (MvPolynomial.reflectSecond G), p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft (MvPolynomial.reflectSecond G)) ≤
        integerMahlerMeasure p := by
  rw [unimodularChartOrbit_reflectSecond, integerMahlerMeasure_affineChartLeft_reflectSecond hG]
  exact hmin

end StewartFoundation
