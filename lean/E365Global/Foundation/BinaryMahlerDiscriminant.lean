/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.ComplexMahlerDiscriminant
import E365Global.Foundation.MahlerDiscriminantRoots
import E365Global.Foundation.BinaryRootDistance

/-!
# Mahler bounds for the canonical binary discriminant

The supplied degree is retained in both charts. One affine degree loss is
absorbed using the square of the leading coefficient. Two degree losses give
zero discriminant. No nonzero-discriminant or lower bound of one on Mahler
measure is assumed. Each chart uses its own Mahler measure.
-/

open Polynomial

namespace Polynomial

private lemma degree_pow_le_degree_pow {m r : ℕ} (hr : 1 ≤ r) (hmr : m ≤ r) :
    (m : ℝ) ^ m ≤ (r : ℝ) ^ r := by
  exact (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmr) m).trans
    (pow_le_pow_right₀ (by exact_mod_cast hr) hmr)

/-- Retain the supplied-degree Mahler bound, including either kind of degree loss. -/
theorem norm_fixedDegreeDiscr_le_mahlerMeasure (p : ℂ[X]) {r : ℕ}
    (hr : 3 ≤ r) (hp : p.natDegree ≤ r) :
    ‖fixedDegreeDiscr p r‖ ≤ (r : ℝ) ^ r * p.mahlerMeasure ^ (2 * (r - 1)) := by
  by_cases hfull : p.natDegree = r
  · rw [fixedDegreeDiscr_eq_discr hfull]
    simpa only [hfull] using StewartFoundation.norm_discr_le_mahlerMeasure p (by omega)
  · by_cases hdrop : p.natDegree = r - 1
    · rw [fixedDegreeDiscr_of_natDegree_eq_pred (by omega) hdrop, norm_mul, norm_pow]
      have hcore := StewartFoundation.norm_discr_le_mahlerMeasure p (by omega)
      have hcoef := degree_pow_le_degree_pow (by omega : 1 ≤ r) hp
      have hexp : 2 * (p.natDegree - 1) = 2 * (r - 2) := by omega
      have hbound : ‖p.discr‖ ≤ (r : ℝ) ^ r * p.mahlerMeasure ^ (2 * (r - 2)) := by
        exact hcore.trans (by
          rw [hexp]
          exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg p.mahlerMeasure_nonneg _))
      have hlc : ‖p.leadingCoeff‖ ^ 2 ≤ p.mahlerMeasure ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (leadingCoeff_le_mahlerMeasure p) _
      calc
        ‖p.leadingCoeff‖ ^ 2 * ‖p.discr‖ ≤
            p.mahlerMeasure ^ 2 * ((r : ℝ) ^ r * p.mahlerMeasure ^ (2 * (r - 2))) :=
          mul_le_mul hlc hbound (norm_nonneg _) (pow_nonneg p.mahlerMeasure_nonneg _)
        _ = _ := by
          rw [mul_left_comm (p.mahlerMeasure ^ 2), ← pow_add]
          congr 2
          omega
    · rw [fixedDegreeDiscr_eq_zero_of_natDegree_lt (by omega) (by omega), norm_zero]
      exact mul_nonneg (by positivity) (pow_nonneg p.mahlerMeasure_nonneg _)

/-- The source lower bound follows by the positive supplied-degree root operation. -/
theorem fixedDegreeDiscr_rpow_le_mahlerMeasure (p : ℂ[X]) {r : ℕ}
    (hr : 3 ≤ r) (hp : p.natDegree ≤ r) :
    (‖fixedDegreeDiscr p r‖ / (r : ℝ) ^ r) ^
        (((2 * (r - 1) : ℕ) : ℝ)⁻¹) ≤ p.mahlerMeasure := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  exact StewartFoundation.rpow_div_inv_nat_le_of_le_mul_pow
    (norm_nonneg _) (pow_pos hrr _) p.mahlerMeasure_nonneg (by omega)
    (p.norm_fixedDegreeDiscr_le_mahlerMeasure hr hp)

end Polynomial

namespace MvPolynomial.IsHomogeneous

section Complex

variable {F : MvPolynomial (Fin 2) ℂ} {r : ℕ}

/-- The canonical discriminant is bounded using the left chart's own Mahler measure. -/
theorem norm_fixedDegreeDiscr_le_mahlerMeasure_left (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) :
    ‖MvPolynomial.fixedDegreeDiscr F r‖ ≤
      (r : ℝ) ^ r * (affineChartLeft F).mahlerMeasure ^ (2 * (r - 1)) :=
  (affineChartLeft F).norm_fixedDegreeDiscr_le_mahlerMeasure hr hF.natDegree_affineChartLeft_le

/-- The canonical chart law gives the corresponding right-chart upper bound. -/
theorem norm_fixedDegreeDiscr_le_mahlerMeasure_right (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) :
    ‖MvPolynomial.fixedDegreeDiscr F r‖ ≤
      (r : ℝ) ^ r * (affineChartRight F).mahlerMeasure ^ (2 * (r - 1)) := by
  rw [hF.fixedDegreeDiscr_eq_rightChart (by omega)]
  exact (affineChartRight F).norm_fixedDegreeDiscr_le_mahlerMeasure hr
    hF.natDegree_affineChartRight_le

/-- Stewart's exact real-power lower bound on the left chart, also when the norm is zero. -/
theorem fixedDegreeDiscr_rpow_le_mahlerMeasure_left (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) :
    (‖MvPolynomial.fixedDegreeDiscr F r‖ / (r : ℝ) ^ r) ^
        (((2 * (r - 1) : ℕ) : ℝ)⁻¹) ≤ (affineChartLeft F).mahlerMeasure :=
  (affineChartLeft F).fixedDegreeDiscr_rpow_le_mahlerMeasure hr hF.natDegree_affineChartLeft_le

/-- The right chart has the same discriminant, but retains its own Mahler measure. -/
theorem fixedDegreeDiscr_rpow_le_mahlerMeasure_right (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) :
    (‖MvPolynomial.fixedDegreeDiscr F r‖ / (r : ℝ) ^ r) ^
        (((2 * (r - 1) : ℕ) : ℝ)⁻¹) ≤ (affineChartRight F).mahlerMeasure := by
  rw [hF.fixedDegreeDiscr_eq_rightChart (by omega)]
  exact (affineChartRight F).fixedDegreeDiscr_rpow_le_mahlerMeasure hr
    hF.natDegree_affineChartRight_le

end Complex

section Integer

variable {F : MvPolynomial (Fin 2) ℤ} {r : ℕ}

/-- Casting the left chart gives the integral-coefficient upper bound exactly. -/
theorem norm_fixedDegreeDiscr_le_mahlerMeasure_left_int (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) :
    ‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖ ≤
      (r : ℝ) ^ r * ((affineChartLeft F).map (Int.castRingHom ℂ)).mahlerMeasure ^
        (2 * (r - 1)) := by
  simpa only [affineChartLeft_map, fixedDegreeDiscr_map, Int.coe_castRingHom] using
    (hF.map (Int.castRingHom ℂ)).norm_fixedDegreeDiscr_le_mahlerMeasure_left hr

/-- The integral right-chart upper bound uses the right chart after complex casting. -/
theorem norm_fixedDegreeDiscr_le_mahlerMeasure_right_int (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) :
    ‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖ ≤
      (r : ℝ) ^ r * ((affineChartRight F).map (Int.castRingHom ℂ)).mahlerMeasure ^
        (2 * (r - 1)) := by
  simpa only [affineChartRight_map, fixedDegreeDiscr_map, Int.coe_castRingHom] using
    (hF.map (Int.castRingHom ℂ)).norm_fixedDegreeDiscr_le_mahlerMeasure_right hr

/-- The source lower bound for the integral left chart includes zero discriminant. -/
theorem fixedDegreeDiscr_rpow_le_mahlerMeasure_left_int (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) :
    (‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖ / (r : ℝ) ^ r) ^
        (((2 * (r - 1) : ℕ) : ℝ)⁻¹) ≤
      ((affineChartLeft F).map (Int.castRingHom ℂ)).mahlerMeasure := by
  simpa only [affineChartLeft_map, fixedDegreeDiscr_map, Int.coe_castRingHom] using
    (hF.map (Int.castRingHom ℂ)).fixedDegreeDiscr_rpow_le_mahlerMeasure_left hr

/-- The source lower bound for the integral right chart retains its own Mahler measure. -/
theorem fixedDegreeDiscr_rpow_le_mahlerMeasure_right_int (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) :
    (‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖ / (r : ℝ) ^ r) ^
        (((2 * (r - 1) : ℕ) : ℝ)⁻¹) ≤
      ((affineChartRight F).map (Int.castRingHom ℂ)).mahlerMeasure := by
  simpa only [affineChartRight_map, fixedDegreeDiscr_map, Int.coe_castRingHom] using
    (hF.map (Int.castRingHom ℂ)).fixedDegreeDiscr_rpow_le_mahlerMeasure_right hr

end Integer

end MvPolynomial.IsHomogeneous
