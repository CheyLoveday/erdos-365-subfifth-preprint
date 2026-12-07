/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.ComplexRootDistance
import E365Global.Foundation.MahlerDiscriminantRoots

/-!
# Mahler measure bounds the complex discriminant

Keep the canonical discriminant and the existing Mahler measure.
The scalar may vanish, and roots may repeat.
No step assumes that complex Mahler measure is at least one.
-/

namespace StewartFoundation

open Polynomial

/-- The square-root discriminant bound for a supplied scalar root factorization. -/
lemma sqrt_norm_fixedDegreeDiscr_C_mul_prod_X_sub_C_le {n : ℕ} (hn : 2 ≤ n)
    (c : ℂ) (a : Fin n → ℂ) :
    Real.sqrt ‖Polynomial.fixedDegreeDiscr (C c * ∏ i, (X - C (a i))) n‖ ≤
      Real.sqrt (n : ℝ) ^ n * (C c * ∏ i, (X - C (a i))).mahlerMeasure ^ (n - 1) := by
  have hD :
      Real.sqrt ‖Polynomial.fixedDegreeDiscr (C c * ∏ i, (X - C (a i))) n‖ =
        ‖c‖ ^ (n - 1) * ‖(Matrix.vandermonde a).det‖ := by
    rw [norm_fixedDegreeDiscr_C_mul_prod_X_sub_C hn,
      show 2 * (n - 1) = (n - 1) * 2 by omega,
      pow_mul, ← mul_pow, Real.sqrt_sq (by positivity)]
  rw [hD, mahlerMeasure_C_mul_prod_X_sub_C]
  calc
    _ ≤ ‖c‖ ^ (n - 1) *
          (Real.sqrt (n : ℝ) ^ n * (∏ i, max 1 ‖a i‖) ^ (n - 1)) :=
      mul_le_mul_of_nonneg_left (norm_det_vandermonde_le a) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Squaring gives the natural-power discriminant bound, without a nonzero premise. -/
lemma norm_fixedDegreeDiscr_C_mul_prod_X_sub_C_le {n : ℕ} (hn : 2 ≤ n)
    (c : ℂ) (a : Fin n → ℂ) :
    ‖Polynomial.fixedDegreeDiscr (C c * ∏ i, (X - C (a i))) n‖ ≤
      (n : ℝ) ^ n * (C c * ∏ i, (X - C (a i))).mahlerMeasure ^ (2 * (n - 1)) := by
  have h := sqrt_norm_fixedDegreeDiscr_C_mul_prod_X_sub_C_le hn c a
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hsqrt : (Real.sqrt (n : ℝ) ^ n) ^ 2 = (n : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [Real.sq_sqrt (norm_nonneg _), mul_pow, hsqrt, ← pow_mul,
    Nat.mul_comm (n - 1) 2] at hsq
  exact hsq

/-- At the actual degree, the canonical square-root bound uses the ordinary discriminant. -/
lemma sqrt_norm_discr_le_mahlerMeasure (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    Real.sqrt ‖p.discr‖ ≤
      Real.sqrt (p.natDegree : ℝ) ^ p.natDegree * p.mahlerMeasure ^ (p.natDegree - 1) := by
  obtain ⟨a, ha, _⟩ := exists_root_factorization (p := p) rfl
  have h := sqrt_norm_fixedDegreeDiscr_C_mul_prod_X_sub_C_le hn p.leadingCoeff a
  rw [← ha, Polynomial.fixedDegreeDiscr_eq_discr rfl] at h
  exact h

/-- Mahler's natural-power discriminant inequality at the actual complex degree. -/
lemma norm_discr_le_mahlerMeasure (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    ‖p.discr‖ ≤
      (p.natDegree : ℝ) ^ p.natDegree * p.mahlerMeasure ^ (2 * (p.natDegree - 1)) := by
  obtain ⟨a, ha, _⟩ := exists_root_factorization (p := p) rfl
  have h := norm_fixedDegreeDiscr_C_mul_prod_X_sub_C_le hn p.leadingCoeff a
  rw [← ha, Polynomial.fixedDegreeDiscr_eq_discr rfl] at h
  exact h

/-- Stewart's exact reciprocal-root lower bound, including zero discriminants. -/
lemma discr_rpow_le_mahlerMeasure (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (‖p.discr‖ / (p.natDegree : ℝ) ^ p.natDegree) ^
        (((2 * (p.natDegree - 1) : ℕ) : ℝ)⁻¹) ≤ p.mahlerMeasure := by
  apply rpow_div_inv_nat_le_of_le_mul_pow (norm_nonneg _) (by positivity)
    p.mahlerMeasure_nonneg (by omega)
  exact norm_discr_le_mahlerMeasure p hn

end StewartFoundation
