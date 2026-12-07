/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Complex Hadamard and Vandermonde bounds

Rows have their Euclidean norm, not the sup norm of the underlying function.
The statements allow empty matrices and linearly dependent rows.
-/

@[expose] public section

namespace StewartFoundation

/-- Complex Hadamard inequality, including dependent and empty row families. -/
lemma norm_det_le_prod_row_norm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ‖A.det‖ ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℂ (Fin k))‖ := by
  let E := EuclideanSpace ℂ (Fin k)
  let f : Fin k → E := fun i ↦ WithLp.toLp 2 (A i)
  let e := EuclideanSpace.basisFun (Fin k) ℂ
  have hdim : Module.finrank ℂ E = Fintype.card (Fin k) := by simp [E]
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  have hmat : e.toBasis.toMatrix f = A.transpose := by
    ext i j
    rfl
  have hdet : e.toBasis.det f = e.toBasis.det b * b.toBasis.det f := by
    have h := congrArg (fun g ↦ g f) (e.toBasis.det.eq_smul_basis_det b.toBasis)
    exact h
  have hnorm : ‖e.toBasis.det f‖ = ‖b.toBasis.det f‖ := by
    rw [hdet, norm_mul, e.det_to_matrix_orthonormalBasis b, one_mul]
  have hprod := InnerProductSpace.gramSchmidtOrthonormalBasis_det hdim f
  change ‖A.det‖ ≤ ∏ i, ‖f i‖
  rw [show A.det = e.toBasis.det f by rw [Module.Basis.det_apply, hmat, Matrix.det_transpose],
    hnorm, hprod, norm_prod]
  apply Finset.prod_le_prod₀
  · intro i hi
    positivity
  · intro i hi
    have h := norm_inner_le_norm (𝕜 := ℂ) (b i) (f i)
    simpa only [b.orthonormal.norm_eq_one i, one_mul] using h

/-- Entrywise row bounds control the Euclidean row norm. -/
lemma euclidean_row_norm_le {k : ℕ} (v : Fin k → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ j, ‖v j‖ ≤ B) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin k))‖ ≤ Real.sqrt (k : ℝ) * B := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hB)).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc
    ∑ j : Fin k, ‖v j‖ ^ 2 ≤ ∑ _j : Fin k, B ^ 2 :=
      Finset.sum_le_sum fun j hj ↦ (sq_le_sq₀ (norm_nonneg _) hB).mpr (hv j)
    _ = (k : ℝ) * B ^ 2 := by simp

/-- A Vandermonde row has a uniform entry bound from the root's maximum height. -/
lemma norm_vandermonde_row_le {k : ℕ} (a : Fin k → ℂ) (i : Fin k) :
    ‖(WithLp.toLp 2 (Matrix.vandermonde a i) : EuclideanSpace ℂ (Fin k))‖ ≤
      Real.sqrt (k : ℝ) * (max 1 ‖a i‖) ^ (k - 1) := by
  apply euclidean_row_norm_le _ (by positivity)
  intro j
  simp only [Matrix.vandermonde_apply, norm_pow]
  calc
    ‖a i‖ ^ j.val ≤ (max 1 ‖a i‖) ^ j.val :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    _ ≤ (max 1 ‖a i‖) ^ (k - 1) :=
      pow_le_pow_right₀ (le_max_left _ _) (by omega)

/-- The complex Vandermonde determinant bound, with exact degree and height weights. -/
lemma norm_det_vandermonde_le {k : ℕ} (a : Fin k → ℂ) :
    ‖(Matrix.vandermonde a).det‖ ≤
      Real.sqrt (k : ℝ) ^ k * (∏ i, max 1 ‖a i‖) ^ (k - 1) := by
  calc
    ‖(Matrix.vandermonde a).det‖ ≤
        ∏ i, ‖(WithLp.toLp 2 (Matrix.vandermonde a i) : EuclideanSpace ℂ (Fin k))‖ :=
      norm_det_le_prod_row_norm _
    _ ≤ ∏ i, Real.sqrt (k : ℝ) * (max 1 ‖a i‖) ^ (k - 1) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i hi ↦ norm_vandermonde_row_le a i)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow]; simp

end StewartFoundation
