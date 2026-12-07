/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

/-!
# Wedge discriminants for supplied linear-factor presentations

These definitions and laws concern a specified list of linear factors. Equality with a
canonical fixed-degree Sylvester discriminant is a separate theorem, not established here.
-/

@[expose] public section

open scoped Polynomial

namespace StewartFoundation

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The alternating bracket of two linear-factor coefficient rows. -/
def pairWedge (p q : R × R) : R := p.1 * q.2 - q.1 * p.2

/-- Coefficient-row transformation induced by substituting `(aX+bY,cX+dY)`. -/
def transformFactor (a b c d : R) (p : R × R) : R × R :=
  (p.1 * a + p.2 * c, p.1 * b + p.2 * d)

/-- A discriminant expression for a supplied factor presentation, with square-product sign.
It is not identified here with a canonical discriminant of the resulting polynomial. -/
def splitDiscr (l : Fin n → R × R) : R :=
  (-1) ^ (n * (n - 1) / 2) *
    ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, pairWedge (l ij.1) (l ij.2)

/-- The homogeneous polynomial specified by a supplied list of linear factors. -/
noncomputable def splitForm (l : Fin n → R × R) : MvPolynomial (Fin 2) R :=
  ∏ i : Fin n, (MvPolynomial.C (l i).1 * MvPolynomial.X 0 +
    MvPolynomial.C (l i).2 * MvPolynomial.X 1)

/-- A supplied product of `n` linear factors is homogeneous of degree `n`, including zero. -/
lemma splitForm_isHomogeneous (l : Fin n → R × R) : (splitForm l).IsHomogeneous n := by
  simpa [splitForm] using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n ↦ MvPolynomial.C (l i).1 * MvPolynomial.X 0 +
      MvPolynomial.C (l i).2 * MvPolynomial.X 1) (fun _ ↦ 1)
    (fun i _ ↦ (MvPolynomial.isHomogeneous_C_mul_X (l i).1 0).add
      (MvPolynomial.isHomogeneous_C_mul_X (l i).2 1))

/-- Transforming both coefficient rows multiplies their wedge by the determinant. -/
lemma pairWedge_transformFactor (a b c d : R) (p q : R × R) :
    pairWedge (transformFactor a b c d p) (transformFactor a b c d q) =
      (a * d - b * c) * pairWedge p q := by
  simp only [pairWedge, transformFactor]
  ring

/-- A factor presentation has the expected determinant weight for every coordinate matrix. -/
lemma splitDiscr_transformFactor (a b c d : R) (l : Fin n → R × R) :
    splitDiscr (fun i ↦ transformFactor a b c d (l i)) =
      (a * d - b * c) ^ (n * (n - 1)) * splitDiscr l := by
  have hcard : (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
    simp [Nat.mul_sub_left_distrib]
  simp only [splitDiscr, pairWedge_transformFactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, mul_left_comm]

/-- Matrix notation for the determinant-weight law on a supplied factor presentation. -/
lemma splitDiscr_matrix (A : Matrix (Fin 2) (Fin 2) R) (l : Fin n → R × R) :
    splitDiscr (fun i ↦ transformFactor (A 0 0) (A 0 1) (A 1 0) (A 1 1) (l i)) =
      A.det ^ (n * (n - 1)) * splitDiscr l := by
  simpa only [Matrix.det_fin_two] using
    splitDiscr_transformFactor (A 0 0) (A 0 1) (A 1 0) (A 1 1) l

/-- Exchanging the two coordinates preserves the supplied-presentation expression. -/
lemma splitDiscr_swap (l : Fin n → R × R) :
    splitDiscr (fun i ↦ ((l i).2, (l i).1)) = splitDiscr l := by
  have he : (-1 : R) ^ (n * (n - 1)) = 1 := (Nat.even_mul_pred_self n).neg_one_pow
  simpa [transformFactor, he] using splitDiscr_transformFactor (0 : R) 1 1 0 l

/-- Scaling every coefficient row by `t` scales the entire form by `t^n`, and its supplied
discriminant expression by `t^(2*n*(n-1))`. -/
lemma splitDiscr_scale_factors (t : R) (l : Fin n → R × R) :
    splitDiscr (fun i ↦ (t * (l i).1, t * (l i).2)) =
      t ^ (2 * (n * (n - 1))) * splitDiscr l := by
  simpa [transformFactor, mul_comm, ← pow_two, ← pow_mul] using
    splitDiscr_transformFactor t 0 0 t l

/-- Two identical factors make the supplied-presentation discriminant expression vanish. -/
lemma splitDiscr_eq_zero_of_eq (l : Fin n → R × R) {i j : Fin n}
    (hij : i ≠ j) (h : l i = l j) : splitDiscr l = 0 := by
  have hz : (∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
      pairWedge (l ij.1) (l ij.2)) = 0 :=
    Finset.prod_eq_zero (i := (i, j)) (by simp [hij]) (by simp [pairWedge, h])
  simp [splitDiscr, hz]

/-- The first affine chart of the supplied homogeneous factor product. -/
lemma splitForm_chart_X_one (l : Fin n → R × R) :
    MvPolynomial.aeval ![(Polynomial.X : R[X]), 1] (splitForm l) =
      ∏ i : Fin n, (Polynomial.C (l i).1 * Polynomial.X + Polynomial.C (l i).2) := by
  simp [splitForm]

/-- The opposite affine chart of the supplied homogeneous factor product. -/
lemma splitForm_chart_one_X (l : Fin n → R × R) :
    MvPolynomial.aeval ![1, (Polynomial.X : R[X])] (splitForm l) =
      ∏ i : Fin n, (Polynomial.C (l i).1 + Polynomial.C (l i).2 * Polynomial.X) := by
  simp [splitForm]

/-- Linear coordinate substitution acts on the supplied factor coefficient rows. -/
lemma splitForm_transformFactor (a b c d : R) (l : Fin n → R × R) :
    MvPolynomial.aeval
      ![MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1,
        MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1]
      (splitForm l) = splitForm (fun i ↦ transformFactor a b c d (l i)) := by
  simp only [splitForm, map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    transformFactor, MvPolynomial.algebraMap_eq]
  ring

end StewartFoundation
