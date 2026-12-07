/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Affine charts of homogeneous bivariate polynomials

The two charts are `F(X, 1)` and `F(1, X)`. Reflection uses the specified
homogeneous degree, which may exceed the degree of either affine polynomial.
Reconstruction from the second chart includes a swap of the coordinate indices.
-/

@[expose] public section

open Polynomial

namespace Polynomial

variable {R : Type*} [CommSemiring R]

/-- Dehomogenizing on the other chart reflects coefficients at the fixed target degree. -/
lemma aeval_homogenize_one_X (p : R[X]) {n : ℕ} (hn : p.natDegree ≤ n) :
    MvPolynomial.aeval ![1, (X : R[X])] (p.homogenize n) = p.reflect n := by
  apply Polynomial.induction_with_natDegree_le
    (fun p ↦ MvPolynomial.aeval ![1, (X : R[X])] (p.homogenize n) = p.reflect n) n
  · simp
  · intro k c _ hk
    rw [homogenize_C_mul, homogenize_X_pow hk]
    simp [revAt_le hk]
  · intros
    simp_all
  · exact hn

/-- Reflecting at the target degree swaps the two coordinates of a homogenization.
Terms above the target degree are truncated on both sides. -/
lemma homogenize_reflect (p : R[X]) (n : ℕ) :
    (p.reflect n).homogenize n =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize n) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial k c =>
    simp only [← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow]
    rcases le_or_gt k n with hk | hk
    · rw [revAt_le hk]
      simp only [homogenize_C_mul, homogenize_X_pow hk,
        homogenize_X_pow (Nat.sub_le n k), Nat.sub_sub_self hk,
        map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · rw [revAt_eq_self_of_lt hk]
      simp only [C_mul_X_pow_eq_monomial, homogenize_monomial_of_lt hk, map_zero]

end Polynomial

namespace MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- The affine chart obtained by setting the second coordinate to one. -/
noncomputable def affineChartLeft (F : MvPolynomial (Fin 2) R) : R[X] :=
  MvPolynomial.aeval ![(Polynomial.X : R[X]), 1] F

/-- The affine chart obtained by setting the first coordinate to one. -/
noncomputable def affineChartRight (F : MvPolynomial (Fin 2) R) : R[X] :=
  MvPolynomial.aeval ![1, (Polynomial.X : R[X])] F

@[simp]
lemma affineChartLeft_rename_swap (F : MvPolynomial (Fin 2) R) :
    affineChartLeft (rename (Equiv.swap (0 : Fin 2) 1) F) = affineChartRight F := by
  unfold affineChartLeft affineChartRight
  rw [MvPolynomial.aeval_rename]
  have hs : ![(Polynomial.X : R[X]), 1] ∘ (Equiv.swap (0 : Fin 2) 1) =
      ![1, (Polynomial.X : R[X])] := by
    funext i
    fin_cases i <;> simp
  rw [hs]

@[simp]
lemma affineChartRight_rename_swap (F : MvPolynomial (Fin 2) R) :
    affineChartRight (rename (Equiv.swap (0 : Fin 2) 1) F) = affineChartLeft F := by
  unfold affineChartLeft affineChartRight
  rw [MvPolynomial.aeval_rename]
  have hs : ![1, (Polynomial.X : R[X])] ∘ (Equiv.swap (0 : Fin 2) 1) =
      ![(Polynomial.X : R[X]), 1] := by
    funext i
    fin_cases i <;> simp
  rw [hs]

namespace IsHomogeneous

variable {F : MvPolynomial (Fin 2) R} {n : ℕ}

/-- An affine chart of a homogeneous form cannot exceed its specified degree. -/
lemma natDegree_affineChartLeft_le (hF : F.IsHomogeneous n) :
    (affineChartLeft F).natDegree ≤ n := by
  simpa only [affineChartLeft, mul_one] using
    MvPolynomial.aeval_natDegree_le (m := n) (n := 1) F hF.totalDegree_le
      ![(Polynomial.X : R[X]), 1] (fun i ↦ by
        fin_cases i
        · exact Polynomial.natDegree_X_le
        · simp)

/-- The degree bound also holds for the chart on the other coordinate axis. -/
lemma natDegree_affineChartRight_le (hF : F.IsHomogeneous n) :
    (affineChartRight F).natDegree ≤ n := by
  simpa only [affineChartRight, mul_one] using
    MvPolynomial.aeval_natDegree_le (m := n) (n := 1) F hF.totalDegree_le
      ![1, (Polynomial.X : R[X])] (fun i ↦ by
        fin_cases i
        · simp
        · exact Polynomial.natDegree_X_le)

/-- Homogenizing the left chart at the specified degree recovers the original form. -/
lemma homogenize_affineChartLeft (hF : F.IsHomogeneous n) :
    (affineChartLeft F).homogenize n = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

/-- Homogenizing the right chart recovers the form with its coordinates interchanged. -/
lemma homogenize_affineChartRight (hF : F.IsHomogeneous n) :
    (affineChartRight F).homogenize n = rename (Equiv.swap (0 : Fin 2) 1) F := by
  simpa only [affineChartLeft_rename_swap] using
    (hF.rename_isHomogeneous (f := Equiv.swap (0 : Fin 2) 1)).homogenize_affineChartLeft

/-- A second coordinate swap reconstructs the original form from its right chart. -/
lemma rename_swap_homogenize_affineChartRight (hF : F.IsHomogeneous n) :
    rename (Equiv.swap (0 : Fin 2) 1) ((affineChartRight F).homogenize n) = F := by
  rw [hF.homogenize_affineChartRight, MvPolynomial.rename_rename]
  have hs : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    exact Equiv.swap_apply_self _ _ _
  rw [hs, MvPolynomial.rename_id_apply]

/-- The right chart is the fixed-degree reflection of the left chart. -/
lemma affineChartRight_eq_reflect (hF : F.IsHomogeneous n) :
    affineChartRight F = (affineChartLeft F).reflect n := by
  calc
    affineChartRight F = affineChartRight ((affineChartLeft F).homogenize n) :=
      congrArg affineChartRight hF.homogenize_affineChartLeft.symm
    _ = (affineChartLeft F).reflect n :=
      Polynomial.aeval_homogenize_one_X _ hF.natDegree_affineChartLeft_le

/-- Ordinary reversal is available only after identifying the affine degree with `n`. -/
lemma affineChartRight_eq_reverse (hF : F.IsHomogeneous n)
    (hdeg : (affineChartLeft F).natDegree = n) :
    affineChartRight F = (affineChartLeft F).reverse := by
  rw [hF.affineChartRight_eq_reflect, Polynomial.reverse, hdeg]

end IsHomogeneous

section Semifield

variable {K : Type*} [Semifield K] {F : MvPolynomial (Fin 2) K} {n : ℕ}

/-- Evaluate on the left affine chart when the second coordinate is nonzero. -/
lemma IsHomogeneous.eval_affineChartLeft (hF : F.IsHomogeneous n)
    (z : Fin 2 → K) (hz : z 1 ≠ 0) :
    MvPolynomial.eval z F = (affineChartLeft F).eval (z 0 / z 1) * z 1 ^ n := by
  conv_lhs => rw [← hF.homogenize_affineChartLeft]
  exact Polynomial.eval_homogenize hF.natDegree_affineChartLeft_le z hz

/-- Evaluate on the right affine chart when the first coordinate is nonzero. -/
lemma IsHomogeneous.eval_affineChartRight (hF : F.IsHomogeneous n)
    (z : Fin 2 → K) (hz : z 0 ≠ 0) :
    MvPolynomial.eval z F = (affineChartRight F).eval (z 1 / z 0) * z 0 ^ n := by
  let s := Equiv.swap (0 : Fin 2) 1
  have hcomp : (z ∘ s) ∘ s = z := by
    funext i
    simp [s, Function.comp_def]
  calc
    MvPolynomial.eval z F = MvPolynomial.eval (z ∘ s) ((affineChartRight F).homogenize n) := by
      rw [hF.homogenize_affineChartRight, MvPolynomial.eval_rename]
      exact congrArg (fun g ↦ MvPolynomial.eval g F) hcomp.symm
    _ = (affineChartRight F).eval ((z ∘ s) 0 / (z ∘ s) 1) * ((z ∘ s) 1) ^ n :=
      Polynomial.eval_homogenize hF.natDegree_affineChartRight_le (z ∘ s) (by simpa [s] using hz)
    _ = (affineChartRight F).eval (z 1 / z 0) * z 0 ^ n := by simp [s]

end Semifield

end MvPolynomial
