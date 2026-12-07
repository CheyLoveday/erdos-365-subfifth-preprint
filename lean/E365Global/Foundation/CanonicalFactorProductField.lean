/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.FixedDegreeDiscriminantResultant
import E365Global.Foundation.SplitDiscriminant
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The canonical factor-product identity in a full-degree field chart

This is a temporary field lemma. Each first factor coefficient is nonzero.
The arbitrary-ring theorem must discharge that assumption by specialization.
-/

namespace StewartFoundation

open Polynomial

variable {K : Type*} [Field K] {n : ℕ}

private noncomputable def factorPolynomial (p : K × K) : K[X] := C p.1 * X + C p.2

private def factorRoot (p : K × K) : K := -(p.1⁻¹ * p.2)

private lemma factorPolynomial_eval_root (p : K × K) (hp : p.1 ≠ 0) :
    (factorPolynomial p).eval (factorRoot p) = 0 := by
  simp [factorPolynomial, factorRoot, mul_neg, hp]

private lemma factorPolynomial_eval_wedge (p q : K × K) (hp : p.1 ≠ 0) :
    p.1 * (factorPolynomial q).eval (factorRoot p) = pairWedge p q := by
  simp only [factorPolynomial, factorRoot, eval_add, eval_mul, eval_C, eval_X,
    pairWedge]
  field_simp
  ring

private lemma resultant_factorPolynomial (p : K × K) (hp : p.1 ≠ 0)
    (g : K[X]) (m : ℕ) (hg : g.natDegree ≤ m) :
    (factorPolynomial p).resultant g 1 m =
      p.1 ^ m * g.eval (factorRoot p) := by
  have hfactor : factorPolynomial p = C p.1 * (X + C (p.1⁻¹ * p.2)) := by
    rw [mul_add, ← C.map_mul]
    simp [factorPolynomial, hp]
  rw [hfactor, resultant_C_mul_left, resultant_X_add_C_left _ _ _ hg]
  rfl

private lemma eval_derivative_prod_factorPolynomial (l : Fin n → K × K)
    (hl : ∀ i, (l i).1 ≠ 0) (i : Fin n) :
    (∏ j, factorPolynomial (l j)).derivative.eval (factorRoot (l i)) =
      (l i).1 * ∏ j ∈ Finset.univ.erase i,
        (factorPolynomial (l j)).eval (factorRoot (l i)) := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i]
  · simp only [eval_mul, eval_prod, factorPolynomial, derivative_add, derivative_mul,
      derivative_C, derivative_X, zero_mul, mul_one, zero_add, add_zero, eval_C]
    ring
  · intro j hj hji
    have hz : (∏ k ∈ Finset.univ.erase j,
        (factorPolynomial (l k)).eval (factorRoot (l i))) = 0 := by
      apply Finset.prod_eq_zero (i := i)
      · simp [Ne.symm hji]
      · exact factorPolynomial_eval_root (l i) (hl i)
    simp [eval_prod, hz]
  · simp

private lemma resultant_factorPolynomial_derivative (l : Fin n → K × K)
    (hl : ∀ i, (l i).1 ≠ 0) (i : Fin n)
    (hg : (∏ j, factorPolynomial (l j)).derivative.natDegree ≤ n - 1) :
    (factorPolynomial (l i)).resultant (∏ j, factorPolynomial (l j)).derivative
        1 (n - 1) =
      (l i).1 * ∏ j ∈ Finset.univ.erase i, pairWedge (l i) (l j) := by
  classical
  rw [resultant_factorPolynomial (l i) (hl i) _ _ hg,
    eval_derivative_prod_factorPolynomial l hl i]
  have hcard : (Finset.univ.erase i : Finset (Fin n)).card = n - 1 := by simp
  rw [mul_left_comm, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact factorPolynomial_eval_wedge (l i) (l j) (hl i)

/-- In a field chart with no infinity factor, the fixed-degree determinant equals the
ordered wedge product. Repeated factors and characteristic loss are permitted. -/
theorem fixedDegreeDiscr_prod_linear_of_nonzero (hn : 2 ≤ n) (l : Fin n → K × K)
    (hl : ∀ i, (l i).1 ≠ 0) :
    Polynomial.fixedDegreeDiscr (∏ i, (C (l i).1 * X + C (l i).2)) n =
      splitDiscr l := by
  classical
  let f : K[X] := ∏ i, factorPolynomial (l i)
  have hdeg : f.natDegree = n := by
    dsimp only [f]
    rw [natDegree_prod]
    · simp [factorPolynomial, natDegree_linear (hl _)]
    · intro i hi hz
      have hd := natDegree_linear (b := (l i).2) (hl i)
      change (factorPolynomial (l i)).natDegree = 1 at hd
      rw [hz, natDegree_zero] at hd
      omega
  have hlc : f.leadingCoeff = ∏ i, (l i).1 := by
    simp [f, leadingCoeff_prod, factorPolynomial, leadingCoeff_linear (hl _)]
  have hprod : (∏ i, (l i).1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simpa using hl)
  have hderiv : f.derivative.natDegree ≤ n - 1 := by
    simpa [hdeg] using natDegree_derivative_le f
  have hres : f.resultant f.derivative n (n - 1) =
      (∏ i, (l i).1) *
        ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
          pairWedge (l ij.1) (l ij.2) := by
    have h := resultant_prod_left Finset.univ (fun i ↦ factorPolynomial (l i))
      f.derivative (n - 1) (by simpa [factorPolynomial, leadingCoeff_linear (hl _)] using hprod)
      hderiv
    change f.resultant f.derivative f.natDegree (n - 1) =
      ∏ i, (factorPolynomial (l i)).resultant f.derivative
        (factorPolynomial (l i)).natDegree (n - 1) at h
    rw [hdeg] at h
    have hlinear (i : Fin n) : (factorPolynomial (l i)).natDegree = 1 :=
      natDegree_linear (hl i)
    simp only [hlinear] at h
    rw [h]
    change (∏ i, (factorPolynomial (l i)).resultant
      (∏ j, factorPolynomial (l j)).derivative 1 (n - 1)) = _
    simp_rw [resultant_factorPolynomial_derivative l hl _ hderiv]
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (Finset.prod_finset_product (Finset.univ : Finset (Fin n)).offDiag
      Finset.univ (fun i ↦ Finset.univ.erase i)
      (by intro p; simp [eq_comm])
      (f := fun ij ↦ pairWedge (l ij.1) (l ij.2))).symm
  have hrelation := resultant_deriv_fixedDegree f (n := n) (by omega)
  have hcoeff : f.coeff n = f.leadingCoeff := by rw [← hdeg, coeff_natDegree]
  rw [hcoeff, hlc, hres] at hrelation
  have hcancel :
      (∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag,
        pairWedge (l ij.1) (l ij.2)) =
      (-1 : K) ^ (n * (n - 1) / 2) * Polynomial.fixedDegreeDiscr f n := by
    apply mul_left_cancel₀ hprod
    convert hrelation using 1
    ring
  have hsign : ((-1 : K) ^ (n * (n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    simp
  change Polynomial.fixedDegreeDiscr f n = splitDiscr l
  rw [splitDiscr, hcancel, ← mul_assoc, ← pow_two, hsign, one_mul]

end StewartFoundation
