/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.CanonicalFactorProduct
import E365Global.Foundation.VandermondeNorm
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Exact complex root distance

Keep the canonical determinant definition.
Choose a genuine nearest root from the finite root multiset.
Only divide after proving the discriminant is nonzero.
-/

namespace StewartFoundation

open Polynomial

/-- Stewart's exact coefficient, using natural powers and the nonnegative square root. -/
noncomputable def rootDistanceConstant (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n - 1) * (Real.sqrt (n : ℝ)) ^ (n - 1)

/-- The square-root formulation has the printed real-power exponent `(n-1)/2`. -/
lemma rootDistanceConstant_eq_rpow (n : ℕ) :
    rootDistanceConstant n =
      (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((n - 1 : ℕ) / (2 : ℝ)) := by
  unfold rootDistanceConstant
  rw [Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((n : ℝ) ^ (1 / (2 : ℝ))) (n - 1),
    ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-- Every unordered root pair contributes twice to the ordered norm product. -/
lemma prod_offDiag_norm_sub_eq_vandermonde_sq {n : ℕ} (a : Fin n → ℂ) :
    (∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖a ij.1 - a ij.2‖) =
      ‖(Matrix.vandermonde a).det‖ ^ 2 := by
  classical
  let S := (Finset.univ : Finset (Fin n)).offDiag
  let f : Fin n × Fin n → ℝ := fun ij ↦ ‖a ij.1 - a ij.2‖
  have hswap :
      (∏ ij ∈ S with ¬ij.1 < ij.2, f ij) =
        ∏ ij ∈ S with ij.1 < ij.2, f ij := by
    apply Finset.prod_nbij Prod.swap
    · intro ij hij
      simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hij ⊢
      exact ⟨Ne.symm hij.1, lt_of_le_of_ne (le_of_not_gt hij.2) (Ne.symm hij.1)⟩
    · exact fun _ _ _ _ h ↦ Prod.swap_injective h
    · intro ij hij
      change ij ∈ S.filter (fun ij ↦ ij.1 < ij.2) at hij
      refine ⟨ij.swap, ?_, Prod.swap_swap ij⟩
      change ij.swap ∈ S.filter (fun ij ↦ ¬ij.1 < ij.2)
      simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Prod.fst_swap, Prod.snd_swap] at hij ⊢
      exact ⟨Ne.symm hij.1, not_lt_of_gt hij.2⟩
    · intro ij hij
      exact norm_sub_rev _ _
  have htriangle : (∏ ij ∈ S with ij.1 < ij.2, f ij) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖a j - a i‖ := by
    rw [Finset.prod_finset_product _ Finset.univ (fun i ↦ Finset.Ioi i)
      (by intro ij; simp [S, and_iff_right_of_imp (fun h : ij.1 < ij.2 ↦ h.ne)])]
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.prod_congr rfl
    intro j hj
    exact norm_sub_rev _ _
  have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun ij ↦ ij.1 < ij.2) f
  rw [hswap, htriangle] at hsplit
  rw [Matrix.det_vandermonde, norm_prod]
  simp_rw [norm_prod]
  exact hsplit.symm.trans (pow_two _).symm

/-- The canonical discriminant of a scalar root product has the expected norm square. -/
lemma norm_fixedDegreeDiscr_C_mul_prod_X_sub_C {n : ℕ} (hn : 2 ≤ n)
    (c : ℂ) (a : Fin n → ℂ) :
    ‖Polynomial.fixedDegreeDiscr (C c * ∏ i, (X - C (a i))) n‖ =
      ‖c‖ ^ (2 * (n - 1)) * ‖(Matrix.vandermonde a).det‖ ^ 2 := by
  classical
  rw [Polynomial.fixedDegreeDiscr_C_mul _ (by omega), norm_mul, norm_pow]
  congr 1
  have hprod : (∏ i, (X - C (a i))) =
      ∏ i, (C (1 : ℂ) * X + C (-a i)) := by simp [sub_eq_add_neg]
  rw [hprod, fixedDegreeDiscr_prod_linear hn (fun i ↦ ((1 : ℂ), -a i))]
  simp only [splitDiscr, pairWedge, one_mul, sub_neg_eq_add, neg_add_eq_sub,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
  exact prod_offDiag_norm_sub_eq_vandermonde_sq a

/-- Inserting the selected root isolates precisely its differences with the other roots. -/
lemma norm_det_vandermonde_cons {n : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) :
    ‖(Matrix.vandermonde (Fin.cons a₀ a)).det‖ =
      (∏ i, ‖a₀ - a i‖) * ‖(Matrix.vandermonde a).det‖ := by
  classical
  simp only [Matrix.det_vandermonde, norm_prod]
  rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp only [Fin.cons_succ, Fin.cons_zero, Fin.prod_Ioi_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact norm_sub_rev _ _

/-- Mahler measure respects a finite product, with the empty product included. -/
lemma mahlerMeasure_finset_prod {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) :
    (∏ i ∈ s, p i).mahlerMeasure = ∏ i ∈ s, (p i).mahlerMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, mahlerMeasure_mul, ih]

/-- The Mahler product identity does not assume monicity or a large leading coefficient. -/
lemma mahlerMeasure_C_mul_prod_X_sub_C {n : ℕ} (c : ℂ) (a : Fin n → ℂ) :
    (C c * ∏ i, (X - C (a i))).mahlerMeasure =
      ‖c‖ * ∏ i, max 1 ‖a i‖ := by
  rw [mahlerMeasure_mul, mahlerMeasure_const, mahlerMeasure_finset_prod]
  simp_rw [mahlerMeasure_X_sub_C]

/-- A nearest root is at most twice as far from every other root as the evaluation point is. -/
lemma norm_sub_le_two_mul_of_closest {α β z : ℂ}
    (h : ‖z - α‖ ≤ ‖z - β‖) : ‖α - β‖ ≤ 2 * ‖z - β‖ := by
  calc
    ‖α - β‖ = ‖(α - z) + (z - β)‖ := by congr 1; ring
    _ ≤ ‖α - z‖ + ‖z - β‖ := norm_add_le _ _
    _ ≤ 2 * ‖z - β‖ := by rw [norm_sub_rev α z]; linarith

/-- The root distance estimate for a supplied factorization, without dividing. -/
lemma root_distance_C_mul_cons_prod {k : ℕ} (c α z : ℂ) (a : Fin (k + 1) → ℂ)
    (hclosest : ∀ i, ‖z - α‖ ≤ ‖z - a i‖) :
    Real.sqrt ‖Polynomial.fixedDegreeDiscr
        (C c * ∏ i : Fin (k + 2), (X - C (Fin.cons α a i))) (k + 2)‖ * ‖z - α‖ ≤
      rootDistanceConstant (k + 2) *
        (C c * ∏ i : Fin (k + 2), (X - C (Fin.cons α a i))).mahlerMeasure ^ k *
        ‖(C c * ∏ i : Fin (k + 2), (X - C (Fin.cons α a i))).eval z‖ := by
  classical
  let P : ℝ := ∏ i, max 1 ‖a i‖
  let Q : ℝ := ∏ i, ‖z - a i‖
  have hP : 0 ≤ P := Finset.prod_nonneg (fun _ _ ↦ le_trans zero_le_one (le_max_left _ _))
  have hQ : 0 ≤ Q := Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)
  have hD : Real.sqrt ‖Polynomial.fixedDegreeDiscr
        (C c * ∏ i : Fin (k + 2), (X - C (Fin.cons α a i))) (k + 2)‖ =
      ‖c‖ ^ (k + 1) * (∏ i, ‖α - a i‖) * ‖(Matrix.vandermonde a).det‖ := by
    rw [norm_fixedDegreeDiscr_C_mul_prod_X_sub_C (by omega),
      norm_det_vandermonde_cons]
    have he : 2 * (k + 2 - 1) = (k + 1) * 2 := by omega
    rw [he, pow_mul, ← mul_pow, Real.sqrt_sq (by positivity)]
    ring
  have hV : ‖(Matrix.vandermonde a).det‖ ≤
      (Real.sqrt (k + 2 : ℝ)) ^ (k + 1) * P ^ k := by
    have h := norm_det_vandermonde_le a
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at h
    refine h.trans ?_
    dsimp only [P]
    gcongr
    norm_num
  have hsep : (∏ i, ‖α - a i‖) ≤ (2 : ℝ) ^ (k + 1) * Q := by
    calc
      _ ≤ ∏ i, (2 * ‖z - a i‖) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦
          norm_sub_le_two_mul_of_closest (hclosest i))
      _ = _ := by simp [Q, Finset.prod_mul_distrib]
  have hM : (‖c‖ * P) ^ k ≤
      (C c * ∏ i : Fin (k + 2), (X - C (Fin.cons α a i))).mahlerMeasure ^ k := by
    rw [mahlerMeasure_C_mul_prod_X_sub_C, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    gcongr
    change P ≤ max 1 ‖α‖ * P
    have hh := le_max_left (1 : ℝ) ‖α‖
    nlinarith
  have heval :
      ‖(C c * ∏ i : Fin (k + 2), (X - C (Fin.cons α a i))).eval z‖ =
        ‖c‖ * ‖z - α‖ * Q := by
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, norm_mul, norm_prod]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    dsimp only [Q]
    ring
  rw [hD]
  calc
    _ ≤ ‖c‖ ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * Q) *
          ((Real.sqrt (k + 2 : ℝ)) ^ (k + 1) * P ^ k) * ‖z - α‖ := by
      gcongr
    _ = rootDistanceConstant (k + 2) * (‖c‖ * P) ^ k *
          ‖(C c * ∏ i : Fin (k + 2), (X - C (Fin.cons α a i))).eval z‖ := by
      rw [heval]
      simp only [rootDistanceConstant, show k + 2 - 1 = k + 1 by omega,
        mul_pow, pow_succ]
      push_cast
      ring
    _ ≤ _ := by
      have hC : 0 ≤ rootDistanceConstant (k + 2) := by
        unfold rootDistanceConstant
        positivity
      gcongr

/-- Complex roots can be enumerated with multiplicity at the actual degree. -/
lemma exists_root_factorization {p : ℂ[X]} {n : ℕ} (hn : p.natDegree = n) :
    ∃ a : Fin n → ℂ,
      p = C p.leadingCoeff * ∏ i, (X - C (a i)) ∧
      (∀ i, a i ∈ p.roots) := by
  classical
  let L := p.roots.toList
  have hlen : L.length = n := by
    simp only [L, Multiset.length_toList]
    exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hn
  let a : Fin n → ℂ := fun i ↦ L.get (i.cast hlen.symm)
  refine ⟨a, ?_, ?_⟩
  · have hprod : (∏ i, (X - C (a i))) = (p.roots.map (X - C ·)).prod := by
      dsimp only [a]
      rw [Fin.prod_congr' (fun i : Fin L.length ↦ X - C (L.get i)) hlen.symm]
      rw [← Fin.prod_ofFn]
      change (List.ofFn ((fun z : ℂ ↦ X - C z) ∘ L.get)).prod = _
      rw [← List.map_ofFn, List.ofFn_get]
      exact Multiset.prod_map_toList _ _
    rw [hprod]
    exact (IsAlgClosed.splits p).eq_prod_roots
  · intro i
    have h := List.get_mem L (i.cast hlen.symm)
    simpa only [L, Multiset.mem_toList] using h

/-- A genuine closest root satisfies the canonical complex root-distance estimate. -/
theorem exists_closest_root_distance_le (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (z : ℂ) :
    ∃ α ∈ p.roots,
      (∀ β ∈ p.roots, ‖z - α‖ ≤ ‖z - β‖) ∧
      Real.sqrt ‖p.discr‖ * ‖z - α‖ ≤
        rootDistanceConstant p.natDegree * p.mahlerMeasure ^ (p.natDegree - 2) *
          ‖p.eval z‖ := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, p.natDegree = k + 2 := ⟨p.natDegree - 2, by omega⟩
  obtain ⟨a, ha, hroots⟩ := exists_root_factorization hk
  let : Nonempty (Fin (k + 2)) := ⟨0⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun j : Fin (k + 2) ↦ ‖z - a j‖)
  let b : Fin (k + 2) → ℂ := fun j ↦ a (Equiv.swap i 0 j)
  have hb0 : b 0 = a i := by simp [b]
  have hbprod : p = C p.leadingCoeff * ∏ j, (X - C (b j)) := by
    calc
      p = C p.leadingCoeff * ∏ j, (X - C (a j)) := ha
      _ = _ := congrArg (C p.leadingCoeff * ·)
        (Equiv.prod_comp (Equiv.swap i 0) (fun j ↦ X - C (a j))).symm
  have hclosest : ∀ j : Fin (k + 1), ‖z - b 0‖ ≤ ‖z - b j.succ‖ := by
    intro j
    rw [hb0]
    exact hi _
  have hbound := root_distance_C_mul_cons_prod p.leadingCoeff (b 0) z
    (Fin.tail b) hclosest
  rw [Fin.cons_self_tail] at hbound
  rw [← hbprod, Polynomial.fixedDegreeDiscr_eq_discr hk] at hbound
  rw [hb0] at hbound
  refine ⟨a i, hroots i, ?_, ?_⟩
  · intro β hβ
    -- The enumeration is a surjection because every multiset entry appears in its list.
    have hsurj : ∃ j : Fin (k + 2), a j = β := by
      have hzero : p.eval β = 0 := (mem_roots (by intro hp; simp [hp] at hn)).mp hβ
      rw [ha, eval_mul, eval_C, eval_prod] at hzero
      have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
        (by intro hp; simp [hp] at hn)
      have hz := (mul_eq_zero.mp hzero).resolve_left hlc
      obtain ⟨j, hj, hzj⟩ := Finset.prod_eq_zero_iff.mp hz
      exact ⟨j, (sub_eq_zero.mp (by simpa using hzj)).symm⟩
    obtain ⟨j, rfl⟩ := hsurj
    exact hi j
  · simpa only [hk, Nat.add_sub_cancel] using hbound

/-- Division is permitted only when the canonical discriminant is nonzero. -/
theorem exists_closest_root_distance_div_le (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hD : p.discr ≠ 0) (z : ℂ) :
    ∃ α ∈ p.roots,
      (∀ β ∈ p.roots, ‖z - α‖ ≤ ‖z - β‖) ∧
      ‖z - α‖ ≤
        rootDistanceConstant p.natDegree * p.mahlerMeasure ^ (p.natDegree - 2) *
          ‖p.eval z‖ / Real.sqrt ‖p.discr‖ := by
  obtain ⟨α, hα, hclosest, hbound⟩ := exists_closest_root_distance_le p hn z
  refine ⟨α, hα, hclosest, ?_⟩
  have hpos : 0 < Real.sqrt ‖p.discr‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hD)
  exact (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hbound)

end StewartFoundation
