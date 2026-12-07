/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.CanonicalFactorProduct
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Descent for general projective discriminant laws

The supplied degree is retained under specialization and coordinate change.
Temporary split-field arguments are discharged by injective and surjective descent.
-/

open scoped Polynomial

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Every split homogeneous binary form is a coefficient times a supplied product.
Missing affine roots are represented by explicit factors at infinity. -/
lemma Splits.exists_homogenize_eq_C_mul_splitForm [IsDomain R]
    {p : R[X]} (hp : p.Splits) {n : ℕ} (hn : p.natDegree ≤ n) :
    ∃ l : Fin n → R × R,
      p.homogenize n = MvPolynomial.C p.leadingCoeff * StewartFoundation.splitForm l := by
  classical
  let L : List (R × R) := p.roots.toList.map (fun r ↦ (1, -r)) ++
    List.replicate (n - p.natDegree) (0, 1)
  have hlen : L.length = n := by
    simp [L, ← hp.natDegree_eq_card_roots, Nat.add_sub_of_le hn]
  let l : Fin n → R × R := fun i ↦ L.get (i.cast hlen.symm)
  refine ⟨l, homogenize_eq_of_isHomogeneous
    ((StewartFoundation.splitForm_isHomogeneous l).C_mul _) ?_⟩
  rw [map_mul, MvPolynomial.aeval_C, StewartFoundation.splitForm_chart_X_one]
  have hprod : (∏ i : Fin n, (C (l i).1 * X + C (l i).2)) =
      (L.map (fun z ↦ C z.1 * X + C z.2)).prod := by
    change (∏ i : Fin n,
      (C (L.get (i.cast hlen.symm)).1 * X + C (L.get (i.cast hlen.symm)).2)) = _
    rw [Fin.prod_congr' (fun i : Fin L.length ↦ C (L.get i).1 * X + C (L.get i).2)
      hlen.symm]
    rw [← Fin.prod_ofFn]
    change (List.ofFn ((fun z : R × R ↦ C z.1 * X + C z.2) ∘ L.get)).prod = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hprod]
  simpa [L, List.map_append, List.prod_append, List.map_map, Function.comp_def,
    ← Multiset.prod_map_toList, sub_eq_add_neg] using hp.eq_prod_roots.symm

end Polynomial

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- Coordinate substitution preserves a global coefficient factor. -/
lemma linearChange_C_mul (F : MvPolynomial (Fin 2) R) (t a b c d : R) :
    linearChange (C t * F) a b c d = C t * linearChange F a b c d := by
  simp [linearChange]

/-- The swap matrix really renames the two variables; it is not a transposed action. -/
lemma linearChange_swap (F : MvPolynomial (Fin 2) R) :
    linearChange F 0 1 1 0 = rename (Equiv.swap (0 : Fin 2) 1) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [linearChange]
  | add F G hF hG => simp [linearChange] at hF hG ⊢; rw [hF, hG]
  | mul_X F i hF =>
    fin_cases i <;> simp [linearChange] at hF ⊢ <;> rw [hF]

end MvPolynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Every supplied-degree homogeneous substitution has the determinant weight.
No leading-coefficient, determinant, or characteristic condition is imposed. -/
theorem fixedDegreeDiscr_homogeneousLinearTransform (p : R[X]) :
    ∀ (n : ℕ), 2 ≤ n → p.natDegree ≤ n → ∀ a b c d : R,
      fixedDegreeDiscr (homogeneousLinearTransform p n a b c d) n =
        (a * d - b * c) ^ (n * (n - 1)) * fixedDegreeDiscr p n := by
  induction p using induction_of_Splits_of_injective_of_surjective with
  | Splits R p hsplit =>
    intro n hn hp a b c d
    obtain ⟨l, hl⟩ := hsplit.exists_homogenize_eq_C_mul_splitForm hp
    have hpos : 0 < n := by omega
    have hcov :
        MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange (p.homogenize n) a b c d) n =
          (a * d - b * c) ^ (n * (n - 1)) *
            MvPolynomial.fixedDegreeDiscr (p.homogenize n) n := by
      rw [hl, MvPolynomial.linearChange_C_mul]
      change MvPolynomial.fixedDegreeDiscr
        (MvPolynomial.C p.leadingCoeff *
          MvPolynomial.aeval
            ![MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1,
              MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1]
            (StewartFoundation.splitForm l)) n = _
      rw [StewartFoundation.splitForm_transformFactor,
        MvPolynomial.fixedDegreeDiscr_C_mul _ hpos,
        MvPolynomial.fixedDegreeDiscr_C_mul _ hpos,
        StewartFoundation.fixedDegreeDiscr_splitForm hn,
        StewartFoundation.fixedDegreeDiscr_splitForm hn,
        StewartFoundation.splitDiscr_transformFactor]
      ring
    have hc : MvPolynomial.affineChartLeft (p.homogenize n) = p :=
      aeval_homogenize_X_one p hp
    have ht : MvPolynomial.affineChartLeft
        (MvPolynomial.linearChange (p.homogenize n) a b c d) =
        homogeneousLinearTransform p n a b c d := by
      simpa only [hc] using (p.isHomogeneous_homogenize (n := n)).affineChartLeft_linearChange a b c d
    simpa only [MvPolynomial.fixedDegreeDiscr, ht, hc] using hcov
  | injective R S φ hφ p IH =>
    intro n hn hp a b c d
    apply hφ
    have h := IH n hn (by simpa only [natDegree_map_eq_of_injective hφ] using hp)
      (φ a) (φ b) (φ c) (φ d)
    simpa only [homogeneousLinearTransform_map, fixedDegreeDiscr_map,
      map_sub, map_mul, map_pow] using h
  | surjective R S φ hφ p IH =>
    intro n hn hp a b c d
    obtain ⟨q, hq, hdeg⟩ := exists_natDegree_eq_of_mem_lifts (mem_lifts_of_surjective hφ p)
    obtain ⟨a', rfl⟩ := hφ a
    obtain ⟨b', rfl⟩ := hφ b
    obtain ⟨c', rfl⟩ := hφ c
    obtain ⟨d', rfl⟩ := hφ d
    have h := congrArg φ (IH q n hn (hdeg.trans_le hp) a' b' c' d')
    rw [← hq, homogeneousLinearTransform_map, fixedDegreeDiscr_map, fixedDegreeDiscr_map]
    simpa only [map_sub, map_mul, map_pow] using h

/-- Fixed reflection preserves the supplied-degree determinant in every degree at least two. -/
theorem fixedDegreeDiscr_reflect (p : R[X]) {n : ℕ} (hn : 2 ≤ n)
    (hp : p.natDegree ≤ n) :
    fixedDegreeDiscr (p.reflect n) n = fixedDegreeDiscr p n := by
  have ht : homogeneousLinearTransform p n 0 1 1 0 = p.reflect n := by
    simpa [homogeneousLinearTransform] using aeval_homogenize_one_X p hp
  have he : (-1 : R) ^ (n * (n - 1)) = 1 := (Nat.even_mul_pred_self n).neg_one_pow
  simpa [ht, he] using fixedDegreeDiscr_homogeneousLinearTransform p n hn hp 0 1 1 0

end Polynomial

namespace MvPolynomial.IsHomogeneous

variable {R : Type*} [CommRing R] {F : MvPolynomial (Fin 2) R} {n : ℕ}

/-- General homogeneous forms have the determinant weight under actual bivariate substitution. -/
theorem fixedDegreeDiscr_linearChange (hF : F.IsHomogeneous n) (hn : 2 ≤ n) (a b c d : R) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) n =
      (a * d - b * c) ^ (n * (n - 1)) * MvPolynomial.fixedDegreeDiscr F n := by
  unfold MvPolynomial.fixedDegreeDiscr
  rw [hF.affineChartLeft_linearChange]
  exact Polynomial.fixedDegreeDiscr_homogeneousLinearTransform _ n hn
    hF.natDegree_affineChartLeft_le a b c d

/-- Both projective charts have the same fixed-degree determinant in every degree at least two. -/
theorem fixedDegreeDiscr_affineCharts (hF : F.IsHomogeneous n) (hn : 2 ≤ n) :
    Polynomial.fixedDegreeDiscr (MvPolynomial.affineChartRight F) n =
      Polynomial.fixedDegreeDiscr (MvPolynomial.affineChartLeft F) n := by
  rw [hF.affineChartRight_eq_reflect]
  exact Polynomial.fixedDegreeDiscr_reflect _ hn hF.natDegree_affineChartLeft_le

/-- The chosen determinant evaluator is equally the other chart's evaluator. -/
theorem fixedDegreeDiscr_eq_rightChart (hF : F.IsHomogeneous n) (hn : 2 ≤ n) :
    MvPolynomial.fixedDegreeDiscr F n = Polynomial.fixedDegreeDiscr (affineChartRight F) n :=
  (hF.fixedDegreeDiscr_affineCharts hn).symm

/-- Swapping coordinate names preserves the canonical evaluator. -/
theorem fixedDegreeDiscr_rename_swap (hF : F.IsHomogeneous n) (hn : 2 ≤ n) :
    MvPolynomial.fixedDegreeDiscr (rename (Equiv.swap (0 : Fin 2) 1) F) n =
      MvPolynomial.fixedDegreeDiscr F n := by
  unfold MvPolynomial.fixedDegreeDiscr
  rw [affineChartLeft_rename_swap]
  exact hF.fixedDegreeDiscr_affineCharts hn

/-- Matrix notation retains the actual coefficient-row substitution convention. -/
theorem fixedDegreeDiscr_linearChange_matrix (hF : F.IsHomogeneous n) (hn : 2 ≤ n)
    (A : Matrix (Fin 2) (Fin 2) R) :
    MvPolynomial.fixedDegreeDiscr
      (MvPolynomial.linearChange F (A 0 0) (A 0 1) (A 1 0) (A 1 1)) n =
      A.det ^ (n * (n - 1)) * MvPolynomial.fixedDegreeDiscr F n := by
  simpa only [Matrix.det_fin_two] using
    hF.fixedDegreeDiscr_linearChange hn (A 0 0) (A 0 1) (A 1 0) (A 1 1)

/-- A zero determinant forces the transformed discriminant to vanish.
A nonunit determinant need not be zero over a general ring. -/
theorem fixedDegreeDiscr_linearChange_of_det_eq_zero (hF : F.IsHomogeneous n) (hn : 2 ≤ n)
    (a b c d : R) (hdet : a * d - b * c = 0) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) n = 0 := by
  have hexp : n * (n - 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
  rw [hF.fixedDegreeDiscr_linearChange hn, hdet, zero_pow hexp, zero_mul]

/-- Determinants `1` and `-1` preserve the evaluator because its exponent is even. -/
theorem fixedDegreeDiscr_linearChange_of_det_eq_one_or_neg_one
    (hF : F.IsHomogeneous n) (hn : 2 ≤ n) (a b c d : R)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) n =
      MvPolynomial.fixedDegreeDiscr F n := by
  rw [hF.fixedDegreeDiscr_linearChange hn]
  rcases hdet with hdet | hdet
  · simp [hdet]
  · rw [hdet, (Nat.even_mul_pred_self n).neg_one_pow, one_mul]

/-- Unit determinants preserve vanishing over rings, even in the presence of zero divisors. -/
theorem fixedDegreeDiscr_linearChange_eq_zero_iff_of_isUnit_det
    (hF : F.IsHomogeneous n) (hn : 2 ≤ n) (a b c d : R)
    (hdet : IsUnit (a * d - b * c)) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) n = 0 ↔
      MvPolynomial.fixedDegreeDiscr F n = 0 := by
  rw [hF.fixedDegreeDiscr_linearChange hn]
  exact (hdet.pow _).mul_right_eq_zero

/-- Unit determinants preserve nonvanishing; no integral-domain assumption is needed. -/
theorem fixedDegreeDiscr_linearChange_ne_zero_iff_of_isUnit_det
    (hF : F.IsHomogeneous n) (hn : 2 ≤ n) (a b c d : R)
    (hdet : IsUnit (a * d - b * c)) :
    MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) n ≠ 0 ↔
      MvPolynomial.fixedDegreeDiscr F n ≠ 0 :=
  not_congr (hF.fixedDegreeDiscr_linearChange_eq_zero_iff_of_isUnit_det hn a b c d hdet)

end MvPolynomial.IsHomogeneous
