/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.MahlerDiscriminantBundle
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Roots normalized at an actual primitive solution

Use a determinant-minus-one completion.
The shifted polynomial belongs to the concrete integral orbit.
Rounding the same normalized root gives Stewart's reciprocal estimate.
-/

namespace StewartFoundation

open Polynomial

/-- The linear factor attached to a complex affine root. -/
def rootLinearForm (α : ℂ) (x y : ℤ) : ℂ := (x : ℂ) - α * (y : ℂ)

/-- The root after a determinant-minus-one solution completion. -/
noncomputable def solutionNormalizedRoot (α : ℂ) (x y b d : ℤ) : ℂ :=
  (α * (d : ℂ) - (b : ℂ)) / rootLinearForm α x y

lemma exists_det_neg_one_completion {x y : ℤ} (h : IsCoprime x y) :
    ∃ b d : ℤ, x * d - b * y = -1 := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v, -u, by nlinarith⟩

lemma solution_prod_linearForms_eq_one {r : ℕ} (α : Fin r → ℂ)
    {F : MvPolynomial (Fin 2) ℤ} {n x y : ℤ} (hn : n ≠ 0)
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hsolution : MvPolynomial.eval ![x, y] F = n) :
    ∏ i, rootLinearForm (α i) x y = 1 := by
  have he := congrArg (MvPolynomial.eval ![(x : ℂ), (y : ℂ)]) hfactor
  rw [MvPolynomial.eval_map_intCast_pair, hsolution] at he
  simp only [map_mul, map_prod, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at he
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  apply mul_left_cancel₀ hnc
  simpa only [mul_one, rootLinearForm] using he.symm

lemma rootLinearForm_ne_zero {r : ℕ} {α : Fin r → ℂ} {x y : ℤ}
    (hprod : ∏ i, rootLinearForm (α i) x y = 1) (i : Fin r) :
    rootLinearForm (α i) x y ≠ 0 := by
  intro hi
  have hz : ∏ i, rootLinearForm (α i) x y = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hprod] at hz
  exact one_ne_zero hz

lemma exists_large_rootLinearForm {r : ℕ} (hr : 0 < r)
    {α : Fin r → ℂ} {x y : ℤ} (hprod : ∏ i, rootLinearForm (α i) x y = 1) :
    ∃ j, 1 ≤ ‖rootLinearForm (α j) x y‖ := by
  classical
  by_contra h
  push Not at h
  have hlt : (∏ i, ‖rootLinearForm (α i) x y‖) < 1 := by
    exact Finset.prod_lt_prod₀ (fun i _ ↦ norm_pos_iff.mpr (rootLinearForm_ne_zero hprod i))
      (fun i _ ↦ (h i).le) ⟨⟨0, hr⟩, Finset.mem_univ _, h _⟩ |>.trans_le (by simp)
  have he := congrArg norm hprod
  rw [norm_prod, norm_one] at he
  linarith

lemma exists_integer_binary_root_factorization {F : MvPolynomial (Fin 2) ℤ}
    {r : ℕ} (hF : F.IsHomogeneous r) {n : ℤ}
    (hcoeff : (MvPolynomial.affineChartLeft F).coeff r = n) (hn : n ≠ 0) :
    ∃ α : Fin r → ℂ,
      MvPolynomial.map (Int.castRingHom ℂ) F =
        MvPolynomial.C (n : ℂ) * ∏ i,
          (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1) ∧
      ∀ i, α i ∈ ((MvPolynomial.affineChartLeft F).map (Int.castRingHom ℂ)).roots := by
  have hdeg : (MvPolynomial.affineChartLeft F).natDegree = r :=
    le_antisymm hF.natDegree_affineChartLeft_le
      (le_natDegree_of_ne_zero (by rwa [hcoeff]))
  let p := (MvPolynomial.affineChartLeft F).map (Int.castRingHom ℂ)
  have hdegg : p.natDegree = r := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective :
      Function.Injective (Int.castRingHom ℂ)), hdeg]
  have hlc : p.leadingCoeff = (n : ℂ) := by
    rw [Polynomial.leadingCoeff, hdegg, Polynomial.coeff_map, hcoeff]
    rfl
  obtain ⟨α, hα, hroots⟩ := exists_root_factorization hdegg
  refine ⟨α, ?_, hroots⟩
  have hhom : (MvPolynomial.C (n : ℂ) * ∏ i : Fin r,
      (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1) :
        MvPolynomial (Fin 2) ℂ).IsHomogeneous r := by
    simpa [splitForm, sub_eq_add_neg] using
      (splitForm_isHomogeneous (fun i ↦ ((1 : ℂ), -α i))).C_mul (n : ℂ)
  have hchart : MvPolynomial.aeval ![(X : ℂ[X]), 1]
      (MvPolynomial.C (n : ℂ) * ∏ i : Fin r,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1)) = p := by
    rw [hα, hlc]
    simp
  rw [← (hF.map (Int.castRingHom ℂ)).homogenize_affineChartLeft,
    MvPolynomial.affineChartLeft_map]
  exact Polynomial.homogenize_eq_of_isHomogeneous hhom hchart

lemma shifted_completion_det_neg_one {x y b d : ℤ}
    (hdet : x * d - b * y = -1) (m : ℤ) :
    x * (d + m * y) - (b + m * x) * y = -1 := by
  linear_combination hdet

lemma shifted_chart_mem_unimodularChartOrbit (F : MvPolynomial (Fin 2) ℤ)
    {x y b d : ℤ} (hdet : x * d - b * y = -1) (m : ℤ) :
    MvPolynomial.affineChartLeft (MvPolynomial.linearChange F x (b + m * x) y (d + m * y)) ∈
      unimodularChartOrbit F :=
  ⟨x, b + m * x, y, d + m * y, Or.inr (shifted_completion_det_neg_one hdet m), rfl⟩

private lemma linearChange_map_int (F : MvPolynomial (Fin 2) ℤ) (a b c d : ℤ) :
    MvPolynomial.map (Int.castRingHom ℂ) (MvPolynomial.linearChange F a b c d) =
      MvPolynomial.linearChange (MvPolynomial.map (Int.castRingHom ℂ) F)
        (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp [MvPolynomial.linearChange]
  | add F G hF hG => simp only [MvPolynomial.linearChange, map_add] at hF hG ⊢; rw [hF, hG]
  | mul_X F i hF =>
    simp only [MvPolynomial.linearChange] at hF
    simp only [MvPolynomial.linearChange, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]
    rw [hF]
    congr 1
    fin_cases i <;> simp

private lemma shifted_factor_eq (α : ℂ) {x y b d : ℤ}
    (hL : rootLinearForm α x y ≠ 0) (m : ℤ) :
    (C (x : ℂ) * X + C ((b + m * x : ℤ) : ℂ)) -
        C α * (C (y : ℂ) * X + C ((d + m * y : ℤ) : ℂ)) =
      C (rootLinearForm α x y) * (X - C (solutionNormalizedRoot α x y b d - (m : ℂ))) := by
  have he : rootLinearForm α x y * (solutionNormalizedRoot α x y b d - (m : ℂ)) =
      α * (d : ℂ) - (b : ℂ) - (m : ℂ) * rootLinearForm α x y := by
    unfold solutionNormalizedRoot
    rw [mul_sub, mul_div_cancel₀ _ hL]
    ring
  rw [mul_sub, ← Polynomial.C_mul, he]
  simp only [rootLinearForm, map_sub, map_mul, map_add, Int.cast_add, Int.cast_mul]
  ring

private lemma affineChartLeft_linearChange_eval (G : MvPolynomial (Fin 2) ℂ)
    (a b c d : ℂ) :
    MvPolynomial.affineChartLeft (MvPolynomial.linearChange G a b c d) =
      MvPolynomial.aeval ![C a * X + C b, C c * X + C d] G := by
  unfold MvPolynomial.affineChartLeft MvPolynomial.linearChange
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i : Fin 2 ↦ MvPolynomial.aeval ![(X : ℂ[X]), 1]
      (![MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1,
        MvPolynomial.C c * MvPolynomial.X 0 + MvPolynomial.C d * MvPolynomial.X 1] i)) =
      ![C a * X + C b, C c * X + C d] := by
    funext i
    fin_cases i <;> simp
  rw [he]

lemma shifted_chart_factorization {r : ℕ} (α : Fin r → ℂ)
    {F : MvPolynomial (Fin 2) ℤ} {n x y b d : ℤ}
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hprod : ∏ i, rootLinearForm (α i) x y = 1) (m : ℤ) :
    (MvPolynomial.affineChartLeft
      (MvPolynomial.linearChange F x (b + m * x) y (d + m * y))).map (Int.castRingHom ℂ) =
      C (n : ℂ) * ∏ i, (X - C (solutionNormalizedRoot (α i) x y b d - (m : ℂ))) := by
  rw [← MvPolynomial.affineChartLeft_map, linearChange_map_int,
    affineChartLeft_linearChange_eval, hfactor]
  simp only [map_mul, map_prod, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Polynomial.algebraMap_eq]
  have hfactor' : (∏ i : Fin r,
      (C (x : ℂ) * X + C ((b + m * x : ℤ) : ℂ) -
        C (α i) * (C (y : ℂ) * X + C ((d + m * y : ℤ) : ℂ)))) =
      ∏ i : Fin r, C (rootLinearForm (α i) x y) *
        (X - C (solutionNormalizedRoot (α i) x y b d - (m : ℂ))) := by
    apply Finset.prod_congr rfl
    intro i hi
    exact shifted_factor_eq _ (rootLinearForm_ne_zero hprod i) m
  have hprod' : (∏ i : Fin r, C (rootLinearForm (α i) x y) *
      (X - C (solutionNormalizedRoot (α i) x y b d - (m : ℂ)))) =
      ∏ i : Fin r, (X - C (solutionNormalizedRoot (α i) x y b d - (m : ℂ))) := by
    rw [Finset.prod_mul_distrib, ← map_prod, hprod, map_one, one_mul]
  have he := congrArg (C (n : ℂ) * ·) (hfactor'.trans hprod')
  simpa only [map_sub] using he

lemma shifted_chart_coeff {r : ℕ} (α : Fin r → ℂ)
    {F : MvPolynomial (Fin 2) ℤ} {n x y b d : ℤ}
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hprod : ∏ i, rootLinearForm (α i) x y = 1) (m : ℤ) :
    (MvPolynomial.affineChartLeft
      (MvPolynomial.linearChange F x (b + m * x) y (d + m * y))).coeff r = n := by
  have he := congrArg (fun p : ℂ[X] ↦ p.coeff r)
    (shifted_chart_factorization α (b := b) (d := d) hfactor hprod m)
  have hdeg : (∏ i : Fin r,
      (X - C (solutionNormalizedRoot (α i) x y b d - (m : ℂ)))).natDegree = r := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ
        (fun i : Fin r ↦ solutionNormalizedRoot (α i) x y b d - (m : ℂ))
  have hmon := Polynomial.monic_prod_X_sub_C
    (fun i : Fin r ↦ solutionNormalizedRoot (α i) x y b d - (m : ℂ)) Finset.univ
  have hcoeff : (∏ i : Fin r,
      (X - C (solutionNormalizedRoot (α i) x y b d - (m : ℂ)))).coeff r = 1 := by
    have hc := Polynomial.coeff_natDegree
      (p := ∏ i : Fin r, (X - C (solutionNormalizedRoot (α i) x y b d - (m : ℂ))))
    rw [hdeg] at hc
    exact hc.trans hmon.leadingCoeff
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hcoeff, mul_one] at he
  exact Int.cast_injective he

lemma mahlerMeasure_le_shifted_root_product {r : ℕ} (α : Fin r → ℂ)
    {F : MvPolynomial (Fin 2) ℤ} {n x y b d : ℤ}
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hprod : ∏ i, rootLinearForm (α i) x y = 1)
    (hdet : x * d - b * y = -1)
    (hmin : ∀ p ∈ unimodularChartOrbit F, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft F) ≤ integerMahlerMeasure p)
    (m : ℤ) :
    integerMahlerMeasure (MvPolynomial.affineChartLeft F) ≤
      ‖(n : ℂ)‖ * ∏ i, max 1 ‖solutionNormalizedRoot (α i) x y b d - (m : ℂ)‖ := by
  have h := hmin _ (shifted_chart_mem_unimodularChartOrbit F hdet m)
    (shifted_chart_coeff α hfactor hprod m)
  unfold integerMahlerMeasure at h
  rwa [shifted_chart_factorization α hfactor hprod m,
    mahlerMeasure_C_mul_prod_X_sub_C] at h

lemma mahlerMeasure_div_le_shifted_root_product {r : ℕ} (α : Fin r → ℂ)
    {F : MvPolynomial (Fin 2) ℤ} {n x y b d : ℤ} (hn : n ≠ 0)
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hprod : ∏ i, rootLinearForm (α i) x y = 1)
    (hdet : x * d - b * y = -1)
    (hmin : ∀ p ∈ unimodularChartOrbit F, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft F) ≤ integerMahlerMeasure p)
    (m : ℤ) :
    integerMahlerMeasure (MvPolynomial.affineChartLeft F) / ‖(n : ℂ)‖ ≤
      ∏ i, max 1 ‖solutionNormalizedRoot (α i) x y b d - (m : ℂ)‖ := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  apply (div_le_iff₀ (norm_pos_iff.mpr hnc)).mpr
  simpa only [mul_comm] using mahlerMeasure_le_shifted_root_product α hfactor hprod hdet hmin m

lemma normalized_root_ratio_sub {α β : ℂ} {x y b d : ℤ}
    (hdet : x * d - b * y = -1)
    (hα : rootLinearForm α x y ≠ 0) (hβ : rootLinearForm β x y ≠ 0)
    (x₀ y₀ : ℤ) :
    rootLinearForm α x₀ y₀ / rootLinearForm α x y -
        rootLinearForm β x₀ y₀ / rootLinearForm β x y =
      (solutionNormalizedRoot α x y b d - solutionNormalizedRoot β x y b d) *
        ((x : ℂ) * (y₀ : ℂ) - (x₀ : ℂ) * (y : ℂ)) := by
  have hd : (x : ℂ) * (d : ℂ) - (b : ℂ) * (y : ℂ) = -1 := by exact_mod_cast hdet
  unfold solutionNormalizedRoot
  unfold rootLinearForm at hα hβ ⊢
  rw [div_sub_div _ _ hα hβ, div_sub_div _ _ hα hβ, div_mul_eq_mul_div]
  congr 1
  linear_combination -(α - β) * ((x : ℂ) * (y₀ : ℂ) - (x₀ : ℂ) * (y : ℂ)) * hd

lemma normalized_root_reciprocal_sub {α β : ℂ} {x y b d : ℤ}
    (hdet : x * d - b * y = -1)
    (hα : rootLinearForm α x y ≠ 0) (hβ : rootLinearForm β x y ≠ 0) :
    1 / rootLinearForm α x y - 1 / rootLinearForm β x y =
      (solutionNormalizedRoot β x y b d - solutionNormalizedRoot α x y b d) * (y : ℂ) := by
  have h := normalized_root_ratio_sub hdet hα hβ 1 0
  simp only [rootLinearForm, Int.cast_one, Int.cast_zero, mul_zero, sub_zero,
    zero_sub, one_mul] at h ⊢
  rw [h]
  ring

lemma solutionNormalizedRoot_eq_center {α : ℂ} {x y b d : ℤ}
    (hdet : x * d - b * y = -1) (hy : y ≠ 0)
    (hα : rootLinearForm α x y ≠ 0) :
    solutionNormalizedRoot α x y b d =
      -((d : ℂ) / (y : ℂ)) - 1 / ((y : ℂ) * rootLinearForm α x y) := by
  have hd : (x : ℂ) * (d : ℂ) - (b : ℂ) * (y : ℂ) = -1 := by exact_mod_cast hdet
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  unfold solutionNormalizedRoot
  unfold rootLinearForm at hα ⊢
  field_simp [hyc, hα]
  linear_combination hd

private lemma norm_normalizedRoot_sub_center {α : ℂ} {x y b d : ℤ}
    (hdet : x * d - b * y = -1) (hy : 0 < y)
    (hα : rootLinearForm α x y ≠ 0) :
    ‖solutionNormalizedRoot α x y b d - ((-(d : ℝ) / (y : ℝ) : ℝ) : ℂ)‖ =
      1 / ((y : ℝ) * ‖rootLinearForm α x y‖) := by
  rw [solutionNormalizedRoot_eq_center hdet (ne_of_gt hy) hα]
  push_cast
  have he : -(↑d / ↑y) - 1 / ((y : ℂ) * rootLinearForm α x y) - -↑d / ↑y =
      -(1 / ((y : ℂ) * rootLinearForm α x y)) := by ring
  rw [he, norm_neg, norm_div, norm_one, norm_mul]
  have hyR : 0 ≤ (y : ℝ) := by exact_mod_cast hy.le
  simp [Complex.norm_intCast, abs_of_nonneg hyR]

lemma rounded_reciprocal_le {r : ℕ} {α : Fin r → ℂ} {x y b d : ℤ}
    (hdet : x * d - b * y = -1) (hy : 0 < y)
    (hL : ∀ i, rootLinearForm (α i) x y ≠ 0)
    {j : Fin r} (hj : 1 ≤ ‖rootLinearForm (α j) x y‖) {m : ℤ}
    (hm : |(m : ℝ) - (solutionNormalizedRoot (α j) x y b d).re| ≤ 1 / 2)
    (i : Fin r) :
    (‖(m : ℂ) - solutionNormalizedRoot (α i) x y b d‖ - 1 / 2) * (y : ℝ) - 1 ≤
      1 / ‖rootLinearForm (α i) x y‖ := by
  let t : ℝ := -(d : ℝ) / (y : ℝ)
  have hyR : 0 < (y : ℝ) := by exact_mod_cast hy
  have hi : 0 < ‖rootLinearForm (α i) x y‖ := norm_pos_iff.mpr (hL i)
  have hcenteri := norm_normalizedRoot_sub_center hdet hy (hL i)
  have hcenterj := norm_normalizedRoot_sub_center hdet hy (hL j)
  have hrej : |(solutionNormalizedRoot (α j) x y b d).re - t| ≤ 1 / (y : ℝ) := by
    have hre := Complex.abs_re_le_norm (solutionNormalizedRoot (α j) x y b d - (t : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have hden : (y : ℝ) ≤ (y : ℝ) * ‖rootLinearForm (α j) x y‖ := by nlinarith
    exact hre.trans (hcenterj.trans_le (one_div_le_one_div_of_le hyR hden))
  have hmt : |(m : ℝ) - t| ≤ 1 / 2 + 1 / (y : ℝ) :=
    (abs_sub_le (m : ℝ) (solutionNormalizedRoot (α j) x y b d).re t).trans
      (add_le_add hm hrej)
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (m : ℂ) (t : ℂ) (solutionNormalizedRoot (α i) x y b d)
  have hrev : ‖(t : ℂ) - solutionNormalizedRoot (α i) x y b d‖ =
      1 / ((y : ℝ) * ‖rootLinearForm (α i) x y‖) := by
    rw [norm_sub_rev]
    exact hcenteri
  rw [hrev] at htriangle
  have hreal : ‖(m : ℂ) - (t : ℂ)‖ = |(m : ℝ) - t| := by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real]
    exact Real.norm_eq_abs _
  rw [hreal] at htriangle
  have hb := htriangle.trans (add_le_add hmt (le_refl _))
  have hmultiply := mul_le_mul_of_nonneg_right hb hyR.le
  have hcancel : (1 / 2 + 1 / (y : ℝ) +
      1 / ((y : ℝ) * ‖rootLinearForm (α i) x y‖)) * (y : ℝ) =
      (1 / 2 : ℝ) * y + 1 + 1 / ‖rootLinearForm (α i) x y‖ := by
    field_simp [ne_of_gt hyR, ne_of_gt hi]
  rw [hcancel] at hmultiply
  nlinarith

lemma exists_rounded_reciprocal_le {r : ℕ} {α : Fin r → ℂ} {x y b d : ℤ}
    (hdet : x * d - b * y = -1) (hy : 0 < y)
    (hL : ∀ i, rootLinearForm (α i) x y ≠ 0)
    {j : Fin r} (hj : 1 ≤ ‖rootLinearForm (α j) x y‖) :
    ∃ m : ℤ, |(m : ℝ) - (solutionNormalizedRoot (α j) x y b d).re| ≤ 1 / 2 ∧
      ∀ i, (‖(m : ℂ) - solutionNormalizedRoot (α i) x y b d‖ - 1 / 2) * (y : ℝ) - 1 ≤
        1 / ‖rootLinearForm (α i) x y‖ := by
  let m := round (solutionNormalizedRoot (α j) x y b d).re
  have hm : |(m : ℝ) - (solutionNormalizedRoot (α j) x y b d).re| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  exact ⟨m, hm, rounded_reciprocal_le hdet hy hL hj hm⟩

end StewartFoundation
