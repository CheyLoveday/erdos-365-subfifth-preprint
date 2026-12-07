/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import E365Global.Foundation.SolutionNormalizedRoots
import E365Global.Foundation.SolutionSpacing
import Mathlib.Tactic.Choose

/-!
# Finite normalized-product packing

Remove one terminal point from each nonempty root class.
Classes may overlap and weights may be below one.
Use the retained points' spacing, not subset monotonicity of products.
-/

namespace StewartFoundation

/-- A removed terminal point bounds the product on any retained ordered subfamily. -/
lemma prod_le_terminal_of_pairwise_spacing {α : Type*} (S : Finset α)
    (y w : α → ℝ) (a : α) (hya : 1 ≤ y a)
    (hy : ∀ z ∈ S, 1 ≤ y z) (hw : ∀ z ∈ S, 0 ≤ w z)
    (hgap : ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → y z ≤ y z' → w z * y z ≤ y z')
    (hterminal : ∀ z ∈ S, w z * y z ≤ y a) :
    ∏ z ∈ S, w z ≤ y a := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨b, hb, hbmax⟩ := S.exists_max_image y hS
      have hrec : (∏ z ∈ S.erase b, w z) ≤ y b := by
        apply ih (S.erase b) (Finset.erase_ssubset hb) b (hy b hb)
        · exact fun z hz ↦ hy z (Finset.mem_of_mem_erase hz)
        · exact fun z hz ↦ hw z (Finset.mem_of_mem_erase hz)
        · intro z hz z' hz' hne hle
          exact hgap z (Finset.mem_of_mem_erase hz) z' (Finset.mem_of_mem_erase hz') hne hle
        · intro z hz
          exact hgap z (Finset.mem_of_mem_erase hz) b hb
            (Finset.ne_of_mem_erase hz) (hbmax z (Finset.mem_of_mem_erase hz))
      calc
        ∏ z ∈ S, w z = w b * ∏ z ∈ S.erase b, w z :=
          (Finset.mul_prod_erase S w hb).symm
        _ ≤ w b * y b := mul_le_mul_of_nonneg_left hrec (hw b hb)
        _ ≤ y a := hterminal b hb
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa using hya

/-- Choose one maximum per nonempty class, even when classes overlap. -/
lemma exists_endpoint_deletion_column_products {α : Type*} [DecidableEq α]
    (S : Finset α) {r : ℕ}
    (small : Fin r → α → Prop) (y : α → ℝ) (w : Fin r → α → ℝ) {Y₀ : ℝ}
    (hY : 1 ≤ Y₀) (hy : ∀ z ∈ S, 1 ≤ y z ∧ y z ≤ Y₀)
    (hw : ∀ i z, z ∈ S → 0 ≤ w i z)
    (hgap : ∀ i z, z ∈ S → small i z → ∀ z', z' ∈ S → small i z' →
      z ≠ z' → y z ≤ y z' → w i z * y z ≤ y z')
    (houtside : ∀ i z, z ∈ S → ¬small i z → w i z ≤ 1) :
    ∃ D : Finset α, D ⊆ S ∧ D.card ≤ r ∧
      ∀ i, (∏ z ∈ S \ D, w i z) ≤ Y₀ := by
  classical
  have hchoose : ∀ i, ∃ E : Finset α,
      E ⊆ S.filter (small i) ∧ E.card ≤ 1 ∧
      ∀ U : Finset α, U ⊆ S.filter (small i) → Disjoint U E →
        (∏ z ∈ U, w i z) ≤ Y₀ := by
    intro i
    by_cases hT : (S.filter (small i)).Nonempty
    · obtain ⟨a, ha, hamax⟩ := (S.filter (small i)).exists_max_image y hT
      refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp, ?_⟩
      intro U hU hdisjoint
      have haS := (Finset.mem_filter.mp ha).1
      have haU : a ∉ U := by simpa using hdisjoint
      apply (prod_le_terminal_of_pairwise_spacing U y (w i) a (hy a haS).1
        (fun z hz ↦ (hy z (Finset.mem_filter.mp (hU hz)).1).1)
        (fun z hz ↦ hw i z (Finset.mem_filter.mp (hU hz)).1)
        ?_ ?_).trans (hy a haS).2
      · intro z hz z' hz' hne hle
        exact hgap i z (Finset.mem_filter.mp (hU hz)).1
          (Finset.mem_filter.mp (hU hz)).2 z' (Finset.mem_filter.mp (hU hz')).1
          (Finset.mem_filter.mp (hU hz')).2 hne hle
      · intro z hz
        exact hgap i z (Finset.mem_filter.mp (hU hz)).1
          (Finset.mem_filter.mp (hU hz)).2 a haS (Finset.mem_filter.mp ha).2
          (by intro heq; exact haU (heq ▸ hz)) (hamax z (hU hz))
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      intro U hU _
      have hU0 : U = ∅ := Finset.subset_empty.mp
        (by simpa [Finset.not_nonempty_iff_eq_empty.mp hT] using hU)
      simpa [hU0] using hY
  choose E hEsub hEcard hEbound using hchoose
  let D := Finset.univ.biUnion E
  have hED : ∀ i, E i ⊆ D := fun i ↦ Finset.subset_biUnion_of_mem E (Finset.mem_univ i)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    exact (Finset.mem_filter.mp (hEsub i hzi)).1
  · calc
      D.card ≤ ∑ i : Fin r, (E i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum (fun i _ ↦ hEcard i)
      _ = r := by simp
  · intro i
    have hsmall : (∏ z ∈ (S \ D).filter (small i), w i z) ≤ Y₀ := by
      apply hEbound i _
      · intro z hz
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩
      · apply Finset.disjoint_left.mpr
        intro z hz hzE
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2 (hED i hzE)
    have hnonneg : 0 ≤ ∏ z ∈ (S \ D).filter (small i), w i z :=
      Finset.prod_nonneg (fun z hz ↦ hw i z
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1)
    have hout : (∏ z ∈ (S \ D).filter (fun z ↦ ¬small i z), w i z) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro z hz
        exact hw i z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
      · intro z hz
        exact houtside i z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
          (Finset.mem_filter.mp hz).2
    rw [← Finset.prod_filter_mul_prod_filter_not (S \ D) (small i) (w i)]
    exact (mul_le_of_le_one_right hnonneg hout).trans hsmall

/-- Exchange the finite rows and columns without losing the number of roots. -/
lemma normalized_array_product_le {α : Type*} (S : Finset α) {r : ℕ}
    (w : Fin r → α → ℝ) {b Y₀ : ℝ} (hb : 0 ≤ b)
    (hw : ∀ i z, z ∈ S → 0 ≤ w i z)
    (hrow : ∀ z ∈ S, b ≤ ∏ i, w i z)
    (hcolumn : ∀ i, (∏ z ∈ S, w i z) ≤ Y₀) :
    b ^ S.card ≤ Y₀ ^ r := by
  calc
    b ^ S.card = ∏ _z ∈ S, b := by simp
    _ ≤ ∏ z ∈ S, ∏ i, w i z := Finset.prod_le_prod₀ (fun _ _ ↦ hb) hrow
    _ = ∏ i, ∏ z ∈ S, w i z := Finset.prod_comm
    _ ≤ ∏ _i : Fin r, Y₀ := Finset.prod_le_prod₀
      (fun i _ ↦ Finset.prod_nonneg (fun z hz ↦ hw i z hz)) (fun i _ ↦ hcolumn i)
    _ = Y₀ ^ r := by simp

/-- Finite endpoint deletion and row lower bounds give the exact cardinality exponent. -/
lemma exists_endpoint_deletion_product_bound {α : Type*} [DecidableEq α]
    (S : Finset α) {r : ℕ}
    (small : Fin r → α → Prop) (y : α → ℝ) (w : Fin r → α → ℝ) {b Y₀ : ℝ}
    (hb : 0 ≤ b) (hY : 1 ≤ Y₀) (hy : ∀ z ∈ S, 1 ≤ y z ∧ y z ≤ Y₀)
    (hw : ∀ i z, z ∈ S → 0 ≤ w i z)
    (hgap : ∀ i z, z ∈ S → small i z → ∀ z', z' ∈ S → small i z' →
      z ≠ z' → y z ≤ y z' → w i z * y z ≤ y z')
    (houtside : ∀ i z, z ∈ S → ¬small i z → w i z ≤ 1)
    (hrow : ∀ z ∈ S, b ≤ ∏ i, w i z) :
    ∃ D : Finset α, D ⊆ S ∧ D.card ≤ r ∧ b ^ (S \ D).card ≤ Y₀ ^ r := by
  obtain ⟨D, hDS, hDcard, hcolumns⟩ :=
    exists_endpoint_deletion_column_products S small y w hY hy hw hgap houtside
  exact ⟨D, hDS, hDcard, normalized_array_product_le (S \ D) w hb
    (fun i z hz ↦ hw i z (Finset.mem_sdiff.mp hz).1)
    (fun z hz ↦ hrow z (Finset.mem_sdiff.mp hz).1) hcolumns⟩

/-- An unnormalized Mahler product supplies the exact normalized row weight. -/
lemma normalized_root_weight_row_le {r : ℕ} (β : Fin r → ℂ) (m : ℤ) {M N : ℝ}
    (hN : 0 < N) (hprod : M ≤ N * ∏ i, max 1 ‖β i - (m : ℂ)‖) :
    (2 / 7 : ℝ) ^ r * M / N ≤
      ∏ i, ((2 / 7 : ℝ) * max 1 ‖β i - (m : ℂ)‖) := by
  have hratio : M / N ≤ ∏ i, max 1 ‖β i - (m : ℂ)‖ :=
    (div_le_iff₀ hN).mpr (by simpa only [mul_comm N] using hprod)
  calc
    (2 / 7 : ℝ) ^ r * M / N = (2 / 7 : ℝ) ^ r * (M / N) := by ring
    _ ≤ (2 / 7 : ℝ) ^ r * ∏ i, max 1 ‖β i - (m : ℂ)‖ :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Source (60) for explicitly supplied finite normalized data, with endpoints constructed.

The root normalization and local spacing are proved separately. This adapter does
not assume or assert global finiteness of the set of all solutions.
-/
lemma exists_normalized_root_product_bound {α : Type*} [DecidableEq α]
    (S : Finset α) {r : ℕ} (small : Fin r → α → Prop) (y : α → ℝ)
    (β : α → Fin r → ℂ) (m : α → ℤ) {M N Y₀ : ℝ}
    (hM : 0 ≤ M) (hN : 0 < N) (hY : 1 ≤ Y₀)
    (hy : ∀ z ∈ S, 1 ≤ y z ∧ y z ≤ Y₀)
    (hgap : ∀ i z, z ∈ S → small i z → ∀ z', z' ∈ S → small i z' →
      z ≠ z' → y z ≤ y z' →
      ((2 / 7 : ℝ) * max 1 ‖β z i - (m z : ℂ)‖) * y z ≤ y z')
    (houtside : ∀ i z, z ∈ S → ¬small i z →
      (2 / 7 : ℝ) * max 1 ‖β z i - (m z : ℂ)‖ ≤ 1)
    (hprod : ∀ z ∈ S, M ≤ N * ∏ i, max 1 ‖β z i - (m z : ℂ)‖) :
    ∃ D : Finset α, D ⊆ S ∧ D.card ≤ r ∧
      ((2 / 7 : ℝ) ^ r * M / N) ^ (S \ D).card ≤ Y₀ ^ r := by
  exact exists_endpoint_deletion_product_bound S small y
    (fun i z ↦ (2 / 7 : ℝ) * max 1 ‖β z i - (m z : ℂ)‖)
    (by positivity) hY hy (by intro i z _; positivity) hgap houtside
    (fun z hz ↦ normalized_root_weight_row_le (β z) (m z) hN (hprod z hz))

/-- Construct normalized data from actual finite families of primitive solutions. -/
lemma exists_actual_solution_product_bound (S : Finset (ℤ × ℤ)) {r : ℕ}
    (hr : 0 < r) (α : Fin r → ℂ) {F : MvPolynomial (Fin 2) ℤ} {n : ℤ}
    (hn : n ≠ 0)
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hsolution : ∀ z ∈ S, MvPolynomial.eval ![z.1, z.2] F = n)
    (hprimitive : ∀ z ∈ S, IsCoprime z.1 z.2) {Y₀ : ℝ} (hY : 1 ≤ Y₀)
    (hy : ∀ z ∈ S, 0 < z.2 ∧ (z.2 : ℝ) ≤ Y₀)
    (hmin : ∀ p ∈ unimodularChartOrbit F, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft F) ≤ integerMahlerMeasure p) :
    ∃ D : Finset (ℤ × ℤ), D ⊆ S ∧ D.card ≤ r ∧
      ((2 / 7 : ℝ) ^ r * integerMahlerMeasure (MvPolynomial.affineChartLeft F) /
        ‖(n : ℂ)‖) ^ (S \ D).card ≤ Y₀ ^ r := by
  classical
  let : Inhabited (Fin r) := ⟨⟨0, hr⟩⟩
  have hcompletion : ∀ z : ℤ × ℤ, z ∈ S →
      ∃ b d : ℤ, z.1 * d - b * z.2 = -1 :=
    fun z hz ↦ exists_det_neg_one_completion (hprimitive z hz)
  choose! b d hdet using hcompletion
  have hprod : ∀ z ∈ S, ∏ i, rootLinearForm (α i) z.1 z.2 = 1 :=
    fun z hz ↦ solution_prod_linearForms_eq_one α hn hfactor (hsolution z hz)
  have hlarge : ∀ z : ℤ × ℤ, z ∈ S →
      ∃ j : Fin r, 1 ≤ ‖rootLinearForm (α j) z.1 z.2‖ :=
    fun z hz ↦ exists_large_rootLinearForm hr (hprod z hz)
  choose! j hj using hlarge
  let β (z : ℤ × ℤ) (i : Fin r) := solutionNormalizedRoot (α i) z.1 z.2 (b z) (d z)
  let m (z : ℤ × ℤ) : ℤ := round (β z (j z)).re
  have hm (z : ℤ × ℤ) : |(m z : ℝ) - (β z (j z)).re| ≤ 1 / 2 := by
    dsimp only [m]
    rw [abs_sub_comm]
    exact abs_sub_round _
  let small (i : Fin r) (z : ℤ × ℤ) :=
    ‖rootLinearForm (α i) z.1 z.2‖ ≤ 1 / (2 * (z.2 : ℝ))
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  apply exists_normalized_root_product_bound S small (fun z ↦ (z.2 : ℝ)) β m
    (integerMahlerMeasure_nonneg _) (norm_pos_iff.mpr hnC) hY
  · intro z hz
    exact ⟨by exact_mod_cast (hy z hz).1, (hy z hz).2⟩
  · intro i z hz _ z' hz' hsmall' hne hle
    have horder : z.2 ≤ z'.2 := by exact_mod_cast hle
    have h := solution_normalized_small_spacing α hn hfactor (hsolution z hz)
      (hprimitive z hz) (hprimitive z' hz') (hy z hz).1 horder hne
      (hdet z hz) (hj z hz) (hm z) i hsmall'
    exact (le_div_iff₀ (by exact_mod_cast (hy z hz).1 : (0 : ℝ) < z.2)).mp h
  · intro i z hz hnot
    exact (solution_normalized_outside_factor_bound α hn hfactor (hsolution z hz)
      (hy z hz).1 (hdet z hz) (hj z hz) (hm z) i (lt_of_not_ge hnot)).2
  · intro z hz
    exact mahlerMeasure_le_shifted_root_product α hfactor (hprod z hz) (hdet z hz) hmin (m z)

/-- Full-degree integer charts need no supplied root data for the finite source product. -/
lemma exists_homogeneous_solution_product_bound (S : Finset (ℤ × ℤ))
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 0 < r)
    {n : ℤ} (hn : n ≠ 0) (hcoeff : (MvPolynomial.affineChartLeft F).coeff r = n)
    (hsolution : ∀ z ∈ S, MvPolynomial.eval ![z.1, z.2] F = n)
    (hprimitive : ∀ z ∈ S, IsCoprime z.1 z.2) {Y₀ : ℝ} (hY : 1 ≤ Y₀)
    (hy : ∀ z ∈ S, 0 < z.2 ∧ (z.2 : ℝ) ≤ Y₀)
    (hmin : ∀ p ∈ unimodularChartOrbit F, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft F) ≤ integerMahlerMeasure p) :
    ∃ D : Finset (ℤ × ℤ), D ⊆ S ∧ D.card ≤ r ∧
      ((2 / 7 : ℝ) ^ r * integerMahlerMeasure (MvPolynomial.affineChartLeft F) /
        ‖(n : ℂ)‖) ^ (S \ D).card ≤ Y₀ ^ r := by
  obtain ⟨α, hfactor, _⟩ := exists_integer_binary_root_factorization hF hcoeff hn
  exact exists_actual_solution_product_bound S hr α hn hfactor hsolution hprimitive hY hy hmin

end StewartFoundation
