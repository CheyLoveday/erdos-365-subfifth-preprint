/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.LinearChangeOrbit
import E365Global.Foundation.NormalizedProductCounting
import E365Global.Foundation.UnimodularSolutions

/-!
# Actual minimum-Mahler representatives

Choose an actual integral coordinate change before choosing a solution family.
Recenter the fixed-coefficient minimum on the representative's own orbit.
The height hypotheses below are in the representative's coordinates.
-/

namespace MvPolynomial.IsHomogeneous

variable {R : Type*} [CommRing R] {F : MvPolynomial (Fin 2) R} {r : ℕ}

/-- The supplied top coefficient is evaluation on the first coordinate axis. -/
lemma coeff_affineChartLeft_eq_eval_one_zero (hF : F.IsHomogeneous r) :
    (MvPolynomial.affineChartLeft F).coeff r = MvPolynomial.eval ![1, 0] F := by
  conv_rhs => rw [← hF.homogenize_affineChartLeft]
  symm
  change MvPolynomial.eval₂ (RingHom.id R) ![1,0] ((MvPolynomial.affineChartLeft F).homogenize r) = _
  unfold Polynomial.homogenize
  rw [MvPolynomial.eval₂_sum,Finset.sum_eq_single (r,0)]
  · simp [MvPolynomial.eval₂_monomial,Finsupp.prod_fintype,Fin.prod_univ_two]
  · intro kl hkl hne
    have hsum := Finset.mem_antidiagonal.mp hkl
    have hl : kl.2 ≠ 0 := by intro h; apply hne; ext <;> simp_all
    simp [MvPolynomial.eval₂_monomial,Finsupp.prod_fintype,Fin.prod_univ_two,zero_pow hl]
  · simp

/-- The transformed top coefficient is the value at the first matrix column. -/
lemma coeff_affineChartLeft_linearChange (hF : F.IsHomogeneous r) (a b c d : R) :
    (MvPolynomial.affineChartLeft (MvPolynomial.linearChange F a b c d)).coeff r =
      MvPolynomial.eval ![a, c] F := by
  rw [(hF.linearChange a b c d).coeff_affineChartLeft_eq_eval_one_zero,
    MvPolynomial.eval_linearChange]
  simp

end MvPolynomial.IsHomogeneous

namespace StewartFoundation

/-- The complete fixed-coefficient minimum assertion, with both orbit bases visible. -/
def MinimumMahlerRepresentative (F G : MvPolynomial (Fin 2) ℤ) (r : ℕ) (n : ℤ) : Prop :=
  G.IsHomogeneous r ∧
  (MvPolynomial.affineChartLeft G).coeff r = n ∧
  (MvPolynomial.affineChartLeft G).natDegree = r ∧
  (MvPolynomial.affineChartLeft G).leadingCoeff = n ∧
  1 ≤ integerMahlerMeasure (MvPolynomial.affineChartLeft G) ∧
  0 < integerMahlerMeasure (MvPolynomial.affineChartLeft G) ∧
  (∀ p ∈ unimodularChartOrbit F, p.coeff r = n →
    integerMahlerMeasure (MvPolynomial.affineChartLeft G) ≤ integerMahlerMeasure p) ∧
  (∀ p ∈ unimodularChartOrbit G, p.coeff r = n →
    integerMahlerMeasure (MvPolynomial.affineChartLeft G) ≤ integerMahlerMeasure p)

/-- A primitive represented value supplies the required nonempty coefficient fiber. -/
lemma unimodularChartOrbit_with_coeff_nonempty_of_primitive_value
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r)
    {x y n : ℤ} (hprimitive : IsCoprime x y)
    (hvalue : MvPolynomial.eval ![x, y] F = n) :
    {p ∈ unimodularChartOrbit F | p.coeff r = n}.Nonempty := by
  obtain ⟨b, d, hdet⟩ := exists_det_neg_one_completion hprimitive
  refine ⟨MvPolynomial.affineChartLeft (MvPolynomial.linearChange F x b y d),
    ⟨x, b, y, d, Or.inr hdet, rfl⟩, ?_⟩
  rw [hF.coeff_affineChartLeft_linearChange, hvalue]

/-- An attained polynomial minimum comes from a genuine integral unimodular matrix. -/
lemma exists_minimumMahlerRepresentative {F : MvPolynomial (Fin 2) ℤ} {r : ℕ}
    (hF : F.IsHomogeneous r) {n : ℤ} (hn : n ≠ 0)
    (hS : {p ∈ unimodularChartOrbit F | p.coeff r = n}.Nonempty) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n := by
  obtain ⟨p, hp, hmin⟩ := exists_integerMahlerMeasure_min hS
    (fun p hp ↦ natDegree_le_of_mem_unimodularChartOrbit hF hp.1)
  have hdeg := degree_and_leadingCoeff_eq_of_mem_unimodularChartOrbit_with_coeff
    hF hp.1 hp.2 hn
  have hp0 : p ≠ 0 := by
    intro hz
    apply hn
    simpa [hz] using hp.2.symm
  obtain ⟨a, b, c, d, hdet, heq⟩ := hp.1
  have hm : ∀ q ∈ unimodularChartOrbit F, q.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft
        (MvPolynomial.linearChange F a b c d)) ≤ integerMahlerMeasure q := by
    intro q hq hc
    rw [← heq]
    exact hmin q ⟨hq, hc⟩
  refine ⟨a, b, c, d, hdet, hF.linearChange a b c d, ?_, ?_, ?_, ?_, ?_, hm, ?_⟩
  · rw [← heq]; exact hp.2
  · rw [← heq]; exact hdeg.1
  · rw [← heq]; exact hdeg.2
  · rw [← heq]; exact one_le_integerMahlerMeasure_of_ne_zero hp0
  · rw [← heq]; exact integerMahlerMeasure_pos_of_ne_zero hp0
  · exact mahler_minimum_transport F a b c d hdet hm

/-- The original chart's coefficient is a sufficient input adapter. -/
lemma exists_minimumMahlerRepresentative_of_coeff {F : MvPolynomial (Fin 2) ℤ}
    {r : ℕ} (hF : F.IsHomogeneous r) {n : ℤ} (hn : n ≠ 0)
    (hcoeff : (MvPolynomial.affineChartLeft F).coeff r = n) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n :=
  exists_minimumMahlerRepresentative hF hn
    ⟨_, affineChartLeft_mem_unimodularChartOrbit F, hcoeff⟩

/-- A primitive represented value works even when the original top coefficient differs. -/
lemma exists_minimumMahlerRepresentative_of_primitive_value
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r)
    {x y n : ℤ} (hn : n ≠ 0) (hprimitive : IsCoprime x y)
    (hvalue : MvPolynomial.eval ![x, y] F = n) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n :=
  exists_minimumMahlerRepresentative hF hn
    (unimodularChartOrbit_with_coeff_nonempty_of_primitive_value hF hprimitive hvalue)

/-- Actual polynomial evaluation is the existing pair-equivalence pullback. -/
lemma eval_linearChange_eq_comp_unimodularPairEquiv (F : MvPolynomial (Fin 2) ℤ)
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (fun z : ℤ × ℤ ↦ MvPolynomial.eval ![z.1, z.2]
      (MvPolynomial.linearChange F a b c d)) =
    (fun z : ℤ × ℤ ↦ MvPolynomial.eval ![z.1, z.2] F) ∘
      Int.unimodularPairEquiv a b c d hdet := by
  funext z
  simpa only [Function.comp_apply, Int.unimodularPairEquiv,
    unimodularPairEquiv_apply] using MvPolynomial.eval_linearChange F a b c d z.1 z.2

/-- The actual changed polynomial has the same primitive solutions up to equivalence. -/
noncomputable def linearChangePrimitiveSolutionsEquiv (F : MvPolynomial (Fin 2) ℤ)
    (n a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    primitiveSolutions (fun z ↦ MvPolynomial.eval ![z.1, z.2]
      (MvPolynomial.linearChange F a b c d)) n ≃
      primitiveSolutions (fun z ↦ MvPolynomial.eval ![z.1, z.2] F) n := by
  rw [eval_linearChange_eq_comp_unimodularPairEquiv F a b c d hdet]
  exact unimodularSolutionsEquiv _ n a b c d hdet

/-- Finiteness transports independently of any cardinality convention. -/
lemma primitiveSolutions_linearChange_finite_iff (F : MvPolynomial (Fin 2) ℤ)
    (n a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (primitiveSolutions (fun z ↦ MvPolynomial.eval ![z.1, z.2]
      (MvPolynomial.linearChange F a b c d)) n).Finite ↔
      (primitiveSolutions (fun z ↦ MvPolynomial.eval ![z.1, z.2] F) n).Finite := by
  rw [eval_linearChange_eq_comp_unimodularPairEquiv F a b c d hdet]
  exact primitiveSolutions_unimodular_finite_iff _ n a b c d hdet

/-- Equality of natural cardinalities does not assert finiteness. -/
lemma primitiveSolutions_linearChange_ncard_eq (F : MvPolynomial (Fin 2) ℤ)
    (n a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (primitiveSolutions (fun z ↦ MvPolynomial.eval ![z.1, z.2]
      (MvPolynomial.linearChange F a b c d)) n).ncard =
      (primitiveSolutions (fun z ↦ MvPolynomial.eval ![z.1, z.2] F) n).ncard :=
  Set.ncard_congr' (linearChangePrimitiveSolutionsEquiv F n a b c d hdet)

/-- Extended cardinality transports the infinite case too. -/
lemma primitiveSolutions_linearChange_encard_eq (F : MvPolynomial (Fin 2) ℤ)
    (n a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (primitiveSolutions (fun z ↦ MvPolynomial.eval ![z.1, z.2]
      (MvPolynomial.linearChange F a b c d)) n).encard =
      (primitiveSolutions (fun z ↦ MvPolynomial.eval ![z.1, z.2] F) n).encard :=
  Set.encard_congr (linearChangePrimitiveSolutionsEquiv F n a b c d hdet)

/-- In degree at least two the chosen representative retains the supplied discriminant. -/
lemma exists_minimumMahlerRepresentative_preserving_discr
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 2 ≤ r)
    {n : ℤ} (hn : n ≠ 0)
    (hS : {p ∈ unimodularChartOrbit F | p.coeff r = n}.Nonempty) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) r =
        MvPolynomial.fixedDegreeDiscr F r := by
  obtain ⟨a, b, c, d, hdet, hrep⟩ := exists_minimumMahlerRepresentative hF hn hS
  exact ⟨a, b, c, d, hdet, hrep,
    hF.fixedDegreeDiscr_linearChange_of_det_eq_one_or_neg_one hr a b c d hdet⟩

/-- The representative is fixed before every subsequent finite solution family. -/
lemma exists_minimumMahlerRepresentative_product_bound
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 0 < r)
    {n : ℤ} (hn : n ≠ 0)
    (hS : {p ∈ unimodularChartOrbit F | p.coeff r = n}.Nonempty) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      ∀ S : Finset (ℤ × ℤ),
        (∀ z ∈ S, MvPolynomial.eval ![z.1, z.2] (MvPolynomial.linearChange F a b c d) = n) →
        (∀ z ∈ S, IsCoprime z.1 z.2) →
        ∀ Y₀ : ℝ, 1 ≤ Y₀ → (∀ z ∈ S, 0 < z.2 ∧ (z.2 : ℝ) ≤ Y₀) →
        ∃ D : Finset (ℤ × ℤ), D ⊆ S ∧ D.card ≤ r ∧
          ((2 / 7 : ℝ) ^ r * integerMahlerMeasure (MvPolynomial.affineChartLeft
            (MvPolynomial.linearChange F a b c d)) / ‖(n : ℂ)‖) ^ (S \ D).card ≤ Y₀ ^ r := by
  obtain ⟨a, b, c, d, hdet, hrep⟩ := exists_minimumMahlerRepresentative hF hn hS
  refine ⟨a, b, c, d, hdet, hrep, ?_⟩
  intro S hsol hprim Y₀ hY hy
  exact exists_homogeneous_solution_product_bound S hrep.1 hr hn hrep.2.1
    hsol hprim hY hy hrep.2.2.2.2.2.2.2

/-- Initial coefficient input, with no minimum or normalized root data supplied. -/
lemma exists_minimumMahlerRepresentative_product_bound_of_coeff
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 0 < r)
    {n : ℤ} (hn : n ≠ 0) (hcoeff : (MvPolynomial.affineChartLeft F).coeff r = n) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      ∀ S : Finset (ℤ × ℤ),
        (∀ z ∈ S, MvPolynomial.eval ![z.1, z.2] (MvPolynomial.linearChange F a b c d) = n) →
        (∀ z ∈ S, IsCoprime z.1 z.2) →
        ∀ Y₀ : ℝ, 1 ≤ Y₀ → (∀ z ∈ S, 0 < z.2 ∧ (z.2 : ℝ) ≤ Y₀) →
        ∃ D : Finset (ℤ × ℤ), D ⊆ S ∧ D.card ≤ r ∧
          ((2 / 7 : ℝ) ^ r * integerMahlerMeasure (MvPolynomial.affineChartLeft
            (MvPolynomial.linearChange F a b c d)) / ‖(n : ℂ)‖) ^ (S \ D).card ≤ Y₀ ^ r :=
  exists_minimumMahlerRepresentative_product_bound hF hr hn
    ⟨_, affineChartLeft_mem_unimodularChartOrbit F, hcoeff⟩

/-- A primitive value input, with all family heights in the chosen representative coordinates. -/
lemma exists_minimumMahlerRepresentative_product_bound_of_primitive_value
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 0 < r)
    {x y n : ℤ} (hn : n ≠ 0) (hprimitive : IsCoprime x y)
    (hvalue : MvPolynomial.eval ![x, y] F = n) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      ∀ S : Finset (ℤ × ℤ),
        (∀ z ∈ S, MvPolynomial.eval ![z.1, z.2] (MvPolynomial.linearChange F a b c d) = n) →
        (∀ z ∈ S, IsCoprime z.1 z.2) →
        ∀ Y₀ : ℝ, 1 ≤ Y₀ → (∀ z ∈ S, 0 < z.2 ∧ (z.2 : ℝ) ≤ Y₀) →
        ∃ D : Finset (ℤ × ℤ), D ⊆ S ∧ D.card ≤ r ∧
          ((2 / 7 : ℝ) ^ r * integerMahlerMeasure (MvPolynomial.affineChartLeft
            (MvPolynomial.linearChange F a b c d)) / ‖(n : ℂ)‖) ^ (S \ D).card ≤ Y₀ ^ r :=
  exists_minimumMahlerRepresentative_product_bound hF hr hn
    (unimodularChartOrbit_with_coeff_nonempty_of_primitive_value hF hprimitive hvalue)

end StewartFoundation
