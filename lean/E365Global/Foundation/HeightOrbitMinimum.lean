/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.HeightInfrastructure
import E365Global.Foundation.GeneralProjectiveLaws

/-!
# Choosing a least-Mahler chart in an integral unimodular orbit

The orbit uses actual homogeneous coordinate substitution.
Its affine degree is bounded by the supplied homogeneous degree.
We do not assert that substitution preserves Mahler measure.
-/

namespace StewartFoundation

lemma linearChange_identity (F : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.linearChange F 1 0 0 1 = F := by
  unfold MvPolynomial.linearChange
  have hx : (![MvPolynomial.C (1 : ℤ) * MvPolynomial.X 0 +
      MvPolynomial.C 0 * MvPolynomial.X 1,
      MvPolynomial.C 0 * MvPolynomial.X 0 +
      MvPolynomial.C 1 * MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) ℤ) = MvPolynomial.X := by
    funext i
    fin_cases i <;> simp
  rw [hx, MvPolynomial.aeval_X_left_apply]

/-- Left affine charts of integral coordinate changes with determinant `1` or `-1`. -/
def unimodularChartOrbit (F : MvPolynomial (Fin 2) ℤ) : Set (Polynomial ℤ) :=
  {p | ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
    p = MvPolynomial.affineChartLeft (MvPolynomial.linearChange F a b c d)}

lemma affineChartLeft_mem_unimodularChartOrbit (F : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.affineChartLeft F ∈ unimodularChartOrbit F := by
  refine ⟨1, 0, 0, 1, Or.inl (by norm_num), ?_⟩
  rw [linearChange_identity]

lemma unimodularChartOrbit_nonempty (F : MvPolynomial (Fin 2) ℤ) :
    (unimodularChartOrbit F).Nonempty :=
  ⟨_, affineChartLeft_mem_unimodularChartOrbit F⟩

lemma natDegree_le_of_mem_unimodularChartOrbit {F : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hF : F.IsHomogeneous n) {p : Polynomial ℤ} (hp : p ∈ unimodularChartOrbit F) :
    p.natDegree ≤ n := by
  obtain ⟨a, b, c, d, _, rfl⟩ := hp
  exact (hF.linearChange a b c d).natDegree_affineChartLeft_le

/-- Northcott gives an attained minimum on this concrete orbit. -/
lemma exists_integerMahlerMeasure_min_in_unimodularChartOrbit
    {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hF : F.IsHomogeneous n) :
    ∃ p ∈ unimodularChartOrbit F, ∀ q ∈ unimodularChartOrbit F,
      integerMahlerMeasure p ≤ integerMahlerMeasure q :=
  exists_integerMahlerMeasure_min (unimodularChartOrbit_nonempty F)
    (fun _ hp ↦ natDegree_le_of_mem_unimodularChartOrbit hF hp)

/-- Nonzero discriminant excludes the zero chart in every unimodular coordinate system. -/
lemma ne_zero_of_mem_unimodularChartOrbit_of_discr_ne_zero
    {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hF : F.IsHomogeneous n) (hn : 2 ≤ n)
    (hdiscr : MvPolynomial.fixedDegreeDiscr F n ≠ 0)
    {p : Polynomial ℤ} (hp : p ∈ unimodularChartOrbit F) : p ≠ 0 := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := hp
  intro hzero
  apply hdiscr
  rw [← hF.fixedDegreeDiscr_linearChange_of_det_eq_one_or_neg_one hn a b c d hdet]
  change Polynomial.fixedDegreeDiscr _ n = 0
  rw [hzero, Polynomial.fixedDegreeDiscr_zero hn]

/-- The nonzero-discriminant source setting has a positive attained orbit minimum. -/
lemma exists_positive_integerMahlerMeasure_min_in_unimodularChartOrbit
    {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hF : F.IsHomogeneous n) (hn : 2 ≤ n)
    (hdiscr : MvPolynomial.fixedDegreeDiscr F n ≠ 0) :
    ∃ p ∈ unimodularChartOrbit F, 1 ≤ integerMahlerMeasure p ∧
      0 < integerMahlerMeasure p ∧ ∀ q ∈ unimodularChartOrbit F,
        integerMahlerMeasure p ≤ integerMahlerMeasure q :=
  exists_positive_integerMahlerMeasure_min (unimodularChartOrbit_nonempty F)
    (fun _ hp ↦ natDegree_le_of_mem_unimodularChartOrbit hF hp)
    (fun _ hp ↦ ne_zero_of_mem_unimodularChartOrbit_of_discr_ne_zero hF hn hdiscr hp)

/-- Restrict the orbit to the specified top coefficient, as in the source's minimum choice. -/
lemma exists_integerMahlerMeasure_min_in_unimodularChartOrbit_with_coeff
    {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hF : F.IsHomogeneous n) {h : ℤ}
    (hcoeff : (MvPolynomial.affineChartLeft F).coeff n = h) :
    ∃ p ∈ unimodularChartOrbit F, p.coeff n = h ∧
      ∀ q ∈ unimodularChartOrbit F, q.coeff n = h →
        integerMahlerMeasure p ≤ integerMahlerMeasure q := by
  let S := {p ∈ unimodularChartOrbit F | p.coeff n = h}
  have hS : S.Nonempty :=
    ⟨_, affineChartLeft_mem_unimodularChartOrbit F, hcoeff⟩
  obtain ⟨p, hp, hmin⟩ := exists_integerMahlerMeasure_min hS
    (fun p hp ↦ natDegree_le_of_mem_unimodularChartOrbit hF hp.1)
  exact ⟨p, hp.1, hp.2, fun q hq hc ↦ hmin q ⟨hq, hc⟩⟩

/-- A nonzero fixed top coefficient is the actual leading coefficient. -/
lemma degree_and_leadingCoeff_eq_of_mem_unimodularChartOrbit_with_coeff
    {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hF : F.IsHomogeneous n)
    {p : Polynomial ℤ} (hp : p ∈ unimodularChartOrbit F) {h : ℤ}
    (hcoeff : p.coeff n = h) (hne : h ≠ 0) :
    p.natDegree = n ∧ p.leadingCoeff = h := by
  have hc : p.coeff n ≠ 0 := by rwa [hcoeff]
  have hdeg : p.natDegree = n := le_antisymm
    (natDegree_le_of_mem_unimodularChartOrbit hF hp)
    (Polynomial.le_natDegree_of_ne_zero hc)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff]⟩

/-- A nonzero fixed top coefficient gives a positive attained source minimum. -/
lemma exists_positive_integerMahlerMeasure_min_in_unimodularChartOrbit_with_coeff
    {F : MvPolynomial (Fin 2) ℤ} {n : ℕ} (hF : F.IsHomogeneous n) {h : ℤ}
    (hcoeff : (MvPolynomial.affineChartLeft F).coeff n = h) (hne : h ≠ 0) :
    ∃ p ∈ unimodularChartOrbit F, p.coeff n = h ∧ 1 ≤ integerMahlerMeasure p ∧
      0 < integerMahlerMeasure p ∧ ∀ q ∈ unimodularChartOrbit F, q.coeff n = h →
        integerMahlerMeasure p ≤ integerMahlerMeasure q := by
  obtain ⟨p, hp, hc, hmin⟩ :=
    exists_integerMahlerMeasure_min_in_unimodularChartOrbit_with_coeff hF hcoeff
  have hp0 : p ≠ 0 := by
    intro hzero
    apply hne
    simpa [hzero] using hc.symm
  exact ⟨p, hp, hc, one_le_integerMahlerMeasure_of_ne_zero hp0,
    integerMahlerMeasure_pos_of_ne_zero hp0, hmin⟩

end StewartFoundation
