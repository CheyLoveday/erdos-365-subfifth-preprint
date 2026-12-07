/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.HeightOrbitMinimum

/-!
# Recentring integral unimodular chart orbits

Composition is actual substitution, in the order `T_B (T_A F) = T_(A B) F`.
Orbit equality transports a selected minimum; arbitrary coordinate changes need
not preserve the Mahler measure of the selected chart.
-/

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- Substituting `B` after `A` multiplies the coordinate matrices as `A * B`. -/
lemma linearChange_comp (F : MvPolynomial (Fin 2) R) (a b c d e f g h : R) :
    linearChange (linearChange F a b c d) e f g h =
      linearChange F (a * e + b * g) (a * f + b * h)
        (c * e + d * g) (c * f + d * h) := by
  unfold linearChange
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp <;> ring

/-- Evaluation uses the same coordinate map, with no transpose or inverse. -/
lemma eval_linearChange (F : MvPolynomial (Fin 2) R) (a b c d x y : R) :
    eval ![x, y] (linearChange F a b c d) =
      eval ![a * x + b * y, c * x + d * y] F := by
  change aeval ![x, y] (aeval _ F) = aeval _ F
  rw [comp_aeval_apply]
  congr 2
  funext i
  fin_cases i <;> simp

end MvPolynomial

namespace StewartFoundation

/-- The determinant of the composed coordinate map is the product of determinants. -/
lemma det_comp_eq_mul {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (a * e + b * g) * (c * f + d * h) -
        (a * f + b * h) * (c * e + d * g) =
      (a * d - b * c) * (e * h - f * g) := by
  ring

/-- Integral determinant-one-or-minus-one matrices are closed under composition. -/
lemma det_comp_eq_one_or_neg_one (a b c d e f g h : ℤ)
    (hA : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (hB : e * h - f * g = 1 ∨ e * h - f * g = -1) :
    (a * e + b * g) * (c * f + d * h) -
        (a * f + b * h) * (c * e + d * g) = 1 ∨
      (a * e + b * g) * (c * f + d * h) -
        (a * f + b * h) * (c * e + d * g) = -1 := by
  rw [det_comp_eq_mul]
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> simp [hA, hB]

/-- The integral inverse is determinant times adjugate, including determinant `-1`. -/
lemma unimodular_inverse_det (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ((a * d - b * c) * d) * ((a * d - b * c) * a) -
        (-(a * d - b * c) * b) * (-(a * d - b * c) * c) = a * d - b * c := by
  have hs : (a * d - b * c) ^ 2 = 1 := by rcases hdet with h | h <;> simp [h]
  calc
    _ = (a * d - b * c) ^ 2 * (a * d - b * c) := by ring
    _ = a * d - b * c := by rw [hs, one_mul]

/-- Multiplying the explicit integral inverse on the left gives all four identity entries. -/
lemma unimodular_inverse_mul (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    ((a * d - b * c) * d) * a + (-(a * d - b * c) * b) * c = 1 ∧
      ((a * d - b * c) * d) * b + (-(a * d - b * c) * b) * d = 0 ∧
      (-(a * d - b * c) * c) * a + ((a * d - b * c) * a) * c = 0 ∧
      (-(a * d - b * c) * c) * b + ((a * d - b * c) * a) * d = 1 := by
  have hs : (a * d - b * c) ^ 2 = 1 := by rcases hdet with h | h <;> simp [h]
  refine ⟨?_, by ring, by ring, ?_⟩ <;> nlinarith [hs]

/-- Multiplying the explicit integral inverse on the right also gives the identity entries. -/
lemma unimodular_mul_inverse (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    a * ((a * d - b * c) * d) + b * (-(a * d - b * c) * c) = 1 ∧
      a * (-(a * d - b * c) * b) + b * ((a * d - b * c) * a) = 0 ∧
      c * ((a * d - b * c) * d) + d * (-(a * d - b * c) * c) = 0 ∧
      c * (-(a * d - b * c) * b) + d * ((a * d - b * c) * a) = 1 := by
  have hs : (a * d - b * c) ^ 2 = 1 := by rcases hdet with h | h <;> simp [h]
  refine ⟨?_, by ring, by ring, ?_⟩ <;> nlinarith [hs]

/-- Applying the inverse coordinate substitution after the original one restores the form. -/
lemma linearChange_change_inverse (F : MvPolynomial (Fin 2) ℤ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    MvPolynomial.linearChange (MvPolynomial.linearChange F a b c d)
      ((a * d - b * c) * d) (-(a * d - b * c) * b)
      (-(a * d - b * c) * c) ((a * d - b * c) * a) = F := by
  rw [MvPolynomial.linearChange_comp]
  obtain ⟨h00, h01, h10, h11⟩ := unimodular_mul_inverse a b c d hdet
  rw [h00, h01, h10, h11, linearChange_identity]

/-- The inverse followed by the original coordinate substitution also restores the form. -/
lemma linearChange_inverse_change (F : MvPolynomial (Fin 2) ℤ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    MvPolynomial.linearChange
      (MvPolynomial.linearChange F ((a * d - b * c) * d) (-(a * d - b * c) * b)
        (-(a * d - b * c) * c) ((a * d - b * c) * a)) a b c d = F := by
  rw [MvPolynomial.linearChange_comp]
  obtain ⟨h00, h01, h10, h11⟩ := unimodular_inverse_mul a b c d hdet
  rw [h00, h01, h10, h11, linearChange_identity]

/-- Recentring at any integral unimodular representative gives exactly the original chart orbit. -/
lemma unimodularChartOrbit_linearChange (F : MvPolynomial (Fin 2) ℤ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    unimodularChartOrbit (MvPolynomial.linearChange F a b c d) =
      unimodularChartOrbit F := by
  have hsubset (G : MvPolynomial (Fin 2) ℤ) (a b c d : ℤ)
      (hA : a * d - b * c = 1 ∨ a * d - b * c = -1) :
      unimodularChartOrbit (MvPolynomial.linearChange G a b c d) ⊆
        unimodularChartOrbit G := by
    rintro p ⟨e, f, g, h, hB, rfl⟩
    exact ⟨a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h,
      det_comp_eq_one_or_neg_one a b c d e f g h hA hB,
      congrArg MvPolynomial.affineChartLeft
        (MvPolynomial.linearChange_comp G a b c d e f g h)⟩
  apply Set.Subset.antisymm (hsubset F a b c d hdet)
  have hinv : ((a * d - b * c) * d) * ((a * d - b * c) * a) -
      (-(a * d - b * c) * b) * (-(a * d - b * c) * c) = 1 ∨
      ((a * d - b * c) * d) * ((a * d - b * c) * a) -
      (-(a * d - b * c) * b) * (-(a * d - b * c) * c) = -1 := by
    rwa [unimodular_inverse_det a b c d hdet]
  have h := hsubset (MvPolynomial.linearChange F a b c d)
    ((a * d - b * c) * d) (-(a * d - b * c) * b)
    (-(a * d - b * c) * c) ((a * d - b * c) * a) hinv
  rwa [linearChange_change_inverse F a b c d hdet] at h

/-- The fixed-coefficient fibers agree because the entire chart orbits agree. -/
lemma unimodularChartOrbit_with_coeff_linearChange (F : MvPolynomial (Fin 2) ℤ)
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (r : ℕ) (n : ℤ) :
    {p ∈ unimodularChartOrbit (MvPolynomial.linearChange F a b c d) | p.coeff r = n} =
      {p ∈ unimodularChartOrbit F | p.coeff r = n} := by
  rw [unimodularChartOrbit_linearChange F a b c d hdet]

/-- A chosen representative's original-orbit minimum is its own-orbit minimum. -/
lemma mahler_minimum_transport (F : MvPolynomial (Fin 2) ℤ) (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) {r : ℕ} {n : ℤ}
    (hmin : ∀ q ∈ unimodularChartOrbit F, q.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft
        (MvPolynomial.linearChange F a b c d)) ≤ integerMahlerMeasure q) :
    ∀ q ∈ unimodularChartOrbit (MvPolynomial.linearChange F a b c d), q.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft
        (MvPolynomial.linearChange F a b c d)) ≤ integerMahlerMeasure q := by
  rwa [unimodularChartOrbit_linearChange F a b c d hdet]

end StewartFoundation
