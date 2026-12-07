/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import E365Global.Foundation.PrimitivePair

/-!
# Unimodular changes of coordinates on pairs

A two-by-two matrix with unit determinant gives an equivalence on pairs over a
commutative ring. This equivalence preserves coprimality, and its explicit inverse
is the adjugate matrix multiplied by the inverse determinant.
-/

@[expose] public section

section CommRing

variable {R : Type*} [CommRing R]

/-- The equivalence on pairs induced by a two-by-two matrix with unit determinant. -/
noncomputable def unimodularPairEquiv (a b c d : R) (hdet : IsUnit (a * d - b * c)) :
    R × R ≃ R × R := by
  let s : R := ↑hdet.unit⁻¹
  have hs : s * (a * d - b * c) = 1 := by
    simpa only [hdet.unit_spec] using Units.inv_mul hdet.unit
  exact
    { toFun := fun p ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)
      invFun := fun p ↦ (s * (d * p.1 - b * p.2), s * (a * p.2 - c * p.1))
      left_inv := fun p ↦ by
        apply Prod.ext
        · change s * (d * (a * p.1 + b * p.2) - b * (c * p.1 + d * p.2)) = p.1
          calc
            _ = (s * (a * d - b * c)) * p.1 := by ring
            _ = p.1 := by rw [hs, one_mul]
        · change s * (a * (c * p.1 + d * p.2) - c * (a * p.1 + b * p.2)) = p.2
          calc
            _ = (s * (a * d - b * c)) * p.2 := by ring
            _ = p.2 := by rw [hs, one_mul]
      right_inv := fun p ↦ by
        apply Prod.ext
        · change a * (s * (d * p.1 - b * p.2)) + b * (s * (a * p.2 - c * p.1)) = p.1
          calc
            _ = (s * (a * d - b * c)) * p.1 := by ring
            _ = p.1 := by rw [hs, one_mul]
        · change c * (s * (d * p.1 - b * p.2)) + d * (s * (a * p.2 - c * p.1)) = p.2
          calc
            _ = (s * (a * d - b * c)) * p.2 := by ring
            _ = p.2 := by rw [hs, one_mul] }

@[simp]
lemma unimodularPairEquiv_apply (a b c d : R) (hdet : IsUnit (a * d - b * c)) (p : R × R) :
    unimodularPairEquiv a b c d hdet p =
      (a * p.1 + b * p.2, c * p.1 + d * p.2) :=
  rfl

@[simp]
lemma unimodularPairEquiv_symm_apply (a b c d : R)
    (hdet : IsUnit (a * d - b * c)) (p : R × R) :
    (unimodularPairEquiv a b c d hdet).symm p =
      (↑hdet.unit⁻¹ * (d * p.1 - b * p.2), ↑hdet.unit⁻¹ * (a * p.2 - c * p.1)) :=
  rfl

/-- A unimodular equivalence preserves coprimality of the two coordinates. -/
lemma unimodularPairEquiv_isCoprime_iff (a b c d : R)
    (hdet : IsUnit (a * d - b * c)) (p : R × R) :
    IsCoprime (unimodularPairEquiv a b c d hdet p).1
      (unimodularPairEquiv a b c d hdet p).2 ↔ IsCoprime p.1 p.2 :=
  isCoprime_linear_combination_iff hdet

end CommRing

namespace Int

/-- The integral pair equivalence associated to a determinant `1` or `-1` matrix. -/
noncomputable def unimodularPairEquiv (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) : ℤ × ℤ ≃ ℤ × ℤ :=
  _root_.unimodularPairEquiv a b c d (Int.isUnit_iff.mpr hdet)

/-- Integral unimodular changes of coordinates preserve coprimality. -/
lemma unimodularPairEquiv_isCoprime_iff (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) (p : ℤ × ℤ) :
    IsCoprime (Int.unimodularPairEquiv a b c d hdet p).1
      (Int.unimodularPairEquiv a b c d hdet p).2 ↔ IsCoprime p.1 p.2 :=
  _root_.unimodularPairEquiv_isCoprime_iff a b c d (Int.isUnit_iff.mpr hdet) p

/-- Integral unimodular changes of coordinates preserve primitive pairs. -/
lemma unimodularPairEquiv_gcd_eq_one_iff (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) (p : ℤ × ℤ) :
    Int.gcd (Int.unimodularPairEquiv a b c d hdet p).1
      (Int.unimodularPairEquiv a b c d hdet p).2 = 1 ↔ Int.gcd p.1 p.2 = 1 := by
  simpa only [← Int.isCoprime_iff_gcd_eq_one] using
    Int.unimodularPairEquiv_isCoprime_iff a b c d hdet p

end Int
