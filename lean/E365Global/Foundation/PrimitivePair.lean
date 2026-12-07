/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Coprime pairs under changes of coordinates

A two-by-two change of coordinates with unit determinant preserves `IsCoprime`.
The proof uses explicit Bézout coefficients and applies to every commutative ring.
-/

@[expose] public section

section CommSemiring

variable {R : Type*} [CommSemiring R] {a b c d x y : R}

/-- If two linear combinations of a pair are coprime, the original pair is coprime. -/
lemma IsCoprime.of_linear_combination
    (h : IsCoprime (a * x + b * y) (c * x + d * y)) : IsCoprime x y := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * a + v * c, u * b + v * d, ?_⟩
  calc
    (u * a + v * c) * x + (u * b + v * d) * y =
        u * (a * x + b * y) + v * (c * x + d * y) := by ring
    _ = 1 := huv

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] {a b c d x y : R}

/-- A change of coordinates with unit determinant preserves coprimality. -/
lemma IsCoprime.linear_combination_of_isUnit_det (h : IsCoprime x y)
    (hdet : IsUnit (a * d - b * c)) :
    IsCoprime (a * x + b * y) (c * x + d * y) := by
  obtain ⟨s, hs⟩ := isUnit_iff_exists_inv'.mp hdet
  obtain ⟨u, v, huv⟩ := h
  refine ⟨s * (u * d - v * c), s * (v * a - u * b), ?_⟩
  calc
    s * (u * d - v * c) * (a * x + b * y) +
        s * (v * a - u * b) * (c * x + d * y) =
        (s * (a * d - b * c)) * (u * x + v * y) := by ring
    _ = 1 := by rw [hs, huv, mul_one]

/-- A two-by-two change of coordinates with unit determinant preserves a coprime pair. -/
lemma isCoprime_linear_combination_iff (hdet : IsUnit (a * d - b * c)) :
    IsCoprime (a * x + b * y) (c * x + d * y) ↔ IsCoprime x y :=
  ⟨IsCoprime.of_linear_combination, fun h ↦ h.linear_combination_of_isUnit_det hdet⟩

end CommRing

namespace Int

variable {a b c d x y : ℤ}

/-- An integral change of coordinates with determinant `1` or `-1` preserves coprimality. -/
lemma isCoprime_linear_combination_iff (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    IsCoprime (a * x + b * y) (c * x + d * y) ↔ IsCoprime x y :=
  _root_.isCoprime_linear_combination_iff (Int.isUnit_iff.mpr hdet)

/-- An integral change of coordinates with determinant `1` or `-1` preserves primitive pairs. -/
lemma gcd_linear_combination_eq_one_iff
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    Int.gcd (a * x + b * y) (c * x + d * y) = 1 ↔ Int.gcd x y = 1 := by
  simpa only [← Int.isCoprime_iff_gcd_eq_one] using
    Int.isCoprime_linear_combination_iff (x := x) (y := y) hdet

end Int
