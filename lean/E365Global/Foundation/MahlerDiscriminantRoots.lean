/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact positive-degree root adapters

The measured quantity may be zero.
The comparison measure must be nonnegative.
Only the normalizing factor and the root degree must be positive.
-/

namespace StewartFoundation

/-- Taking a positive natural root preserves order on nonnegative reals. -/
lemma rpow_inv_nat_le_iff_le_pow {A M : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hk : 0 < k) :
    A ^ ((k : ℝ)⁻¹) ≤ M ↔ A ≤ M ^ k := by
  simpa only [Real.rpow_natCast] using
    Real.rpow_inv_le_iff_of_pos hA hM (Nat.cast_pos.mpr hk)

/-- A positive normalization gives the exact multiplied form of the root bound. -/
lemma rpow_div_inv_nat_le_iff_le_mul_pow {A B M : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hB : 0 < B) (hM : 0 ≤ M) (hk : 0 < k) :
    (A / B) ^ ((k : ℝ)⁻¹) ≤ M ↔ A ≤ B * M ^ k := by
  rw [rpow_inv_nat_le_iff_le_pow (div_nonneg hA hB.le) hM hk,
    div_le_iff₀ hB, mul_comm (M ^ k) B]

/-- An upper discriminant estimate implies the source's reciprocal-power lower bound. -/
lemma rpow_div_inv_nat_le_of_le_mul_pow {A B M : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hB : 0 < B) (hM : 0 ≤ M) (hk : 0 < k)
    (h : A ≤ B * M ^ k) : (A / B) ^ ((k : ℝ)⁻¹) ≤ M :=
  (rpow_div_inv_nat_le_iff_le_mul_pow hA hB hM hk).mpr h

end StewartFoundation
