/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Nonzero polynomial discriminants and separability

For a polynomial of positive degree over a field, its discriminant is nonzero exactly when
the polynomial is separable. The proof permits arbitrary characteristic: the derivative's
degree can be smaller than the polynomial's degree minus one.
-/

@[expose] public section

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}

/-- A positive-degree polynomial over a field has nonzero discriminant exactly when it is
separable. -/
lemma discr_ne_zero_iff_separable (hf : 0 < f.natDegree) : f.discr ≠ 0 ↔ f.Separable := by
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hpad : resultant f f.derivative f.natDegree (f.natDegree - 1) =
      f.leadingCoeff ^ (f.natDegree - 1 - f.derivative.natDegree) *
        resultant f f.derivative := by
    simpa only [Nat.add_sub_of_le (natDegree_derivative_le f), coeff_natDegree] using
      resultant_add_right_deg f f.derivative f.natDegree f.derivative.natDegree
        (f.natDegree - 1 - f.derivative.natDegree) le_rfl
  have hpad_zero : resultant f f.derivative f.natDegree (f.natDegree - 1) = 0 ↔
      resultant f f.derivative = 0 := by
    rw [hpad]
    simp [hlc]
  have hdisc_zero : resultant f f.derivative f.natDegree (f.natDegree - 1) = 0 ↔
      f.discr = 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hf)]
    simp [hlc]
  rw [ne_eq, ← hdisc_zero, hpad_zero, resultant_eq_zero_iff]
  simp [hf0, separable_def]

end Polynomial
