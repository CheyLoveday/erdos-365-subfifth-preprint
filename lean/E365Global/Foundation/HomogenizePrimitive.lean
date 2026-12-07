import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.RingTheory.Polynomial.Content

open Polynomial

namespace StewartFoundation

/-- Homogenization preserves the condition that all constant divisors are units. -/
theorem primitive_homogenize_iff {R : Type*} [CommSemiring R] {p : R[X]} {n : ℕ}
    (hn : p.natDegree ≤ n) :
    (∀ r : R, MvPolynomial.C r ∣ p.homogenize n → IsUnit r) ↔ p.IsPrimitive := by
  -- Transfer each constant divisor, then unfold the existing primitive predicate.
  have transfer (r : R) : MvPolynomial.C r ∣ p.homogenize n ↔ C r ∣ p := by
    constructor
    · intro h
      simpa [aeval_homogenize_X_one p hn] using
        _root_.map_dvd (MvPolynomial.aeval ![(X : R[X]), 1]) h
    · rintro ⟨q, rfl⟩
      rw [homogenize_C_mul]
      exact dvd_mul_right _ _
  simp only [Polynomial.IsPrimitive, transfer]

/-- For an integral polynomial, this is precisely the content-one condition. -/
theorem content_one_homogenize_iff {p : ℤ[X]} {n : ℕ} (hn : p.natDegree ≤ n) :
    (∀ r : ℤ, MvPolynomial.C r ∣ p.homogenize n → IsUnit r) ↔ p.content = 1 := by
  -- Use Mathlib's normalized content convention.
  rw [primitive_homogenize_iff hn, Polynomial.isPrimitive_iff_content_eq_one]

end StewartFoundation
