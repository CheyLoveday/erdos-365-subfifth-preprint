import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-! Recover the integral proportionality scalar in the ambient determinant
comparison from primitivity of the complementary minor vector. -/
namespace E365M1
open scoped BigOperators

/-- If no prime divides all coordinates, they admit an integral Bézout sum. -/
theorem integer_coordinates_bezout {ι : Type*} [Fintype ι] (w : ι → ℤ)
    (hprim : ∀ p : ℕ, p.Prime → ∃ i, ¬(p : ℤ) ∣ w i) :
    ∃ z : ι → ℤ, ∑ i, z i * w i = 1 := by
  let I := Ideal.span (Set.range w)
  let g := Submodule.IsPrincipal.generator I
  have hdvd (i : ι) : g ∣ w i := (Submodule.IsPrincipal.mem_iff_generator_dvd I).1
    (Ideal.subset_span (Set.mem_range_self i))
  have hg : g.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨i, hi⟩ := hprim p hp
    exact hi ((Int.natCast_dvd.mpr hpg).trans (hdvd i))
  have hone : (1 : ℤ) ∈ I := (Submodule.IsPrincipal.mem_iff_generator_dvd I).2
    (isUnit_iff_dvd_one.mp (Int.isUnit_iff_natAbs_eq.mpr hg))
  exact Ideal.mem_span_range_iff_exists_fun.mp hone

/-- A rational multiplier between integral vectors is integral when the
vector being multiplied is primitive. A divisor of every output coordinate
also divides the multiplier. -/
theorem primitive_minor_multiplier {ι : Type*} [Fintype ι] (v w : ι → ℤ) (scalar : ℚ) (d : ℤ)
    (hprim : ∀ p : ℕ, p.Prime → ∃ i, ¬(p : ℤ) ∣ w i)
    (hproportional : ∀ i, (v i : ℚ) = scalar * (w i : ℚ)) (hdiv : ∀ i, d ∣ v i) :
    ∃ a : ℤ, (a : ℚ) = scalar ∧ (∀ i, v i = a * w i) ∧ d ∣ a := by
  obtain ⟨z, hz⟩ := integer_coordinates_bezout w hprim
  let a : ℤ := ∑ i, z i * v i
  have hza : (∑ i, (z i : ℚ) * (w i : ℚ)) = 1 := by exact_mod_cast hz
  have hscalar : (a : ℚ) = scalar := by
    calc
      (a : ℚ) = ∑ i, (z i : ℚ) * (v i : ℚ) := by simp only [a, Int.cast_sum, Int.cast_mul]
      _ = scalar * ∑ i, (z i : ℚ) * (w i : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hproportional i]
        ring
      _ = scalar := by rw [hza, mul_one]
  refine ⟨a, hscalar, ?_, ?_⟩
  · intro i
    have h := hproportional i
    rw [← hscalar] at h
    exact_mod_cast h
  · apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right (hdiv i) (z i)

end E365M1
