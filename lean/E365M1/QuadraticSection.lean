import E365M1.BranchGeometry
import E365M1.TopEightPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The degree-eight square sieve uses the discriminant of the same
quadratic after fixing the source denominator. Clearing the denominator
changes this discriminant by a square and an invertible change of variable. -/
namespace E365M1
open Polynomial
noncomputable section

/-- A geometrically irreducible plane quadratic, written as a polynomial
in the second coordinate, stays irreducible over the rational function
field of the first coordinate. Its discriminant is nonsquare there. -/
theorem geometric_quadratic_fraction_discriminant (A B D : Polynomial ℂ) (hA : A ≠ 0)
    (hirr : Irreducible (C A * X^2 + C B * X + C D)) :
    ¬ IsSquare (algebraMap (Polynomial ℂ) (RatFunc ℂ) (B^2 - 4*A*D)) := by
  let P := C A * X^2 + C B * X + C D
  have hdegree : P.natDegree = 2 := by
    dsimp [P]
    rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ hA]
    calc
      (C B * X).natDegree ≤ 1 := by simpa only [pow_one] using natDegree_C_mul_X_pow_le B 1
      _ < _ := by rw [natDegree_C_mul_X_pow _ _ hA]; decide
  have hprim : P.IsPrimitive := hirr.isPrimitive (by rw [hdegree]; decide)
  let f := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hmap : Irreducible (P.map f) := hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hfA : f A ≠ 0 := fun h => hA ((IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))
    (h.trans (map_zero f).symm))
  have hn := irreducible_quadratic_discriminant (f A) (f B) (f D) hfA (by
    simpa only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C] using hmap)
  simpa only [map_sub, map_pow, map_mul, map_ofNat] using hn

def complexSection (c : ℕ → ℕ → ℤ) (j : ℕ) (d : ℤ) : Polynomial ℂ :=
  (denominatorPolynomial c j d).map (Int.castRingHom ℂ)

private theorem section_rescale (c : ℕ → ℕ → ℤ) (j : ℕ) (d : ℤ) :
    (complexSection c j d).comp (C (d : ℂ) * X) =
      C (d : ℂ)^3 * complexSection c j 1 := by
  simp [complexSection, denominatorPolynomial, Finset.sum_range_succ, add_comp, mul_comp,
    pow_comp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, ← C_pow, ← C_mul] <;> ring

/-- Rescaling the integer sieve variable by the original denominator
recovers the original discriminant times the sixth power of that denominator. -/
theorem denominator_discriminant_rescale (c : ℕ → ℕ → ℤ) (d : ℤ) :
    ((denominatorDiscriminant c d).map (Int.castRingHom ℂ)).comp (C (d : ℂ) * X) =
      (C (d : ℂ))^6 * (complexSection c 1 1^2 - 4*complexSection c 2 1*complexSection c 0 1) := by
  change (((denominatorPolynomial c 1 d ^ 2 - C 4 * denominatorPolynomial c 2 d *
    denominatorPolynomial c 0 d).map (Int.castRingHom ℂ)).comp _) = _
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, map_C, sub_comp,
    pow_comp, mul_comp, C_comp]
  change ((complexSection c 1 d).comp _)^2 - C ((4 : ℤ) : ℂ) * (complexSection c 2 d).comp _ * (complexSection c 0 d).comp _ = _
  rw [section_rescale, section_rescale, section_rescale]
  norm_num only [Int.cast_ofNat, map_ofNat]
  ring

/-- At every nonzero denominator the actual sieve polynomial has a
nonconstant odd-multiplicity part over the algebraic closure. In particular
it cannot be any scalar times a polynomial square. -/
theorem denominator_discriminant_not_scalar_square (c : ℕ → ℕ → ℤ) (d : ℤ) (hd : d ≠ 0)
    (hA : complexSection c 2 1 ≠ 0)
    (hi : Irreducible (C (complexSection c 2 1)*X^2 + C (complexSection c 1 1)*X +
      C (complexSection c 0 1))) (a : ℂ) (S : Polynomial ℂ) :
    (denominatorDiscriminant c d).map (Int.castRingHom ℂ) ≠ C a * S^2 := by
  intro he
  let f := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  let u := S.comp (C (d : ℂ) * X)
  let t : RatFunc ℂ := f (C (d : ℂ))
  have hdn : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have ht : t ≠ 0 := fun h => (C_ne_zero.mpr hdn) ((IsFractionRing.injective (Polynomial ℂ)
    (RatFunc ℂ)) (h.trans (map_zero f).symm))
  have hh := denominator_discriminant_rescale c d
  rw [he, mul_comp, pow_comp, C_comp] at hh
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  apply geometric_quadratic_fraction_discriminant _ _ _ hA hi
  refine ⟨(f (C v) * f u) / t^3, ?_⟩
  have hh' := congrArg f hh
  rw [← hv] at hh'
  simp only [map_mul, map_pow] at hh'
  change f (C v)^2 * f u^2 = t^6 * f _ at hh'
  change f _ = (f (C v) * f u / t^3) * (f (C v) * f u / t^3)
  field_simp [ht]
  linear_combination -hh'

end
end E365M1
