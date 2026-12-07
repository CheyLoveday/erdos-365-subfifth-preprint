import E365Global.Foundation.CorrectionExponent
import E365Global.Foundation.CorrectionFactor
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp

namespace StewartFoundation

/-- The base natural quotient is the rational floor appearing in the source. -/
theorem correctionBase_rat_floor {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ⌊(((r : ℚ) - 1) / r) * k⌋₊ = (r - 1) * k / r := by
  rw [div_mul_eq_mul_div]
  have hn : ((r : ℚ) - 1) * k = ((r - 1) * k : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
  rw [hn, Rat.natFloor_natCast_div_natCast]

/-- Combining the source's two rational summands gives the exact natural quotient. -/
theorem correctionTerm_rat_floor (j k ell : ℕ) :
    ⌊(ell : ℚ) / (((j : ℚ) + 1) * (j + 2)) + (j : ℚ) / (j + 2) * k⌋₊ =
      (ell + j * (j + 1) * k) / ((j + 1) * (j + 2)) := by
  rw [← Rat.natFloor_natCast_div_natCast]
  congr 1
  push_cast
  have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℚ) + 2 ≠ 0 := by positivity
  field_simp

/-- Since the base expression is nonnegative, its integer floor is the same quotient. -/
theorem correctionBase_int_floor {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ⌊(((r : ℚ) - 1) / r) * k⌋ = ((r - 1) * k / r : ℕ) := by
  have hsub : 0 ≤ (r : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hr)
  rw [← Int.natCast_floor_eq_floor (by positivity), correctionBase_rat_floor hr]

/-- The inner source expression is nonnegative, so ordinary floor agrees as well. -/
theorem correctionTerm_int_floor (j k ell : ℕ) :
    ⌊(ell : ℚ) / (((j : ℚ) + 1) * (j + 2)) + (j : ℚ) / (j + 2) * k⌋ =
      ((ell + j * (j + 1) * k) / ((j + 1) * (j + 2)) : ℕ) := by
  rw [← Int.natCast_floor_eq_floor (by positivity), correctionTerm_rat_floor]

/-- At a prime, factorization exponents agree with the source's p-adic valuations. -/
theorem correctionExponent_factorization_eq_padicValNat {p : ℕ} (hp : p.Prime)
    (r g D : ℕ) :
    correctionExponent r (g.factorization p) (D.factorization p) =
      correctionExponent r (padicValNat p g) (padicValNat p D) := by
  rw [Nat.factorization_def g hp, Nat.factorization_def D hp]

/-- The whole correction product therefore agrees with the prime-valuation form. -/
theorem correctionFactor_eq_padicValNat (g r D : ℕ) :
    correctionFactor g r D =
      ∏ p ∈ g.primeFactors, p ^ correctionExponent r (padicValNat p g) (padicValNat p D) := by
  unfold correctionFactor
  apply Finset.prod_congr rfl
  intro p hp
  rw [correctionExponent_factorization_eq_padicValNat (Nat.prime_of_mem_primeFactors hp)]

end StewartFoundation
