/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.CorrectionExponent
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The integral correction factor

`correctionFactor g r D` is the product of the prime-power correction factors over
the distinct prime divisors of `g`. For Stewart's source interpretation, `g` is
positive and `D` is the positive absolute value of the nonzero discriminant.

The definition is total over natural numbers. The divisibility theorems below
also hold at zero, using Mathlib's totalized factorization convention; this does
not give zero the source's finite discriminant valuation interpretation.
-/

namespace StewartFoundation

/-- Stewart's correction factor, with `D` representing the absolute discriminant. -/
def correctionFactor (g r D : ℕ) : ℕ :=
  ∏ p ∈ g.primeFactors, p ^ correctionExponent r (g.factorization p) (D.factorization p)

private noncomputable def correctionExponents (g r D : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset g.primeFactors
    (fun p ↦ correctionExponent r (g.factorization p) (D.factorization p)) (by
      intro p ht
      have hk : g.factorization p ≠ 0 := by
        intro hk
        apply ht
        simp only [hk, correctionExponent_zero_k]
      simpa only [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hk)

private theorem correctionFactor_eq_prod_exponents (g r D : ℕ) :
    correctionFactor g r D = (correctionExponents g r D).prod (· ^ ·) := by
  unfold correctionExponents correctionFactor
  symm
  exact Finsupp.prod_onFinset _ _ _ _ (by simp)

private theorem correctionFactor_pow_eq_prod_exponents (g r D m : ℕ) :
    correctionFactor g r D ^ m =
      ((correctionExponents g r D).mapRange (fun n ↦ n * m) (by simp)).prod (· ^ ·) := by
  rw [correctionFactor_eq_prod_exponents, Finsupp.prod_mapRange_index (by simp)]
  simp only [Finsupp.prod, pow_mul, Finset.prod_pow]

private theorem correctionExponent_le_level {r : ℕ} (hr : 2 ≤ r) (k ell : ℕ) :
    correctionExponent r k ell ≤ k := by
  by_cases hk : k = 0
  · simp only [hk, correctionExponent_zero_k, le_refl]
  · exact (correctionExponent_lt_k hr (Nat.pos_of_ne_zero hk) ell).le

/-- The correction factor is positive, including the empty-prime-product cases. -/
theorem correctionFactor_pos (g r D : ℕ) : 0 < correctionFactor g r D := by
  unfold correctionFactor
  apply Nat.pos_of_ne_zero
  exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

@[simp]
theorem correctionFactor_one (r D : ℕ) : correctionFactor 1 r D = 1 := by
  simp [correctionFactor]

@[simp]
theorem correctionFactor_zero (r D : ℕ) : correctionFactor 0 r D = 1 := by
  simp [correctionFactor]

/-- The correction factor divides its modulus. -/
theorem correctionFactor_dvd {r : ℕ} (hr : 2 ≤ r) (g D : ℕ) :
    correctionFactor g r D ∣ g := by
  rw [correctionFactor_eq_prod_exponents]
  apply Nat.prod_pow_dvd_of_le_factorization
  intro p
  exact correctionExponent_le_level hr (g.factorization p) (D.factorization p)

/-- The square of the correction factor divides the absolute discriminant. -/
theorem correctionFactor_sq_dvd {r : ℕ} (hr : 2 ≤ r) (g D : ℕ) :
    correctionFactor g r D ^ 2 ∣ D := by
  have hle : correctionExponents g r D + correctionExponents g r D ≤ D.factorization := by
    intro p
    change correctionExponent r (g.factorization p) (D.factorization p) +
        correctionExponent r (g.factorization p) (D.factorization p) ≤ D.factorization p
    have hhalf := correctionExponent_le_half hr (g.factorization p) (D.factorization p)
    omega
  have hprod := Nat.prod_pow_dvd_of_le_factorization hle
  rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    ← correctionFactor_eq_prod_exponents, ← pow_two] at hprod
  exact hprod

/-- The square correction divides the gcd used in Stewart's first correction-factor bound. -/
theorem correctionFactor_sq_dvd_gcd {r : ℕ} (hr : 2 ≤ r) (g D : ℕ) :
    correctionFactor g r D ^ 2 ∣ Nat.gcd D (g ^ 2) :=
  Nat.dvd_gcd (correctionFactor_sq_dvd hr g D)
    (pow_dvd_pow_of_dvd (correctionFactor_dvd hr g D) 2)

/-- The integer-power form of Stewart's second correction-factor bound. -/
theorem correctionFactor_pow_degree_dvd {r : ℕ} (hr : 2 ≤ r) (g D : ℕ) :
    correctionFactor g r D ^ (r * (r - 1)) ∣ g ^ ((r - 2) * (r - 1)) * D := by
  by_cases htgt : g ^ ((r - 2) * (r - 1)) * D = 0
  · simp only [htgt, dvd_zero]
  have hgpow : g ^ ((r - 2) * (r - 1)) ≠ 0 := left_ne_zero_of_mul htgt
  have hD : D ≠ 0 := right_ne_zero_of_mul htgt
  rw [correctionFactor_pow_eq_prod_exponents]
  apply Nat.prod_pow_dvd_of_le_factorization
  intro p
  change correctionExponent r (g.factorization p) (D.factorization p) * (r * (r - 1)) ≤
    (g ^ ((r - 2) * (r - 1)) * D).factorization p
  rw [Nat.factorization_mul hgpow hD, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  simpa only [Nat.add_comm] using
    correctionExponent_mul_degree_le hr (g.factorization p) (D.factorization p)

/-- A modulus coprime to the discriminant has correction factor one. -/
theorem correctionFactor_eq_one_of_coprime {r g D : ℕ} (hr : 2 ≤ r)
    (hcop : Nat.Coprime g D) : correctionFactor g r D = 1 := by
  apply Nat.eq_one_of_dvd_coprimes hcop (correctionFactor_dvd hr g D)
  exact (dvd_pow_self (correctionFactor g r D) (by decide : 2 ≠ 0)).trans
    (correctionFactor_sq_dvd hr g D)

end StewartFoundation
