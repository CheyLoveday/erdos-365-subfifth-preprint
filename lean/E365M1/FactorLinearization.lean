import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The coefficient-space derivative of multiplying two coprime factors.
The first factor is monic and its perturbation has smaller degree.
The second factor only needs an upper degree bound. -/

namespace E365M1
open Polynomial

theorem coprime_factor_linearization {K : Type*} [Field K] (P Q T : Polynomial K)
    (b : ℕ) (hP : P.Monic) (hP' : 0 < P.natDegree) (hQ : Q.natDegree ≤ b)
    (hcop : IsCoprime P Q) (hT : T.natDegree ≤ P.natDegree + b) :
    ∃! pair : Polynomial K × Polynomial K,
      pair.1.natDegree < P.natDegree ∧ pair.2.natDegree ≤ b ∧
      pair.1 * Q + P * pair.2 = T := by
  have hcop' := hcop
  obtain ⟨A, B, hAB⟩ := hcop'
  have hP1 : P ≠ 1 := by
    intro h
    simp [h] at hP'
  let U := (B*T) %ₘ P
  have hU : U.natDegree < P.natDegree := natDegree_modByMonic_lt _ hP hP1
  have hdiv : P ∣ T-U*Q := by
    refine ⟨A*T + ((B*T)/ₘ P)*Q, ?_⟩
    have hdivalg := modByMonic_add_div (B*T) P
    change U + P * ((B*T)/ₘ P) = B*T at hdivalg
    calc
      T-U*Q = (A*P+B*Q)*T-U*Q := by rw [hAB, one_mul]
      _ = P*(A*T) + ((B*T)-U)*Q := by ring
      _ = _ := by
        rw [show B*T-U = P*((B*T)/ₘ P) by linear_combination -hdivalg]
        ring
  obtain ⟨V, hV⟩ := hdiv
  have hTV : (T-U*Q).natDegree ≤ P.natDegree+b := by
    exact (natDegree_sub_le_of_le hT (natDegree_mul_le_of_le hU.le hQ)).trans
      (max_le le_rfl le_rfl)
  have hVd : V.natDegree ≤ b := by
    by_cases h0 : V = 0
    · simp [h0]
    rw [hV, natDegree_mul hP.ne_zero h0] at hTV
    omega
  have heq : U*Q+P*V = T := by rw [← hV]; ring
  refine ⟨(U,V), ⟨hU,hVd,heq⟩, ?_⟩
  rintro ⟨U', V'⟩ ⟨hU', _, heq'⟩
  change U'*Q+P*V' = T at heq'
  change U'.natDegree < P.natDegree at hU'
  have hUeq : U' = U := by
    have hdiff : P ∣ (U'-U)*Q := by
      refine ⟨V-V', ?_⟩
      linear_combination heq' - heq
    have hd := hcop.dvd_of_dvd_mul_right hdiff
    by_contra hne
    have hle := natDegree_le_of_dvd hd (sub_ne_zero.mpr hne)
    exact hle.not_gt ((natDegree_sub_le U' U).trans_lt (max_lt hU' hU))
  subst U'
  have hVeq : V' = V := by
    have h : P*(V'-V) = 0 := by linear_combination heq' - heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hP.ne_zero)
  simp [hVeq]

/-- The local root cluster starts with the factor `X^m`. Its coprimality
with the other factor follows from the other factor's nonzero seed value. -/
theorem seed_factor_linearization {K : Type*} [Field K] (Q T : Polynomial K)
    (m b : ℕ) (hm : 0 < m) (hQ : Q.natDegree ≤ b) (hQ0 : Q.eval 0 ≠ 0)
    (hT : T.natDegree ≤ m+b) :
    ∃! pair : Polynomial K × Polynomial K,
      pair.1.natDegree < m ∧ pair.2.natDegree ≤ b ∧
      pair.1 * Q + X^m * pair.2 = T := by
  have hcop : IsCoprime (X : Polynomial K) Q := by
    have hx := modByMonic_add_div Q X
    rw [modByMonic_X] at hx
    let c := C ((Q.eval 0)⁻¹)
    refine ⟨-c*(Q/ₘ X), c, ?_⟩
    have hc : c * C (Q.eval 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hQ0, C_1]
    have hcx := congrArg (fun f : Polynomial K => c*f) hx
    linear_combination hc - hcx
  simpa only [natDegree_X_pow] using coprime_factor_linearization (X^m) Q T b
    ((monic_X : Monic (X : Polynomial K)).pow m)
    (by simpa only [natDegree_X_pow] using hm) hQ hcop.pow_left
    (by simpa only [natDegree_X_pow] using hT)

end E365M1
