import E365M1.Boundary
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! The actual fixed-denominator discriminant has degree at most four in
cusp degree eight. The coefficients are the same as the cleared source equation. -/
namespace E365M1
open Polynomial
open scoped BigOperators

noncomputable section

def denominatorPolynomial (c : ℕ → ℕ → ℤ) (j : ℕ) (d : ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range 4, C (d ^ (3-i) * c i j) * X ^ i

theorem denominatorPolynomial_eval (c : ℕ → ℕ → ℤ) (j : ℕ) (b d : ℤ) :
    (denominatorPolynomial c j d).eval b = denominatorSection c j b d := by
  simp [denominatorPolynomial, denominatorSection, Finset.sum_range_succ]
  <;> ring

private theorem denominatorPolynomial_degree (c : ℕ → ℕ → ℤ) (j : ℕ) (d : ℤ) (k : ℕ)
    (hz : ∀ i < 4, k < i → c i j = 0) : (denominatorPolynomial c j d).natDegree ≤ k := by
  unfold denominatorPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h4 := Finset.mem_range.mp hi
  by_cases hle : i ≤ k
  · exact (natDegree_C_mul_X_pow_le _ _).trans hle
  · simp [hz i h4 (lt_of_not_ge hle)]

def denominatorDiscriminant (c : ℕ → ℕ → ℤ) (d : ℤ) : Polynomial ℤ :=
  denominatorPolynomial c 1 d ^ 2 - C 4 * denominatorPolynomial c 2 d * denominatorPolynomial c 0 d

theorem top_eight_discriminant_degree (c : ℕ → ℕ → ℤ) (d : ℤ)
    (h9 : cuspCoefficient c 9 = 0) (h10 : cuspCoefficient c 10 = 0)
    (h12 : cuspCoefficient c 12 = 0) : (denominatorDiscriminant c d).natDegree ≤ 4 := by
  obtain ⟨_, he9, he10, he12⟩ := high_cusp_coefficients c
  have hb : (denominatorPolynomial c 1 d).natDegree ≤ 2 := by
    apply denominatorPolynomial_degree
    intro i hi hk
    have eq : i = 3 := by omega
    simpa [eq, ← he9] using h9
  have ha : (denominatorPolynomial c 2 d).natDegree ≤ 1 := by
    apply denominatorPolynomial_degree
    intro i hi hk
    have eq : i = 2 ∨ i = 3 := by omega
    rcases eq with rfl | rfl
    · exact he10 ▸ h10
    · exact he12 ▸ h12
  have hc : (denominatorPolynomial c 0 d).natDegree ≤ 3 :=
    denominatorPolynomial_degree c 0 d 3 (by omega)
  have hp : (denominatorPolynomial c 1 d ^ 2).natDegree ≤ 4 := by
    rw [pow_two]
    exact natDegree_mul_le_of_le hb hb
  have hm : (C (4 : ℤ) * denominatorPolynomial c 2 d * denominatorPolynomial c 0 d).natDegree ≤ 4 := by
    have h4 : (C (4 : ℤ)).natDegree ≤ 0 := by simp
    exact natDegree_mul_le_of_le (natDegree_mul_le_of_le h4 ha) hc
  exact (natDegree_sub_le_of_le hp hm).trans (max_le le_rfl le_rfl)

theorem source_fixed_denominator_discriminant_square {c : ℕ → ℕ → ℤ} {n b d u v : ℕ} {η : ℤ}
    (hs : OrientedSource n b d u v η) (he : homogeneous32 c b d u v = 0) :
    ∃ m : ℤ, (denominatorDiscriminant c d).eval (b : ℤ) = m ^ 2 := by
  simpa only [denominatorDiscriminant, eval_sub, eval_pow, eval_mul, eval_C,
    denominatorPolynomial_eval] using source_square_discriminant hs he

end
end E365M1
