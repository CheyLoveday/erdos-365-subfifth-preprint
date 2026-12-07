import E365M1.SmoothChart
import E365M1.TiltedJetData
import PaperTargets.DividedMinors
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

/-! Local bridges used before the analytic estimates: the original interval
survives fixing a denominator, a quadratic discriminant is genuinely
nonsquare over the coefficient field, and a tilted slice detects a jet. -/

namespace E365M1
open P0365Subquarter Polynomial
open scoped BigOperators

theorem fixed_denominator_window (a M B : ℝ) (b d : ℕ)
    (hM : 0 < M) (hd : 0 < d) (hb : (b : ℝ) ≤ 2*B)
    (hint : actualDirectInterval a M b d) :
    a*d ≤ (b : ℝ) ∧ (b : ℝ) ≤ a*d + 2*B/M := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlo : a*d ≤ (b : ℝ) := (le_div_iff₀ hd').mp hint.1
  have hhi : (b : ℝ) ≤ a*(1+1/M)*d := (div_le_iff₀ hd').mp hint.2
  have hwidth : a*d/M ≤ 2*B/M := div_le_div_of_nonneg_right (hlo.trans hb) hM.le
  refine ⟨hlo, ?_⟩
  calc
    _ ≤ a*(1+1/M)*d := hhi
    _ = a*d + a*d/M := by ring
    _ ≤ _ := add_le_add_right hwidth _

theorem irreducible_quadratic_discriminant {K : Type*} [Field K] [CharZero K] (a b c : K)
    (ha : a ≠ 0) (hirr : Irreducible (C a * X^2 + C b * X + C c)) :
    ¬ IsSquare (b^2 - 4*a*c) := by
  rintro ⟨s, hs⟩
  have hdegree : (C a * X^2 + C b * X + C c).natDegree = 2 := by
    rw [natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt,
      natDegree_C_mul_X_pow _ _ ha]
    calc
      (C b * X).natDegree ≤ 1 := by
        simpa only [pow_one] using natDegree_C_mul_X_pow_le b 1
      _ < _ := by rw [natDegree_C_mul_X_pow _ _ ha]; decide
  have hroot : (C a * X^2 + C b * X + C c).IsRoot ((s-b)/(2*a)) := by
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    field_simp
    linear_combination -(hs : b^2 - 4*a*c = s*s)
  exact hirr.not_isRoot_of_natDegree_ne_one (by rw [hdegree]; decide) hroot

/-- At a fixed weighted degree, the coefficient after `z = -j ξ^6` is the
value of a univariate polynomial of degree at most `q`. If some original
coefficient is nonzero, at least one of the prescribed integer tilts works. -/
theorem finite_tilt_selection {K : Type*} [Field K] [CharZero K] (q : ℕ)
    (p : Polynomial K) (hp : p ≠ 0) (hq : p.natDegree ≤ q) :
    ∃ j : Fin (q+1), p.eval (-(j.val : K)) ≠ 0 := by
  classical
  by_contra! h
  apply hp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun j : Fin (q+1) => -(j.val : K)) ?_ h ?_)
  · intro i j hij
    apply Fin.ext
    exact_mod_cast neg_injective hij
  · simpa using (hq.trans_lt (Nat.lt_succ_self q))

theorem integer_minor_vanishes_of_strict_bound (p N : ℕ) (D : ℤ)
    (hdiv : (p : ℤ)^N ∣ D) (hsmall : |(D : ℝ)| < (p : ℝ)^N) : D = 0 := by
  obtain ⟨k, rfl⟩ := hdiv
  by_contra h
  have hk : k ≠ 0 := fun hk => h (by simp [hk])
  have hkn : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have hkr : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hkn
  have hp' : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_of_nonneg (pow_nonneg hp' _)]
    at hsmall
  exact hsmall.not_ge (le_mul_of_one_le_right (pow_nonneg hp' _) hkr)

end E365M1
