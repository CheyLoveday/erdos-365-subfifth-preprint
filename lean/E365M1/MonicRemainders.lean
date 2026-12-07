import E365M1.LocalRootChart
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

/-! Reduce a polynomial section on the chart by the monic factor via the
finite recurrence for multiplication by the angular coordinate. This retains
analytic dependence on the coefficients without dividing by the root spacing. -/
namespace E365M1
open Polynomial
open scoped BigOperators
noncomputable section

private def remainderColumn {m : ℕ} (c : Coefficients m) (i j : Fin m) : ℂ :=
  if h : i.val+1 < m then
    if j = (⟨i.val+1, h⟩ : Fin m) then 1 else 0
  else -c j

private theorem remainder_column_eval {m : ℕ} (c : Coefficients m) (x : ℂ) (i : Fin m)
    (hroot : (X^m + coefficientPolynomial m c : Polynomial ℂ).eval x = 0) :
    (∑ j : Fin m, remainderColumn c i j * x^j.val) = x^(i.val+1) := by
  by_cases h : i.val+1 < m
  · simp [remainderColumn, h, Finset.sum_ite_eq', ite_mul]
  · have heq : i.val+1 = m := by have := i.isLt; omega
    rw [heq]
    simp only [remainderColumn, dif_neg h, neg_mul, Finset.sum_neg_distrib]
    rw [eval_add, eval_pow, eval_X, coefficientPolynomial_eval, add_eq_zero_iff_eq_neg] at hroot
    exact hroot.symm

private def monicPowerRemainder {m : ℕ} (hm : 0 < m) (c : Coefficients m) :
    ℕ → Coefficients m
  | 0 => fun j => if j = (⟨0, hm⟩ : Fin m) then 1 else 0
  | n+1 => fun j => ∑ i : Fin m, monicPowerRemainder hm c n i * remainderColumn c i j

private theorem monic_power_remainder_eval {m : ℕ} (hm : 0 < m) (c : Coefficients m)
    (x : ℂ) (hr : (X^m + coefficientPolynomial m c : Polynomial ℂ).eval x = 0) (n : ℕ) :
    (∑ j : Fin m, monicPowerRemainder hm c n j * x^j.val) = x^n := by
  induction n with
  | zero => simp [monicPowerRemainder, Finset.sum_ite_eq', ite_mul]
  | succ n ih =>
    simp only [monicPowerRemainder, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : Fin m, monicPowerRemainder hm c n i *
          (∑ j : Fin m, remainderColumn c i j * x^j.val) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_assoc _ _ _
      _ = _ := by
        simp_rw [remainder_column_eval c x _ hr, pow_succ, ← mul_assoc]
        rw [← Finset.sum_mul, ih]

/-- Coefficients of the reduced section in the angular monomial basis below degree m. -/
def reducedSection {m k : ℕ} (hm : 0 < m) (c : Coefficients m) (s : Coefficients k) :
    Coefficients m :=
  fun j => ∑ i : Fin k, s i * monicPowerRemainder hm c i.val j

/-- Evaluating a section at any root of the monic factor agrees with
evaluating its reduced section. Repeated roots require no separate case. -/
theorem reduced_section_eval {m k : ℕ} (hm : 0 < m) (c : Coefficients m) (s : Coefficients k)
    (x : ℂ) (hr : (X^m + coefficientPolynomial m c : Polynomial ℂ).eval x = 0) :
    (coefficientPolynomial m (reducedSection hm c s)).eval x =
      (coefficientPolynomial k s).eval x := by
  simp only [coefficientPolynomial_eval, reducedSection, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, monic_power_remainder_eval hm c x hr]

private theorem analytic_monic_power_remainder {m : ℕ} (hm : 0 < m) (c : ℂ → Coefficients m)
    (z : ℂ) (hc : AnalyticAt ℂ c z) (n : ℕ) (i : Fin m) :
    AnalyticAt ℂ (fun t => monicPowerRemainder hm (c t) n i) z := by
  induction n generalizing i with
  | zero => exact analyticAt_const
  | succ n ih =>
    apply Finset.analyticAt_fun_sum
    intro j _
    apply (ih j).mul
    by_cases h : j.val+1 < m
    · simp only [remainderColumn, dif_pos h]
      exact analyticAt_const
    · simp only [remainderColumn, dif_neg h]
      exact (analyticAt_pi_iff.mp hc i).neg

/-- Reducing a holomorphic section by the varying monic factor gives
holomorphic coefficient functions on the same normal-coordinate disc. -/
theorem analytic_reduced_section {m k : ℕ} (hm : 0 < m)
    (c : ℂ → Coefficients m) (s : ℂ → Coefficients k) (z : ℂ)
    (hc : AnalyticAt ℂ c z) (hs : AnalyticAt ℂ s z) :
    AnalyticAt ℂ (fun t => reducedSection hm (c t) (s t)) z := by
  apply AnalyticAt.pi
  intro i
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (analyticAt_pi_iff.mp hs j).mul
    (analytic_monic_power_remainder hm c z hc j.val i)

private theorem continuous_monic_power_remainder {m : ℕ} (hm : 0 < m) (n : ℕ) (i : Fin m) :
    Continuous (fun c : Coefficients m => monicPowerRemainder hm c n i) := by
  induction n generalizing i with
  | zero => exact continuous_const
  | succ n ih =>
    apply continuous_finsetSum
    intro j _
    apply (ih j).mul
    by_cases h : j.val + 1 < m
    · simp only [remainderColumn, dif_pos h]
      exact continuous_const
    · simp only [remainderColumn, dif_neg h]
      exact (continuous_apply i).neg

theorem continuous_reduced_section {m k : ℕ} (hm : 0 < m) :
    Continuous (fun p : Coefficients m × Coefficients k => reducedSection hm p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp continuous_snd).mul
    ((continuous_monic_power_remainder hm j.val i).comp continuous_fst)

end
end E365M1
