import E365M1.LocalRootChart
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! Apply the coefficient-space root chart to a parameterized polynomial
family. The parameter and normal coordinate have one common neighborhood. -/
namespace E365M1
open Polynomial Filter
open scoped Topology

noncomputable section

theorem factor_at_origin (P : Polynomial ℂ) (hP : P ≠ 0) (b : ℕ)
    (hdegree : P.natDegree ≤ P.natTrailingDegree+b) :
    ∃ Q : Polynomial ℂ, P = X^P.natTrailingDegree * Q ∧ Q.eval 0 ≠ 0 ∧ Q.natDegree ≤ b := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_iff.mpr (fun _ => coeff_eq_zero_of_lt_natTrailingDegree (p := P))
  have hq : Q ≠ 0 := by
    intro hz
    exact hP (hQ.trans (by rw [hz, mul_zero]))
  have heq : P.coeff P.natTrailingDegree = Q.coeff 0 := by
    have h₁ := congrArg (fun F : Polynomial ℂ => F.coeff P.natTrailingDegree) hQ
    exact h₁.trans (by simpa only [zero_add] using coeff_X_pow_mul Q P.natTrailingDegree 0)
  have hval : Q.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, ← heq]
    exact coeff_natTrailingDegree_ne_zero.mpr hP
  have hsum : P.natDegree = P.natTrailingDegree + Q.natDegree := by
    calc
      P.natDegree = (X^P.natTrailingDegree * Q).natDegree := congrArg natDegree hQ
      _ = P.natTrailingDegree + Q.natDegree := by
        rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hq, natDegree_X_pow]
  exact ⟨Q, hQ, hval, by omega⟩

/-- On a common polydisk, the monic factor depends analytically on the
normal coordinate and defines precisely the local roots of the family. -/
def AnalyticFamilyRootChart (Ω : Type*) [MetricSpace Ω] : Prop :=
  ∀ (m b : ℕ), 0 < m → ∀ Q : Polynomial ℂ, Q.natDegree ≤ b → Q.eval 0 ≠ 0 →
    ∀ (p₀ : Ω) (family : Ω → ℂ → Coefficients (m+b+1)),
      family p₀ 0 = coefficients (m+b+1) (X^m*Q) →
      ContinuousAt (Function.uncurry family) (p₀, 0) →
      (∀ p ζ, AnalyticAt ℂ (family p) ζ) →
      ∃ r : ℝ, 0 < r ∧ ∃ coeff : Ω → ℂ → Coefficients m,
        ∀ (p : Ω), dist p p₀ < r → ∀ ζ : ℂ, dist ζ 0 < r →
          AnalyticAt ℂ (coeff p) ζ ∧ ∀ ξ : ℂ, dist ξ 0 < r →
            ((coefficientPolynomial (m+b+1) (family p ζ)).eval ξ = 0 ↔
              (X^m+coefficientPolynomial m (coeff p ζ) : Polynomial ℂ).eval ξ = 0)

theorem analytic_family_root_chart (Ω : Type*) [MetricSpace Ω] : AnalyticFamilyRootChart Ω := by
  intro m b hm Q hQ hQ0 p₀ family hvalue hcontinuous hanalytic
  obtain ⟨f, _, _, r, hr, hlocal⟩ := local_monic_root_chart m b hm Q hQ hQ0
  let center := coefficients (m+b+1) (X^m*Q)
  have hball : Metric.ball center r ∈ 𝓝 (Function.uncurry family (p₀, 0)) := by
    change Metric.ball center r ∈ 𝓝 (family p₀ 0)
    rw [hvalue]
    exact Metric.ball_mem_nhds center hr
  obtain ⟨s, hs, hnear⟩ := Metric.mem_nhds_iff.mp (hcontinuous.preimage_mem_nhds hball)
  refine ⟨min r s, lt_min hr hs, fun p ζ => (f (family p ζ)).1, ?_⟩
  intro p hp ζ hz
  have hps : (p, ζ) ∈ Metric.ball (p₀, (0 : ℂ)) s := by
    change dist (p, ζ) (p₀, (0 : ℂ)) < s
    rw [Prod.dist_eq]
    exact max_lt (hp.trans_le (min_le_right _ _)) (hz.trans_le (min_le_right _ _))
  have hc : dist (family p ζ) center < r := hnear hps
  obtain ⟨hfa, heval⟩ := hlocal (family p ζ) hc
  refine ⟨?_, fun ξ hx => heval ξ (hx.trans_le (min_le_left _ _))⟩
  exact AnalyticAt.comp (f := fun z => f (family p z)) (analyticAt_fst (p := f (family p ζ)))
    (hfa.comp (hanalytic p ζ))

end
end E365M1
