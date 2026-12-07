import E365M1.MonicFactorChart
import Mathlib.Tactic.FunProp

/-! A common neighborhood in coefficient and root variables gives the exact
local root equation, including multiple roots of the monic factor. -/
namespace E365M1
open Polynomial Filter
open scoped Topology

noncomputable section

theorem coefficientPolynomial_eval (n : ℕ) (c : Coefficients n) (z : ℂ) :
    (coefficientPolynomial n c).eval z = ∑ i : Fin n, c i * z ^ (i : ℕ) := by
  let p := (degreeLTEquiv ℂ n).symm c
  have hp := eval_eq_sum_degreeLTEquiv p.prop z
  change (coefficientPolynomial n c).eval z = ∑ i : Fin n,
    (coefficients n (coefficientPolynomial n c)) i * z ^ (i : ℕ) at hp
  rw [coefficients_coefficientPolynomial] at hp
  exact hp

private theorem continuous_eval_coefficients (n : ℕ) :
    Continuous (fun p : Coefficients n × ℂ => (coefficientPolynomial n p.1).eval p.2) := by
  simp only [coefficientPolynomial_eval]
  fun_prop

/-- The same coefficient ball works for every root in the small disk. -/
def LocalMonicRootChart : Prop :=
  ∀ (m b : ℕ) (hm : 0 < m) (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ b)
    (hQ0 : Q.eval 0 ≠ 0),
    let center := coefficients (m + b + 1) (X ^ m * Q)
    ∃ factors : Coefficients (m + b + 1) → Coefficients m × Coefficients (b + 1),
      AnalyticAt ℂ factors center ∧ factors center = (0, coefficients (b + 1) Q) ∧
      ∃ r : ℝ, 0 < r ∧
        ∀ c : Coefficients (m + b + 1), dist c center < r →
          AnalyticAt ℂ factors c ∧
          ∀ z : ℂ, dist z 0 < r →
            ((coefficientPolynomial (m + b + 1) c).eval z = 0 ↔
              (X ^ m + coefficientPolynomial m (factors c).1 : Polynomial ℂ).eval z = 0)

theorem local_monic_root_chart : LocalMonicRootChart := by
  intro m b hm Q hQ hQ0 center
  obtain ⟨f, ha, hf, hproduct⟩ := analytic_monic_factor_at_seed m b hm Q hQ hQ0
  let p₀ : Coefficients (m + b + 1) × ℂ := (center, 0)
  let g := fun p : Coefficients (m + b + 1) × ℂ =>
    (coefficientPolynomial (b + 1) (f p.1).2).eval p.2
  have hcon : ContinuousAt g p₀ := by
    have h₀ : ContinuousAt f p₀.1 := ha.continuousAt
    have h₁ : ContinuousAt (f ∘ Prod.fst : (Coefficients (m + b + 1) × ℂ) → _) p₀ :=
      h₀.comp (continuousAt_fst (p := p₀))
    have hpair : ContinuousAt (fun p : Coefficients (m + b + 1) × ℂ =>
        ((f p.1).2, p.2)) p₀ := h₁.snd.prodMk (continuousAt_snd (p := p₀))
    exact (continuous_eval_coefficients (b + 1)).continuousAt.comp hpair
  have hvalue : g p₀ ≠ 0 := by
    change (coefficientPolynomial (b + 1) (f center).2).eval 0 ≠ 0
    rw [hf, coefficientPolynomial_coefficients _ _ (Nat.lt_succ_of_le hQ)]
    exact hQ0
  have hnear : ∀ᶠ p in 𝓝 p₀, g p ≠ 0 := hcon.eventually_ne hvalue
  have hproperties : ∀ᶠ c in 𝓝 center,
      AnalyticAt ℂ f c ∧ (X ^ m + coefficientPolynomial m (f c).1) *
        coefficientPolynomial (b + 1) (f c).2 = coefficientPolynomial (m + b + 1) c :=
    ha.eventually_analyticAt.and hproduct
  obtain ⟨r, hr, hnz⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨s, hs, hsmall⟩ := Metric.mem_nhds_iff.mp hproperties
  refine ⟨f, ha, hf, min r s, lt_min hr hs, ?_⟩
  intro c hc
  have hcs : c ∈ Metric.ball center s := lt_of_lt_of_le hc (min_le_right _ _)
  obtain ⟨hac, hfac⟩ := hsmall hcs
  refine ⟨hac, ?_⟩
  intro z hz
  have hp : (c, z) ∈ Metric.ball p₀ r := by
    change dist (c, z) p₀ < r
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hc (min_le_left _ _)) (lt_of_lt_of_le hz (min_le_left _ _))
  have hn := hnz hp
  change (coefficientPolynomial (b + 1) (f c).2).eval z ≠ 0 at hn
  rw [← hfac, eval_mul]
  simp [hn]

end
end E365M1
