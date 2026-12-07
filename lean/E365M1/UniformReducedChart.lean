import E365M1.FamilyRootChart
import E365M1.MonicRemainders
import E365M1.TaylorTail

/-! On a smaller closed parameter ball the local monic chart and the
reduced analytic sections share one Cauchy constant and normal radius. -/
namespace E365M1
open Polynomial Metric Set
open scoped BigOperators NNReal
noncomputable section

/-- A seed with nonzero constant evaluation has an empty nearby zero set. -/
theorem seed_nonroot_empty_neighborhood {Ω : Type*} [MetricSpace Ω] (n : ℕ)
    (p₀ : Ω) (F : Ω → ℂ → Coefficients n)
    (hF : ContinuousAt (Function.uncurry F) (p₀, 0))
    (hseed : (coefficientPolynomial n (F p₀ 0)).eval 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ p z x, dist p p₀ < r → ‖z‖ < r → ‖x‖ < r →
      (coefficientPolynomial n (F p z)).eval x ≠ 0 := by
  let G := fun p : (Ω × ℂ) × ℂ => (coefficientPolynomial n (F p.1.1 p.1.2)).eval p.2
  let center : (Ω × ℂ) × ℂ := ((p₀, 0), 0)
  have hcont : Continuous (fun v : Coefficients n × ℂ => (coefficientPolynomial n v.1).eval v.2) := by
    simp only [coefficientPolynomial_eval]
    fun_prop
  have hF' : ContinuousAt (Function.uncurry F) center.1 := hF
  have hfirst : ContinuousAt ((Function.uncurry F) ∘ Prod.fst : ((Ω × ℂ) × ℂ) → _) center :=
    hF'.comp (continuousAt_fst (p := center))
  have hpair : ContinuousAt (fun t : (Ω × ℂ) × ℂ => (F t.1.1 t.1.2, t.2)) center :=
    hfirst.prodMk (continuousAt_snd (p := center))
  have hG : ContinuousAt G center := hcont.continuousAt.comp hpair
  obtain ⟨r, hr, hc⟩ := Metric.mem_nhds_iff.mp (hG.eventually_ne hseed)
  refine ⟨r, hr, ?_⟩
  intro p z x hp hz hx
  have hball : ((p, z), x) ∈ Metric.ball center r := by
    change dist ((p, z), x) ((p₀, (0 : ℂ)), (0 : ℂ)) < r
    simp only [Prod.dist_eq, dist_zero_right]
    exact max_lt (max_lt hp hz) hx
  have hzero : G ((p,z), x) ≠ 0 := hc hball
  exact hzero

/-- Reduce the actual section at every root in one local chart. One set of
coefficient bounds and one Taylor remainder constant apply to the whole
closed parameter ball and normal disc. -/
theorem local_reduced_taylor_chart {Ω : Type*} [MetricSpace Ω] [ProperSpace Ω]
    (m b k : ℕ) (hm : 0 < m) (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ b) (hQ0 : Q.eval 0 ≠ 0)
    (p₀ : Ω) (F : Ω → ℂ → Coefficients (m+b+1)) (S : Ω → ℂ → Coefficients k)
    (hseed : F p₀ 0 = coefficients (m+b+1) (X^m*Q))
    (hcF : Continuous (Function.uncurry F)) (hcS : Continuous (Function.uncurry S))
    (haF : ∀ p z, AnalyticAt ℂ (F p) z) (haS : ∀ p z, AnalyticAt ℂ (S p) z) :
    ∃ R : ℝ≥0, 0 < R ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ g : Ω → ℂ → Coefficients m,
    ∃ a : closedBall p₀ (R : ℝ) → ℕ → Coefficients m, ∀ p : closedBall p₀ (R : ℝ),
      (∀ n, ‖a p n‖ ≤ B / (R : ℝ)^n) ∧
      ∀ z : ℂ, ‖z‖ < (R : ℝ) →
        (∀ d : ℕ, ‖g p z - ∑ n ∈ Finset.range d, z^n • a p n‖ ≤
          B * (‖z‖ / (R : ℝ))^d / (1 - ‖z‖ / (R : ℝ))) ∧
        ∀ x : ℂ, ‖x‖ ≤ (R : ℝ) →
          (coefficientPolynomial (m+b+1) (F p z)).eval x = 0 →
          (coefficientPolynomial m (g p z)).eval x = (coefficientPolynomial k (S p z)).eval x := by
  obtain ⟨chart, _, _, r, hr, hchart⟩ := local_monic_root_chart m b hm Q hQ hQ0
  let center := coefficients (m+b+1) (X^m*Q)
  have hnear : Metric.ball center r ∈ nhds (Function.uncurry F (p₀, 0)) := by
    change Metric.ball center r ∈ nhds (F p₀ 0)
    rw [hseed]
    exact Metric.ball_mem_nhds center hr
  obtain ⟨s, hs, hclose⟩ := Metric.mem_nhds_iff.mp (hcF.continuousAt.preimage_mem_nhds hnear)
  let R : ℝ≥0 := ⟨min r s / 2, by positivity⟩
  have hR : 0 < R := by
    change 0 < min r s / 2
    exact half_pos (lt_min hr hs)
  have hRr : (R : ℝ) < r := by
    change min r s / 2 < r
    linarith [min_le_left r s]
  have hRs : (R : ℝ) < s := by
    change min r s / 2 < s
    linarith [min_le_right r s]
  let K := closedBall p₀ (R : ℝ)
  let c := fun p z => (chart (F p z)).1
  let g := fun p z => reducedSection hm (c p z) (S p z)
  have hbounded (p : Ω) (hp : p ∈ K) (z : ℂ) (hz : z ∈ closedBall 0 (R : ℝ)) :
      dist (F p z) center < r := by
    have hsmall : (p,z) ∈ Metric.ball (p₀, (0 : ℂ)) s := by
      change dist (p, z) (p₀, (0 : ℂ)) < s
      rw [Prod.dist_eq]
      exact max_lt ((mem_closedBall.mp hp).trans_lt hRs) ((mem_closedBall.mp hz).trans_lt hRs)
    exact hclose hsmall
  have hgc : ContinuousOn (Function.uncurry g) (K ×ˢ closedBall 0 (R : ℝ)) := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    have hca := (hchart (F p z) (hbounded p hp z hz)).1
    have hF' : ContinuousAt chart (Function.uncurry F (p,z)) := hca.continuousAt
    have hcomp : ContinuousAt (chart ∘ Function.uncurry F) (p,z) := hF'.comp hcF.continuousAt
    have hpair : ContinuousAt (fun t : Ω × ℂ => (c t.1 t.2, S t.1 t.2)) (p,z) :=
      hcomp.fst.prodMk hcS.continuousAt
    exact ((continuous_reduced_section (k := k) hm).continuousAt.comp hpair).continuousWithinAt
  have hgd (p : Ω) (hp : p ∈ K) : DifferentiableOn ℂ (g p) (closedBall 0 (R : ℝ)) := by
    intro z hz
    have hca := (hchart (F p z) (hbounded p hp z hz)).1
    have hc : AnalyticAt ℂ (c p) z :=
      AnalyticAt.comp (f := fun t => chart (F p t)) (analyticAt_fst (p := chart (F p z)))
        (hca.comp (haF p z))
    exact (analytic_reduced_section hm (c p) (S p) z hc (haS p z)).differentiableAt.differentiableWithinAt
  obtain ⟨B, hB, a, ha⟩ := compact_family_taylor_tail K (isCompact_closedBall p₀ (R : ℝ))
    g R hR hgc hgd
  refine ⟨R, hR, B, hB, g, a, fun p => ⟨(ha p).1, ?_⟩⟩
  intro z hz
  refine ⟨(ha p).2 z hz, ?_⟩
  intro x hx hroot
  have hmem : z ∈ closedBall 0 (R : ℝ) := mem_closedBall_zero_iff.mpr hz.le
  have hxc : dist x 0 < r := by rw [dist_zero_right]; exact hx.trans_lt hRr
  have hlocal := (hchart (F p z) (hbounded p p.property z hmem)).2 x hxc
  exact reduced_section_eval hm (c p z) (S p z) x (hlocal.mp hroot)

end
end E365M1
