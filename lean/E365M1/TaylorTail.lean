import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The Cauchy bound and geometric-series tail on a common disc, in the
normalization needed after division by the local monic factor. -/
namespace E365M1
open Complex Metric Set
open scoped BigOperators ENNReal NNReal

theorem cauchy_taylor_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → E) (R : ℝ≥0) (hR : 0 < R) (B : ℝ)
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ∃ a : ℕ → E, (∀ n, ‖a n‖ ≤ B / (R : ℝ)^n) ∧
      ∀ z : ℂ, ‖z‖ < (R : ℝ) → ∀ d : ℕ,
        ‖f z - ∑ n ∈ Finset.range d, z^n • a n‖ ≤
          B * (‖z‖ / (R : ℝ))^d / (1 - ‖z‖ / (R : ℝ)) := by
  let a : ℕ → E := fun n => cauchyPowerSeries f 0 R n (fun _ => 1)
  have hRreal : 0 < (R : ℝ) := hR
  have hcoef (n : ℕ) : ‖a n‖ ≤ B / (R : ℝ)^n := by
    simp only [a, cauchyPowerSeries_apply, sub_zero, one_div]
    calc
      _ ≤ (R : ℝ) * (B / ((R : ℝ)^n * (R : ℝ))) := by
        apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const R.coe_nonneg
        intro t ht
        have hz : ‖t‖ = (R : ℝ) := by simpa using (mem_sphere_iff_norm.mp ht)
        rw [norm_smul, norm_pow, norm_inv, norm_smul, norm_inv, hz]
        calc
          _ = ‖f t‖ / ((R : ℝ)^n * (R : ℝ)) := by
            rw [inv_pow, div_eq_mul_inv, mul_inv_rev]
            ring
          _ ≤ _ := (div_le_div_iff_of_pos_right (mul_pos (pow_pos hRreal n) hRreal)).2 (hB t ht)
      _ = _ := by field_simp [hRreal.ne'] <;> ring
  refine ⟨a, hcoef, ?_⟩
  intro z hz d
  have he : z ∈ Metric.eball (0 : ℂ) (R : ℝ≥0∞) := by
    simpa only [mem_eball_zero_iff, enorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm] using hz
  have hs : HasSum (fun n : ℕ => z^n • a n) (f z) := by
    simpa only [a, cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
      one_pow, one_smul, zero_add] using (hf.hasFPowerSeriesOnBall hR).hasSum he
  let t : ℝ := ‖z‖ / (R : ℝ)
  have ht : 0 ≤ t := div_nonneg (norm_nonneg z) R.coe_nonneg
  have ht₁ : t < 1 := (div_lt_one hRreal).2 hz
  have hg : Summable (fun n : ℕ => (B * t^d) * t^n) :=
    (summable_geometric_of_lt_one ht ht₁).mul_left _
  have hbound (n : ℕ) : ‖z^(n + d) • a (n + d)‖ ≤ (B * t^d) * t^n := by
    rw [norm_smul, norm_pow]
    calc
      _ ≤ ‖z‖^(n+d) * (B / (R : ℝ)^(n+d)) :=
        mul_le_mul_of_nonneg_left (hcoef (n + d)) (by positivity)
      _ = _ := by simp only [t, div_pow, pow_add]; ring
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (z^(n + d) • a (n + d))) hbound hg
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add d, add_sub_cancel_left]
  calc
    _ ≤ ∑' n : ℕ, ‖z^(n+d) • a (n+d)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (B * t^d) * t^n := hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one ht ht₁, ← div_eq_mul_inv]

/-- A continuous family of functions holomorphic on a common closed disc
admits a single Cauchy constant on a compact parameter set. -/
theorem compact_family_taylor_tail {Ω E : Type*} [TopologicalSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (K : Set Ω) (hK : IsCompact K) (F : Ω → ℂ → E) (R : ℝ≥0) (hR : 0 < R)
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ closedBall 0 R))
    (hd : ∀ p ∈ K, DifferentiableOn ℂ (F p) (closedBall 0 R)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ a : K → ℕ → E, ∀ p : K,
      (∀ n, ‖a p n‖ ≤ B / (R : ℝ)^n) ∧
      ∀ z : ℂ, ‖z‖ < (R : ℝ) → ∀ d : ℕ,
        ‖F p z - ∑ n ∈ Finset.range d, z^n • a p n‖ ≤
          B * (‖z‖ / (R : ℝ))^d / (1 - ‖z‖ / (R : ℝ)) := by
  classical
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn hF
  have hlocal (p : K) := cauchy_taylor_tail (F p) R hR (max B 0) (hd p p.property)
    (fun z hz => (hB (p.val,z) ⟨p.property, sphere_subset_closedBall hz⟩).trans (le_max_left B 0))
  choose a ha using hlocal
  exact ⟨max B 0, le_max_right B 0, a, ha⟩

end E365M1
