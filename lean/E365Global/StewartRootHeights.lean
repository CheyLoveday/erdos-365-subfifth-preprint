import E365Global.StewartLargeCount
import E365Global.Foundation.BinaryRootDistance
import E365Global.Foundation.SmallSolutionConstants
import E365Global.Foundation.StewartParameters

/-! The large-height estimate for a single selected complex root. A comparison
of two sufficiently accurate rational approximations is the Diophantine input.
The closest-root choice, power gap, denominator signs and fibre sum are proved
for the original finite set of primitive points. -/
namespace E365Global.Stewart
open Polynomial StewartFoundation
noncomputable section
set_option autoImplicit false

/-- Two rational approximations above the cutoff, in the exact logarithmic
normalization used on printed page 815 of Stewart. The points have positive
denominator and approximate the same root of the fixed unit-leading polynomial. -/
def highRootComparison : Prop :=
  ∀ (G : MvPolynomial (Fin 2) ℤ) (d : ℕ), G.IsHomogeneous d → 3 ≤ d → d ≤ 17 →
    ((MvPolynomial.affineChartLeft G).coeff d=1 ∨ (MvPolynomial.affineChartLeft G).coeff d= -1) →
    (41:ℝ)^(d*(d-1)) ≤ ‖((MvPolynomial.fixedDegreeDiscr G d:ℤ):ℂ)‖ →
    let P := (MvPolynomial.affineChartLeft G).map (Int.castRingHom ℂ)
    let M := integerMahlerMeasure (MvPolynomial.affineChartLeft G)
    ∀ α ∈ P.roots, ∀ v w : ℤ × ℤ, IsCoprime v.1 v.2 → IsCoprime w.1 w.2 →
      0 < v.2 → v.2 < w.2 → 1794 ≤ normalizedHeight M (v.2:ℝ) →
      ‖(v.1:ℂ)/(v.2:ℂ)-α‖ ≤ (M^(d-2)/2)/(v.2:ℝ)^d →
      ‖(w.1:ℂ)/(w.2:ℂ)-α‖ ≤ (M^(d-2)/2)/(w.2:ℝ)^d →
      Real.log (w.2:ℝ) ≤ 172*((d:ℝ)-1)^2*(134*Real.log M + Real.log (v.2:ℝ))

private theorem distance_coefficient (d : ℕ) (hd : 3 ≤ d) (hu : d ≤ 17) (D : ℝ)
    (hD : (41:ℝ)^(d*(d-1)) ≤ D) : 2*rootDistanceConstant d ≤ Real.sqrt D := by
  have hds : Real.sqrt (d:ℝ) ≤ 5 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by exact_mod_cast (show d ≤ 5^2 by omega)⟩
  let k := d-1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hb : (2:ℝ) ≤ 2^k := by simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk)
  have hr : 2*rootDistanceConstant d ≤ 41^k := by
    unfold rootDistanceConstant
    change 2*(2^k*(Real.sqrt (d:ℝ))^k) ≤ 41^k
    calc
      _ ≤ 2^k*(2^k*5^k) := by gcongr
      _ = (20:ℝ)^k := by rw [← mul_pow,← mul_pow]; norm_num
      _ ≤ 41^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply hr.trans
  apply (Real.le_sqrt (by positivity) (le_trans (by positivity) hD)).mpr
  rw [← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 41) (by dsimp [k]; nlinarith [Nat.mul_le_mul_right (d-1) (show 2 ≤ d by omega)])).trans hD

private def positivePair (z : ℤ × ℤ) : ℤ × ℤ := if 0 ≤ z.2 then z else (-z.1,-z.2)

private theorem positivePair_spec (z : ℤ × ℤ) (hc : IsCoprime z.1 z.2) (hne : z.2 ≠ 0) :
    IsCoprime (positivePair z).1 (positivePair z).2 ∧ 0 < (positivePair z).2 ∧
    ((positivePair z).2:ℝ)=|(z.2:ℝ)| ∧
    ((positivePair z).1:ℂ)/((positivePair z).2:ℂ)=(z.1:ℂ)/(z.2:ℂ) := by
  unfold positivePair
  split
  · rename_i h
    exact ⟨hc,by omega,(abs_of_nonneg (by exact_mod_cast h)).symm,rfl⟩
  · rename_i h
    have hh : (z.2:ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h)
    exact ⟨hc.neg_neg,by simp; omega,by simp [abs_of_neg hh],by simp⟩

/-- The approximation comparison implies the large-point count on a genuine
unit-leading chart, with every primitive signed pair and both denominator signs. -/
theorem large_points_of_root_comparison (hcomp : highRootComparison)
    (G : MvPolynomial (Fin 2) ℤ) (d : ℕ) (hG : G.IsHomogeneous d)
    (hd : 3 ≤ d) (hu : d ≤ 17) (σ : ℤ) (hσ : σ=1 ∨ σ= -1)
    (hlc : (MvPolynomial.affineChartLeft G).coeff d=σ)
    (hD : (41:ℝ)^(d*(d-1)) ≤ ‖((MvPolynomial.fixedDegreeDiscr G d:ℤ):ℂ)‖)
    (S : Finset (ℤ × ℤ)) (hS : ∀ z ∈ S, IsCoprime z.1 z.2 ∧
      MvPolynomial.eval ![z.1,z.2] G=σ ∧ (integerMahlerMeasure (MvPolynomial.affineChartLeft G))^2 < |(z.2:ℝ)|) :
    S.card ≤ 42*d := by
  classical
  let P := (MvPolynomial.affineChartLeft G).map (Int.castRingHom ℂ)
  let M := integerMahlerMeasure (MvPolynomial.affineChartLeft G)
  let D := ‖((MvPolynomial.fixedDegreeDiscr G d:ℤ):ℂ)‖
  have hn : ‖(σ:ℂ)‖=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hDa : MvPolynomial.fixedDegreeDiscr G d ≠ 0 := by intro h; simp [D,h] at hDpos
  have hM : 1 < M := (small_solution_constants_of_discriminant hG hd (ε:=1) (n:=σ) (by norm_num)
    (by rcases hσ with h | h <;> omega) (by simpa only [hn,Real.one_rpow,mul_one] using hD)).2.1
  have hy0 (z) (hz : z ∈ S) : z.2 ≠ 0 := by
    intro hh
    have hy := (hS z hz).2.2
    rw [hh] at hy
    simpa using (not_lt_of_ge (sq_nonneg M)) (by simpa [M] using hy)
  have approx (z) (hz : z ∈ S) : ∃ α ∈ P.roots,
      ‖(z.1:ℂ)/(z.2:ℂ)-α‖ ≤ (M^(d-2)/2)/|(z.2:ℝ)|^d := by
    obtain ⟨α,hα,_,he⟩ := hG.exists_closest_root_distance_le_left_int hd hDa z.1 z.2 (hy0 z hz)
    refine ⟨α,hα,he.trans ?_⟩
    rw [(hS z hz).2.1,hn,mul_one,show ‖(z.2:ℂ)‖=|(z.2:ℝ)| from Complex.norm_intCast _]
    change rootDistanceConstant d*M^(d-2)/(Real.sqrt D*|(z.2:ℝ)|^d) ≤ _
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hDpos) (by norm_num : (0:ℝ)<2)).mpr
    have hh := mul_le_mul_of_nonneg_right (distance_coefficient d hd hu D hD) (pow_nonneg (by linarith : 0 ≤ M) (d-2))
    linarith only [hh]
  choose root hr using approx
  let selected (z : ℤ × ℤ) : ℂ := if hz : z ∈ S then root z hz else 0
  have selected_spec (z) (hz : z ∈ S) : selected z ∈ P.roots ∧
      ‖(z.1:ℂ)/(z.2:ℂ)-selected z‖ ≤ (M^(d-2)/2)/|(z.2:ℝ)|^d := by simpa [selected,hz] using hr z hz
  let tag (z : ℤ × ℤ) : Bool × ℂ := (decide (0 ≤ z.2),selected z)
  let I := (Finset.univ : Finset Bool) ×ˢ P.roots.toFinset
  let T (i : Bool × ℂ) := S.filter (fun z => tag z=i)
  have hT (i) (z) (hz : z ∈ T i) := Finset.mem_filter.mp hz
  have pairs (i) (z) (hz : z ∈ T i) : IsCoprime (positivePair z).1 (positivePair z).2 ∧
      0 < (positivePair z).2 ∧ ((positivePair z).2:ℝ)=|(z.2:ℝ)| ∧
      ‖((positivePair z).1:ℂ)/((positivePair z).2:ℂ)-i.2‖ ≤ (M^(d-2)/2)/((positivePair z).2:ℝ)^d := by
    obtain ⟨hzS,hzi⟩ := hT i z hz
    have h := positivePair_spec z (hS z hzS).1 (hy0 z hzS)
    have he : selected z=i.2 := congrArg Prod.snd hzi
    exact ⟨h.1,h.2.1,h.2.2.1,by rw [h.2.2.1,h.2.2.2,← he];exact (selected_spec z hzS).2⟩
  have bound (i) (hi : i ∈ I) : (T i).card ≤ 21 := by
    apply large_fibre_card _ M d hM hd (fun z hz => (hS z (hT i z hz).1).2.2.le)
    · intro x hx y hy hne hle
      have px := pairs i x hx
      have py := pairs i y hy
      have sgn : decide (0 ≤ x.2) = decide (0 ≤ y.2) := congrArg Prod.fst ((hT i x hx).2.trans (hT i y hy).2.symm)
      have hdiff : positivePair x ≠ positivePair y := by
        intro he
        apply hne
        by_cases h : 0 ≤ x.2
        · have h' : 0 ≤ y.2 := by simpa [h] using sgn.symm
          simpa [positivePair,h,h'] using he
        · have h' : ¬ 0 ≤ y.2 := by simpa [h] using sgn.symm
          simpa [positivePair,h,h',Prod.ext_iff] using he
      rw [← px.2.2.1,← py.2.2.1] at hle ⊢
      apply same_root_normalized_power_gap (by omega) px.2.1 (by exact_mod_cast hle)
        (primitive_pair_det_ne_zero px.1 py.1 px.2.1 py.2.1 hdiff) i.2
        (by positivity) (by linarith) px.2.2.2 py.2.2.2
      linarith
    · intro x hx y hy hlt hcut
      have px := pairs i x hx
      have py := pairs i y hy
      rw [← px.2.2.1,← py.2.2.1] at hlt ⊢
      rw [← px.2.2.1] at hcut
      have hlt' : (positivePair x).2 < (positivePair y).2 := by
        by_contra! he
        apply hlt.not_ge
        exact sub_le_sub_right (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast py.2.1) (by exact_mod_cast he)) (Real.log_pos hM).le) _
      exact hcomp G d hG hd hu (by rwa [hlc]) hD i.2 (Multiset.mem_toFinset.mp (Finset.mem_product.mp hi).2)
        _ _ px.1 py.1 px.2.1 hlt' hcut px.2.2.2 py.2.2.2
  have cov : S ⊆ I.biUnion T := by
    intro z hz
    exact Finset.mem_biUnion.mpr ⟨tag z,Finset.mem_product.mpr ⟨Finset.mem_univ _,Multiset.mem_toFinset.mpr (selected_spec z hz).1⟩,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  have hroots : P.roots.toFinset.card ≤ d := (Multiset.toFinset_card_le P.roots).trans
    ((Polynomial.card_roots' P).trans (natDegree_map_le.trans hG.natDegree_affineChartLeft_le))
  calc
    S.card ≤ ∑ i ∈ I, (T i).card := (Finset.card_le_card cov).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, 21 := Finset.sum_le_sum bound
    _ ≤ 42*d := by simp [I]; omega

end
end E365Global.Stewart
