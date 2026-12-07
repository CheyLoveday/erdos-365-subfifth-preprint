import E365Global.StewartPrinciple
import E365Global.StewartLinearSpan

/-! Apply the linear auxiliary directly to the rational approximants on the
actual signed unit chart, including low-degree and nonreal roots. -/
namespace E365Global.Stewart
open Polynomial StewartFoundation
noncomputable section
set_option autoImplicit false

private theorem four_le_small_base : (4:ℝ) ≤ smallMahlerBase := by
  have hB4 : smallMahlerBase^4=(1681/3:ℝ) := by
    unfold smallMahlerBase
    rw [div_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 41),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  by_contra! h
  have hh := pow_le_pow_left₀ (by linarith [seven_halves_lt_smallMahlerBase] : 0 ≤ smallMahlerBase) h.le 4
  rw [hB4] at hh
  norm_num at hh

theorem high_root_comparison : highRootComparison := by
  intro G d hG hd hu hsign hD
  let p := MvPolynomial.affineChartLeft G
  let M := integerMahlerMeasure p
  have hlc : p.coeff d ≠ 0 := by rcases hsign with h | h <;> dsimp [p] <;> omega
  have hdeg : p.natDegree=d := le_antisymm hG.natDegree_affineChartLeft_le (le_natDegree_of_ne_zero hlc)
  have hp : p ≠ 0 := by intro h; simp [h] at hlc
  have hmon : p.Monic ∨ (-p).Monic := by
    change p.leadingCoeff=1 ∨ (-p).leadingCoeff=1
    rw [leadingCoeff_neg,← Polynomial.coeff_natDegree,hdeg]
    rcases hsign with h | h
    · exact Or.inl h
    · right; rw [show p.coeff d= -1 from h]; norm_num
  have hconst := small_solution_constants_of_discriminant hG hd (ε:=1) (n:=1) (by norm_num) (by norm_num) (by simpa using hD)
  have hBpow : smallMahlerBase^d ≤ M := by simpa using hconst.1
  have hp4 : (4:ℝ)^d ≤ M := (pow_le_pow_left₀ (by norm_num) four_le_small_base d).trans hBpow
  have hM16 : 16 ≤ M := calc
    (16 : ℝ) = 4^2 := by norm_num
    _ ≤ 4^d := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ M := hp4
  have hM : 1 < M := by linarith
  intro _P _M α hα v w hv hw hv0 hvw hcut hav haw
  have hzero : p.aeval α = 0 := by
    rw [← Polynomial.eval_map_algebraMap]
    exact Polynomial.isRoot_of_mem_roots hα
  have hi : IsIntegral ℤ α := by
    rcases hmon with hm | hm
    · exact ⟨p,hm,hzero⟩
    · refine ⟨-p,hm,?_⟩
      change Polynomial.aeval α (-p)=0
      rw [map_neg,hzero,neg_zero]
  let g := minpoly ℤ α
  let e := g.natDegree
  have hgm : g.Monic := minpoly.monic hi
  have hgdiv : g ∣ p := minpoly.isIntegrallyClosed_dvd hi hzero
  have he : e ≤ d := (Polynomial.natDegree_le_of_dvd hgdiv hp).trans hdeg.le
  have hga : α ∈ (g.map (Int.castRingHom ℂ)).roots := by
    apply (Polynomial.mem_roots ((hgm.map (Int.castRingHom ℂ)).ne_zero)).mpr
    change (g.map (algebraMap ℤ ℂ)).eval α=0
    rw [Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  have hmeas : integerMahlerMeasure g ≤ M := factor_measure_le hp hgdiv
  have hroot := (monic_root_norm_le _ hgm α hga).trans hmeas
  have hvpos : (0:ℝ) < v.2 := by exact_mod_cast hv0
  have hless : (v.2:ℝ) < w.2 := by exact_mod_cast hvw
  have hwpos : (0:ℝ) < w.2 := hvpos.trans hless
  have hcut' : 1795*Real.log M ≤ Real.log (v.2:ℝ) := by
    change 1794 ≤ Real.log (v.2:ℝ)/Real.log M-1 at hcut
    apply (le_div_iff₀ (Real.log_pos hM)).mp
    linarith
  have hv3 : M^3 < (v.2:ℝ) := by
    apply (Real.log_lt_log_iff (pow_pos (by linarith) _) hvpos).mp
    rw [Real.log_pow]; norm_num; linarith only [hcut',Real.log_pos hM]
  by_cases hlow : e ≤ 2
  · exact (exclude_low_root g hgm hlow α hga M (by linarith) hmeas d hd v.1 v.2 hv hv3 hav).elim
  have he3 : 3 ≤ e := by omega
  have hyM : M ≤ (v.2:ℝ) := by
    have h : M^1 ≤ M^3 := pow_le_pow_right₀ hM.le (by decide)
    simpa only [pow_one] using h.trans hv3.le
  have hcutoff : (M^(d-2)/2)/(v.2:ℝ)^d ≤ 1 := by
    apply (div_le_one (pow_pos hvpos _)).mpr
    have hp := (pow_le_pow_right₀ hM.le (Nat.sub_le d 2)).trans (pow_le_pow_left₀ (by linarith : 0 ≤ M) hyM d)
    linarith [pow_nonneg hvpos.le d]
  have hfac : M^(d-2)/2 ≤ M^d := by
    have h := pow_le_pow_right₀ hM.le (Nat.sub_le d 2)
    linarith [pow_nonneg (by linarith : 0 ≤ M) d]
  have hq : 1 < (v.2:ℝ) := hM.trans_le hyM
  have hrs := linear_root_span α hi d hd hu M hM16 hmeas ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) he).trans hp4)
    hroot he3 he v w hq (hq.trans hless) hcut' (hav.trans hcutoff)
    (hav.trans (div_le_div_of_nonneg_right hfac (pow_nonneg hvpos.le _)))
    (haw.trans (div_le_div_of_nonneg_right hfac (pow_nonneg hwpos.le _)))
  have ht := (div_lt_iff₀ (Real.log_pos hq)).mp hrs
  apply ht.le.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Real.log_pos hM]

end
end E365Global.Stewart
