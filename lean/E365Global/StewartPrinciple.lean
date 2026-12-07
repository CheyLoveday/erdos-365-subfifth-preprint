import E365Global.StewartRootHeights
import E365Global.StewartVeryGood
import E365Global.StewartLowRoots
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Application of the high-degree quantitative Thue–Siegel principle in
Stewart, printed pp. 807 and 814–815. The single external input compares two
very good approximations to an algebraic integer of degree at least three. -/
namespace E365Global.Stewart
open Polynomial StewartFoundation
noncomputable section
set_option autoImplicit false

def rationalPointHeight (v : ℤ × ℤ) : ℝ := max |(v.1:ℝ)| |(v.2:ℝ)|

/-- The monic, degree-at-most-seventeen specialization of the published
Bombieri–Schmidt principle. A is log(4)+A1 at Stewart's parameters. -/
def quantitativeThueSiegel : Prop :=
  ∀ α : ℂ, IsIntegral ℤ α →
    let g := minpoly ℤ α
    let e := g.natDegree
    let A := Real.log 4 + 100*(Real.log (integerMahlerMeasure g) + (e:ℝ)/2)
    3 ≤ e → e ≤ 17 → ∀ v w : ℤ × ℤ, IsCoprime v.1 v.2 → IsCoprime w.1 w.2 →
      0 < v.2 → v.2 < w.2 →
      ‖(v.1:ℂ)/(v.2:ℂ)-α‖ < Real.exp (-(stewartLambda e)*(A+Real.log (rationalPointHeight v))) →
      ‖(w.1:ℂ)/(w.2:ℂ)-α‖ < Real.exp (-(stewartLambda e)*(A+Real.log (rationalPointHeight w))) →
      A+Real.log (rationalPointHeight w) ≤ (stewartGamma e)⁻¹*(A+Real.log (rationalPointHeight v))

private theorem base_log : (31/20:ℝ) ≤ Real.log smallMahlerBase := by
  have hB4 : smallMahlerBase^4=(1681/3:ℝ) := by
    unfold smallMahlerBase
    rw [div_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 41),← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hB : (24/5:ℝ) ≤ smallMahlerBase := by
    by_contra! h
    have hn : 0 ≤ smallMahlerBase := by linarith [seven_halves_lt_smallMahlerBase]
    have hh := pow_le_pow_left₀ hn h.le 4
    rw [hB4] at hh
    norm_num at hh
  have h := Real.log_le_log (by norm_num : (0:ℝ)<24/5) hB
  rw [show (24/5:ℝ) = (6/5)*2^2 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at h
  have h6 := Real.log_le_sub_one_of_pos (x := (6/5:ℝ)⁻¹) (by norm_num)
  rw [Real.log_inv] at h6
  norm_num at h6
  linarith [Real.log_two_gt_d9]

theorem factor_measure_le {g p : Polynomial ℤ} (hp : p ≠ 0) (h : g ∣ p) :
    integerMahlerMeasure g ≤ integerMahlerMeasure p := by
  obtain ⟨q,hq⟩ := h
  have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hp
  have h1 := one_le_integerMahlerMeasure_of_ne_zero hq0
  have he : integerMahlerMeasure p = integerMahlerMeasure g * integerMahlerMeasure q := by
    simp only [hq,integerMahlerMeasure,Polynomial.map_mul,Polynomial.mahlerMeasure_mul]
  rw [he]
  exact le_mul_of_one_le_right (integerMahlerMeasure_nonneg _) h1

private theorem height_le_of_close (α : ℂ) (M : ℝ) (d : ℕ) (v : ℤ × ℤ)
    (hM : 1 ≤ M) (hα : ‖α‖ ≤ M) (hy : M ≤ (v.2:ℝ))
    (herror : ‖(v.1:ℂ)/(v.2:ℂ)-α‖ ≤ (M^(d-2)/2)/(v.2:ℝ)^d) :
    rationalPointHeight v ≤ 2*M*(v.2:ℝ) := by
  have hyp : (0:ℝ) < v.2 := by linarith
  have hp : M^(d-2) ≤ (v.2:ℝ)^d := (pow_le_pow_right₀ hM (Nat.sub_le d 2)).trans
    (pow_le_pow_left₀ (by linarith) hy d)
  have herr : ‖(v.1:ℂ)/(v.2:ℂ)-α‖ ≤ 1 := by
    apply herror.trans
    apply (div_le_iff₀ (pow_pos hyp _)).mpr
    linarith [pow_nonneg hyp.le d]
  have hnorm := norm_add_le ((v.1:ℂ)/(v.2:ℂ)-α) α
  rw [sub_add_cancel,norm_div,Complex.norm_intCast,Complex.norm_intCast,abs_of_pos hyp] at hnorm
  apply max_le
  · apply (div_le_iff₀ hyp).mp
    linarith
  · rw [abs_of_pos hyp]
    nlinarith [mul_nonneg hyp.le (sub_nonneg.mpr hM)]

/-- No counting hypotheses remain in this application of the approximation
theorem. Rational and quadratic roots are eliminated by their integer numerator. -/
theorem comparison_of_quantitative_thue_siegel (hTS : quantitativeThueSiegel) : highRootComparison := by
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
  have hB : 1 < smallMahlerBase := (by norm_num : (1:ℝ) < 7/2).trans seven_halves_lt_smallMahlerBase
  have hM3 : 3 ≤ M := by
    have hh := pow_le_pow_right₀ hB.le (by omega : 1 ≤ d)
    simp only [pow_one] at hh
    linarith [seven_halves_lt_smallMahlerBase]
  have hM : 1 < M := by linarith
  have hL : (31/20:ℝ)*(d:ℝ) ≤ Real.log M := by
    have hh := Real.log_le_log (pow_pos (by linarith : 0 < smallMahlerBase) _) hBpow
    rw [Real.log_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left base_log (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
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
  let A := Real.log 4 + 100*(Real.log (integerMahlerMeasure g) + (e:ℝ)/2)
  have hgm : g.Monic := minpoly.monic hi
  have hgdiv : g ∣ p := minpoly.isIntegrallyClosed_dvd hi hzero
  have he : e ≤ d := (Polynomial.natDegree_le_of_dvd hgdiv hp).trans hdeg.le
  have hga : α ∈ (g.map (Int.castRingHom ℂ)).roots := by
    apply (Polynomial.mem_roots ((hgm.map (Int.castRingHom ℂ)).ne_zero)).mpr
    change (g.map (algebraMap ℤ ℂ)).eval α=0
    rw [Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  have hmeas : integerMahlerMeasure g ≤ M := factor_measure_le hp hgdiv
  have hmeas1 := one_le_integerMahlerMeasure_of_ne_zero hgm.ne_zero
  have hroot := (monic_root_norm_le _ hgm α hga).trans hmeas
  have hvpos : (0:ℝ) < v.2 := by exact_mod_cast hv0
  have hless : (v.2:ℝ) < w.2 := by exact_mod_cast hvw
  have hwpos : (0:ℝ) < w.2 := hvpos.trans hless
  have hv3 : M^3 < (v.2:ℝ) := by
    apply (Real.log_lt_log_iff (pow_pos (by linarith) _) hvpos).mp
    rw [Real.log_pow]
    change 1794 ≤ Real.log (v.2:ℝ)/Real.log M-1 at hcut
    have hcut' : 1794+1 ≤ Real.log (v.2:ℝ)/Real.log M := by linarith
    have hh := (le_div_iff₀ (Real.log_pos hM)).mp hcut'
    norm_num at hh ⊢
    linarith only [hh,Real.log_pos hM]
  by_cases hlow : e ≤ 2
  · exact (exclude_low_root g hgm hlow α hga M hM3 hmeas d hd v.1 v.2 hv hv3 hav).elim
  have he3 : 3 ≤ e := by omega
  have heR : (e:ℝ) ≤ d := by exact_mod_cast he
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ A := by
    dsimp [A]
    have h0 := Real.log_nonneg hmeas1
    have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    positivity
  have hAupper : A+Real.log 2 ≤ 133*Real.log M := by
    have hglog := Real.log_le_log (lt_of_lt_of_le zero_lt_one hmeas1) hmeas
    have h4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    dsimp only [A]
    rw [h4]
    linarith [Real.log_two_lt_d9]
  have hvM : M ≤ (v.2:ℝ) := by
    have hh := pow_le_pow_right₀ hM.le (show 1≤3 by decide)
    linarith [pow_one M]
  have Hlo (u : ℤ × ℤ) (hy : (0:ℝ) < u.2) : (u.2:ℝ) ≤ rationalPointHeight u :=
    (le_abs_self _).trans (le_max_right _ _)
  have hvH := height_le_of_close α M d v hM.le hroot hvM hav
  have hwH := height_le_of_close α M d w hM.le hroot (hvM.trans hless.le) haw
  have hwcut : 1794 ≤ normalizedHeight M (w.2:ℝ) :=
    hcut.trans (sub_le_sub_right (div_le_div_of_nonneg_right (Real.log_le_log hvpos hless.le) (Real.log_pos hM).le) _)
  have h1 := very_good_of_height M _ _ A _ d e he3 he hM hvpos (hvpos.trans_le (Hlo v hvpos)) hvH hAupper hcut hav
  have h2 := very_good_of_height M _ _ A _ d e he3 he hM hwpos (hwpos.trans_le (Hlo w hwpos)) hwH hAupper hwcut haw
  have hs := hTS α hi he3 (he.trans hu) v w hv hw hv0 hvw h1 h2
  exact log_span_of_very_good M _ _ _ _ A d e he3 he hM (by linarith) hwpos (Hlo v hvpos) (Hlo w hwpos) hvH hA hAupper hs

end
end E365Global.Stewart
