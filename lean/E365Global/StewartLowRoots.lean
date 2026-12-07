import E365Global.Foundation.BinaryRootDistance
import E365Global.Foundation.SmallSolutionConstants
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Elementary exclusion of the rational and quadratic roots at high
height. A monic integral polynomial has a nonzero integral numerator at
a primitive rational of positive denominator greater than one. -/
namespace E365Global.Stewart
open Polynomial StewartFoundation
noncomputable section
set_option autoImplicit false

theorem monic_root_norm_le (f : Polynomial ℤ) (hf : f.Monic) (α : ℂ)
    (hα : α ∈ (f.map (Int.castRingHom ℂ)).roots) : ‖α‖ ≤ integerMahlerMeasure f := by
  let p := f.map (Int.castRingHom ℂ)
  have hlead : 1 ≤ ‖p.leadingCoeff‖ := by rw [(hf.map _).leadingCoeff,norm_one]
  have h := Polynomial.prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hlead
  have ge (s : Multiset ℂ) : 1 ≤ (s.map (fun a => max 1 ‖a‖)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simpa using (one_le_mul_of_one_le_of_one_le (le_max_left 1 ‖a‖) ih)
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hα
  change p.roots=α ::ₘ s at hs
  rw [hs,Multiset.map_cons,Multiset.prod_cons] at h
  exact (le_max_right _ _).trans ((le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) (ge s)).trans h)

theorem monic_rational_numerator (g : Polynomial ℤ) (hg : g.Monic) (x y : ℤ)
    (hxy : IsCoprime x y) (hy : 1 < y) :
    1 ≤ ‖(g.map (Int.castRingHom ℂ)).eval ((x:ℂ)/y)‖ * (y:ℝ)^g.natDegree := by
  let u : ℚ := (x:ℚ)/y
  have hn : g.aeval u ≠ 0 := by
    intro hz
    obtain ⟨v,hv⟩ := isInteger_of_is_root_of_monic hg hz
    change (v:ℚ) = (x:ℚ)/y at hv
    have he : v*y=x := by exact_mod_cast (eq_div_iff (by exact_mod_cast (show y ≠ 0 by omega) : (y:ℚ) ≠ 0)).mp hv
    have hu : IsUnit y := hxy.isUnit_of_dvd' ⟨v,by linarith only [he]⟩ (dvd_refl _)
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have hc : (g.map (Int.castRingHom ℂ)).eval ((x:ℂ)/y) ≠ 0 := by
    intro hz
    apply hn
    apply (Rat.cast_injective (α := ℂ))
    have ha := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℚ ℂ) u g
    change g.aeval ((u:ℚ):ℂ)=((g.aeval u:ℚ):ℂ) at ha
    rw [← ha]
    simpa [u,Polynomial.aeval_def,Polynomial.eval_map] using hz
  let G := g.homogenize g.natDegree
  let n := MvPolynomial.eval ![x,y] G
  have hG := Polynomial.isHomogeneous_homogenize g (n:=g.natDegree)
  have he := (hG.map (Int.castRingHom ℂ)).norm_eval_affineChartLeft (x:ℂ) (y:ℂ) (by exact_mod_cast (show y ≠ 0 by omega))
  rw [MvPolynomial.eval_map_intCast_pair,MvPolynomial.affineChartLeft_map] at he
  have hchart : MvPolynomial.affineChartLeft G = g := Polynomial.aeval_homogenize_X_one g le_rfl
  change ‖(n:ℂ)‖ = ‖((MvPolynomial.affineChartLeft G).map _).eval _‖ * _ at he
  rw [hchart,Complex.norm_intCast y,abs_of_pos (by exact_mod_cast (show 0<y by omega))] at he
  have hpos : 0 < ‖(n:ℂ)‖ := he.trans_gt (mul_pos (norm_pos_iff.mpr hc) (pow_pos (by exact_mod_cast (show 0<y by omega)) _))
  have hne : n ≠ 0 := by intro hz; simp [hz] at hpos
  exact (one_le_norm_intCast_of_ne_zero hne).trans he.le

/-- A degree-one or degree-two monic factor cannot supply such a high
approximation. The comparison uses a genuine integer numerator at the point. -/
theorem exclude_low_root (g : Polynomial ℤ) (hg : g.Monic) (he : g.natDegree ≤ 2)
    (α : ℂ) (hα : α ∈ (g.map (Int.castRingHom ℂ)).roots)
    (M : ℝ) (hM : 3 ≤ M) (hgm : integerMahlerMeasure g ≤ M)
    (d : ℕ) (hd : 3 ≤ d) (x y : ℤ) (hxy : IsCoprime x y) (hy : M^3 < (y:ℝ))
    (happrox : ‖(x:ℂ)/(y:ℂ)-α‖ ≤ (M^(d-2)/2)/(y:ℝ)^d) : False := by
  let p := g.map (Int.castRingHom ℂ)
  let z := (x:ℂ)/(y:ℂ)
  have hM1 : 1 ≤ M := by linarith
  have hyM : M < (y:ℝ) := by
    have h : M^1 ≤ M^3 := pow_le_pow_right₀ hM1 (by decide)
    linarith [pow_one M]
  have hy1 : (1:ℝ) < y := by linarith
  have hy0 : (0:ℝ) < y := by linarith
  have hap1 : ‖z-α‖ ≤ 1 := by
    apply happrox.trans
    apply (div_le_iff₀ (pow_pos hy0 _)).mpr
    have hpow := (pow_le_pow_right₀ hM1 (Nat.sub_le d 2)).trans (pow_le_pow_left₀ (by linarith) hyM.le d)
    linarith [pow_nonneg (show 0 ≤ M by linarith) (d-2)]
  have halpha : ‖α‖ ≤ M := (monic_root_norm_le g hg α hα).trans hgm
  have hz : ‖z‖ ≤ 1+M := by
    calc
      _ = ‖(z-α)+α‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hap1 halpha)
  have hall (β) (hβ : β ∈ p.roots) : ‖z-β‖ ≤ 3*M := by
    have hb := (monic_root_norm_le g hg β hβ).trans hgm
    linarith [norm_sub_le z β]
  have hroots : p.roots.card ≤ 2 := (Polynomial.card_roots' p).trans (natDegree_map_le.trans he)
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hα
  change p.roots = α ::ₘ s at hs
  rw [hs,Multiset.card_cons] at hroots
  have hrest : ‖(s.map (z-·)).prod‖ ≤ 3*M := by
    by_cases h : s = 0
    · simp [h]; linarith
    · have hcard := Multiset.card_pos.mpr h
      obtain ⟨β,hβ'⟩ := Multiset.card_eq_one.mp (by omega : s.card=1)
      have hβ : β ∈ p.roots := by simp [hs,hβ']
      simpa [hβ'] using hall β hβ
  have hup : ‖p.eval z‖ ≤ ‖z-α‖*(3*M) := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic (hg.map _) z,hs,Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
  have hlo := monic_rational_numerator g hg x y hxy (by exact_mod_cast hy1)
  change 1 ≤ ‖p.eval z‖*(y:ℝ)^g.natDegree at hlo
  have he' := mul_le_mul hup (pow_le_pow_right₀ hy1.le he) (pow_nonneg hy0.le _) (by positivity)
  have huv : 1 ≤ (M^(d-2)/2)/(y:ℝ)^d * (3*M)*(y:ℝ)^2 :=
    (hlo.trans he').trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right happrox (by linarith)) (sq_nonneg _))
  have ypow : (y:ℝ)^d=(y:ℝ)^(d-2)*(y:ℝ)^2 := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [ypow] at huv
  field_simp [ne_of_gt hy0] at huv
  have hlow : M^(d-3)*(3*M^2) < (y:ℝ)^(d-3)*(2*(y:ℝ)) := by
    have hl : 3*M^2 < 2*(y:ℝ) := by nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
    exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg (pow_le_pow_left₀ (by linarith) hyM.le _) hl
      (pow_pos (show (0:ℝ)<M by linarith) _) (by positivity)
  have de : d-2=(d-3)+1 := by omega
  rw [de,pow_succ,pow_succ] at huv
  nlinarith only [huv,hlow]

end
end E365Global.Stewart
