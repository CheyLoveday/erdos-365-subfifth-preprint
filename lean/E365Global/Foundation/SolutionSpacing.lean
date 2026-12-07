/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.HeightInfrastructure
import E365Global.Foundation.SolutionNormalizedRoots
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation and normalized solution spacing

Positive denominators separate the two signed primitive representatives.
The local small-solution estimates consume the normalized reciprocal estimate,
not the desired spacing inequality. Large-solution estimates use the same root.
-/

namespace StewartFoundation

/-- Distinct positive-denominator primitive representatives are not proportional. -/
lemma primitive_pair_det_ne_zero {z w : ℤ × ℤ}
    (hz : IsCoprime z.1 z.2) (hw : IsCoprime w.1 w.2)
    (hzpos : 0 < z.2) (hwpos : 0 < w.2) (hne : z ≠ w) :
    z.1 * w.2 - w.1 * z.2 ≠ 0 := by
  intro hdet
  apply hne
  apply positive_primitive_pair_unique hz hw hzpos hwpos
  apply (div_eq_div_iff (by exact_mod_cast hzpos.ne')
    (by exact_mod_cast hwpos.ne')).mpr
  exact_mod_cast sub_eq_zero.mp hdet

/-- A nonzero integer has complex norm at least one. -/
lemma one_le_norm_intCast_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hk

/-- Rational projections with nonzero integral determinant have a definite gap. -/
lemma rational_separation_of_det_ne_zero {x y x' Y : ℤ}
    (hy : 0 < y) (hY : 0 < Y) (hdet : x * Y - x' * y ≠ 0) :
    1 / ((y : ℝ) * (Y : ℝ)) ≤
      ‖(x : ℂ) / (y : ℂ) - (x' : ℂ) / (Y : ℂ)‖ := by
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hYC : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have heq : (x : ℂ) / (y : ℂ) - (x' : ℂ) / (Y : ℂ) =
      ((x * Y - x' * y : ℤ) : ℂ) / ((y : ℂ) * (Y : ℂ)) := by
    push_cast
    field_simp
  rw [heq]
  simp only [norm_div, norm_mul, Complex.norm_intCast, abs_of_pos hyR, abs_of_pos hYR]
  exact div_le_div_of_nonneg_right
    (by simpa only [Complex.norm_intCast] using one_le_norm_intCast_of_ne_zero hdet)
    (mul_pos hyR hYR).le

/-- Positive primitive pairs inherit the rational-projection separation. -/
lemma primitive_rational_separation {z w : ℤ × ℤ}
    (hz : IsCoprime z.1 z.2) (hw : IsCoprime w.1 w.2)
    (hzpos : 0 < z.2) (hwpos : 0 < w.2) (hne : z ≠ w) :
    1 / ((z.2 : ℝ) * (w.2 : ℝ)) ≤
      ‖(z.1 : ℂ) / (z.2 : ℂ) - (w.1 : ℂ) / (w.2 : ℂ)‖ :=
  rational_separation_of_det_ne_zero hzpos hwpos
    (primitive_pair_det_ne_zero hz hw hzpos hwpos hne)

/-- Express the integral determinant through two residuals about the same root. -/
lemma residual_separation_of_det_ne_zero {x y x' Y : ℤ} (α : ℂ)
    (hy : 0 < y) (hY : 0 < Y) (hdet : x * Y - x' * y ≠ 0) :
    1 ≤ (Y : ℝ) * ‖(x : ℂ) - α * (y : ℂ)‖ +
      (y : ℝ) * ‖(x' : ℂ) - α * (Y : ℂ)‖ := by
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have heq : ((x * Y - x' * y : ℤ) : ℂ) =
      ((x : ℂ) - α * (y : ℂ)) * (Y : ℂ) -
        ((x' : ℂ) - α * (Y : ℂ)) * (y : ℂ) := by push_cast; ring
  calc
    1 ≤ ‖((x * Y - x' * y : ℤ) : ℂ)‖ := one_le_norm_intCast_of_ne_zero hdet
    _ ≤ _ := by
      rw [heq]
      have h := norm_sub_le (((x : ℂ) - α * (y : ℂ)) * (Y : ℂ))
        (((x' : ℂ) - α * (Y : ℂ)) * (y : ℂ))
      simpa only [norm_mul, Complex.norm_intCast, abs_of_pos hYR, abs_of_pos hyR,
        mul_comm] using h

/-- The determinant residual estimate applies to distinct positive primitive pairs. -/
lemma primitive_residual_separation {z w : ℤ × ℤ} (α : ℂ)
    (hz : IsCoprime z.1 z.2) (hw : IsCoprime w.1 w.2)
    (hzpos : 0 < z.2) (hwpos : 0 < w.2) (hne : z ≠ w) :
    1 ≤ (w.2 : ℝ) * ‖rootLinearForm α z.1 z.2‖ +
      (z.2 : ℝ) * ‖rootLinearForm α w.1 w.2‖ := by
  exact residual_separation_of_det_ne_zero α hzpos hwpos
    (primitive_pair_det_ne_zero hz hw hzpos hwpos hne)

/-- A close successor forces a positive current residual and bounds its reciprocal. -/
lemma reciprocal_residual_le_of_small_successor {l l' y Y : ℝ}
    (hy : 0 < y) (horder : y ≤ Y)
    (hsep : 1 ≤ Y * l + y * l') (hsmall : l' ≤ 1 / (2 * Y)) :
    0 < l ∧ 1 / l ≤ 2 * Y := by
  have hY : 0 < Y := hy.trans_le horder
  have hratio : y * l' ≤ 1 / 2 := by
    calc
      y * l' ≤ y * (1 / (2 * Y)) := mul_le_mul_of_nonneg_left hsmall hy.le
      _ ≤ Y * (1 / (2 * Y)) := mul_le_mul_of_nonneg_right horder (by positivity)
      _ = 1 / 2 := by field_simp
  have hhalf : 1 / 2 ≤ Y * l := by linarith
  have hlpos : 0 < l := by nlinarith
  refine ⟨hlpos, (div_le_iff₀ hlpos).mpr ?_⟩
  nlinarith

/-- Inequality (58) and determinant separation give the exact two-sevenths factor. -/
lemma normalized_spacing_of_reciprocal_estimate {B l l' y Y : ℝ}
    (hy : 1 ≤ y) (horder : y ≤ Y)
    (hsep : 1 ≤ Y * l + y * l') (hsmall : l' ≤ 1 / (2 * Y))
    (hrecip : (B - 1 / 2) * y - 1 ≤ 1 / l) :
    (2 / 7) * max 1 B ≤ Y / y := by
  have hypos : 0 < y := by linarith
  obtain ⟨_, hbound⟩ := reciprocal_residual_le_of_small_successor
    hypos horder hsep hsmall
  apply (le_div_iff₀ hypos).mpr
  have hB : (2 / 7) * B * y ≤ Y := by nlinarith
  have hone : (2 / 7) * (1 : ℝ) * y ≤ Y := by linarith
  rcases le_total B 1 with h | h
  · rw [max_eq_left h]
    simpa only [mul_one] using hone
  · rwa [max_eq_right h]

/-- Outside the small residual class, the normalized displacement is below seven halves. -/
lemma normalized_root_lt_seven_halves_of_large_residual {B l y : ℝ}
    (hy : 1 ≤ y) (hlarge : 1 / (2 * y) < l)
    (hrecip : (B - 1 / 2) * y - 1 ≤ 1 / l) : B < 7 / 2 := by
  have hypos : 0 < y := by linarith
  have hlpos : 0 < l := lt_trans (by positivity) hlarge
  have hinv : 1 / l < 2 * y := by
    apply (div_lt_iff₀ hlpos).mpr
    have hh := (div_lt_iff₀ (show 0 < 2 * y by positivity)).mp hlarge
    nlinarith
  by_contra h
  have hB : 7 / 2 ≤ B := le_of_not_gt h
  nlinarith

/-- The source weak displacement and normalized-factor bounds follow together. -/
lemma normalized_factor_le_one_of_large_residual {B l y : ℝ}
    (hy : 1 ≤ y) (hlarge : 1 / (2 * y) < l)
    (hrecip : (B - 1 / 2) * y - 1 ≤ 1 / l) :
    B ≤ 7 / 2 ∧ (2 / 7) * max 1 B ≤ 1 := by
  have hB := normalized_root_lt_seven_halves_of_large_residual hy hlarge hrecip
  refine ⟨hB.le, ?_⟩
  have hmax : max 1 B ≤ (7 / 2 : ℝ) := max_le (by norm_num) hB.le
  nlinarith

/-- Actual solution normalization supplies (58); only the successor needs smallness. -/
lemma solution_normalized_small_spacing {r : ℕ} (α : Fin r → ℂ)
    {F : MvPolynomial (Fin 2) ℤ} {n x y b d x' Y : ℤ} (hn : n ≠ 0)
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hsolution : MvPolynomial.eval ![x, y] F = n)
    (hprimitive : IsCoprime x y) (hprimitive' : IsCoprime x' Y)
    (hy : 0 < y) (horder : y ≤ Y) (hne : (x, y) ≠ (x', Y))
    (hdet : x * d - b * y = -1) {j : Fin r}
    (hj : 1 ≤ ‖rootLinearForm (α j) x y‖) {m : ℤ}
    (hm : |(m : ℝ) - (solutionNormalizedRoot (α j) x y b d).re| ≤ 1 / 2)
    (i : Fin r) (hsmall : ‖rootLinearForm (α i) x' Y‖ ≤ 1 / (2 * (Y : ℝ))) :
    (2 / 7) * max 1 ‖solutionNormalizedRoot (α i) x y b d - (m : ℂ)‖ ≤
      (Y : ℝ) / (y : ℝ) := by
  have hY := hy.trans_le horder
  have hprod := solution_prod_linearForms_eq_one α hn hfactor hsolution
  have hL := rootLinearForm_ne_zero hprod
  have hrecip := rounded_reciprocal_le hdet hy hL hj hm i
  rw [norm_sub_rev (m : ℂ)] at hrecip
  exact normalized_spacing_of_reciprocal_estimate
    (by exact_mod_cast (show (1 : ℤ) ≤ y by omega))
    (by exact_mod_cast horder)
    (primitive_residual_separation (α i) hprimitive hprimitive' hy hY hne)
    hsmall hrecip

/-- Stewart's two small primitive solutions are a specialization of the stronger core. -/
lemma solution_normalized_small_spacing_of_both_small {r : ℕ} (α : Fin r → ℂ)
    {F : MvPolynomial (Fin 2) ℤ} {n x y b d x' Y : ℤ} (hn : n ≠ 0)
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hsolution : MvPolynomial.eval ![x, y] F = n)
    (_hsolution' : MvPolynomial.eval ![x', Y] F = n)
    (hprimitive : IsCoprime x y) (hprimitive' : IsCoprime x' Y)
    (hy : 0 < y) (horder : y ≤ Y) (hne : (x, y) ≠ (x', Y))
    (hdet : x * d - b * y = -1) {j : Fin r}
    (hj : 1 ≤ ‖rootLinearForm (α j) x y‖) {m : ℤ}
    (hm : |(m : ℝ) - (solutionNormalizedRoot (α j) x y b d).re| ≤ 1 / 2)
    (i : Fin r) (_hsmall : ‖rootLinearForm (α i) x y‖ ≤ 1 / (2 * (y : ℝ)))
    (hsmall' : ‖rootLinearForm (α i) x' Y‖ ≤ 1 / (2 * (Y : ℝ))) :
    (2 / 7) * max 1 ‖solutionNormalizedRoot (α i) x y b d - (m : ℂ)‖ ≤
      (Y : ℝ) / (y : ℝ) :=
  solution_normalized_small_spacing α hn hfactor hsolution hprimitive hprimitive'
    hy horder hne hdet hj hm i hsmall'

/-- Outside Stewart's small class, actual normalization bounds the factor by one. -/
lemma solution_normalized_outside_factor_bound {r : ℕ} (α : Fin r → ℂ)
    {F : MvPolynomial (Fin 2) ℤ} {n x y b d : ℤ} (hn : n ≠ 0)
    (hfactor : MvPolynomial.map (Int.castRingHom ℂ) F =
      MvPolynomial.C (n : ℂ) * ∏ i,
        (MvPolynomial.X 0 - MvPolynomial.C (α i) * MvPolynomial.X 1))
    (hsolution : MvPolynomial.eval ![x, y] F = n)
    (hy : 0 < y) (hdet : x * d - b * y = -1) {j : Fin r}
    (hj : 1 ≤ ‖rootLinearForm (α j) x y‖) {m : ℤ}
    (hm : |(m : ℝ) - (solutionNormalizedRoot (α j) x y b d).re| ≤ 1 / 2)
    (i : Fin r) (hlarge : 1 / (2 * (y : ℝ)) < ‖rootLinearForm (α i) x y‖) :
    ‖solutionNormalizedRoot (α i) x y b d - (m : ℂ)‖ ≤ 7 / 2 ∧
      (2 / 7) * max 1 ‖solutionNormalizedRoot (α i) x y b d - (m : ℂ)‖ ≤ 1 := by
  have hprod := solution_prod_linearForms_eq_one α hn hfactor hsolution
  have hrecip := rounded_reciprocal_le hdet hy (rootLinearForm_ne_zero hprod) hj hm i
  rw [norm_sub_rev (m : ℂ)] at hrecip
  exact normalized_factor_le_one_of_large_residual
    (by exact_mod_cast (show (1 : ℤ) ≤ y by omega)) hlarge hrecip

/-- Two approximants to the same root give the natural-power gap before division. -/
lemma same_root_power_gap {x y x' Y : ℤ} {r : ℕ} (hr : 1 ≤ r)
    (hy : 0 < y) (horder : y ≤ Y) (hdet : x * Y - x' * y ≠ 0)
    (α : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hx : ‖(x : ℂ) / (y : ℂ) - α‖ ≤ C / (y : ℝ) ^ r)
    (hx' : ‖(x' : ℂ) / (Y : ℂ) - α‖ ≤ C / (Y : ℝ) ^ r) :
    (y : ℝ) ^ (r - 1) ≤ 2 * C * (Y : ℝ) := by
  have hY : 0 < Y := hy.trans_le horder
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  have horderR : (y : ℝ) ≤ Y := by exact_mod_cast horder
  have hpow : (y : ℝ) ^ r ≤ (Y : ℝ) ^ r :=
    pow_le_pow_left₀ hyR.le horderR r
  have herror : ‖(x : ℂ) / (y : ℂ) - (x' : ℂ) / (Y : ℂ)‖ ≤
      2 * C / (y : ℝ) ^ r := by
    calc
      _ ≤ ‖(x : ℂ) / (y : ℂ) - α‖ + ‖(x' : ℂ) / (Y : ℂ) - α‖ := by
        simpa only [norm_sub_rev α ((x' : ℂ) / (Y : ℂ))] using
          norm_sub_le_norm_sub_add_norm_sub ((x : ℂ) / (y : ℂ)) α ((x' : ℂ) / (Y : ℂ))
      _ ≤ C / (y : ℝ) ^ r + C / (Y : ℝ) ^ r := add_le_add hx hx'
      _ ≤ C / (y : ℝ) ^ r + C / (y : ℝ) ^ r := by
        exact add_le_add le_rfl (div_le_div_of_nonneg_left hC (pow_pos hyR r) hpow)
      _ = _ := by ring
  have hsep := rational_separation_of_det_ne_zero hy hY hdet
  have hquot : 1 / ((y : ℝ) * (Y : ℝ)) ≤ 2 * C / (y : ℝ) ^ r :=
    hsep.trans herror
  have hclear := (div_le_div_iff₀ (mul_pos hyR hYR) (pow_pos hyR r)).mp hquot
  have he : r = (r - 1) + 1 := by omega
  rw [he, pow_succ] at hclear
  have hmul : (y : ℝ) ^ (r - 1) * (y : ℝ) ≤
      (2 * C * (Y : ℝ)) * (y : ℝ) := by nlinarith [hclear]
  exact (mul_le_mul_iff_of_pos_right hyR).mp hmul

/-- An explicit coefficient comparison gives Stewart's normalized large gap. -/
lemma same_root_normalized_power_gap {x y x' Y : ℤ} {r : ℕ} (hr : 2 ≤ r)
    (hy : 0 < y) (horder : y ≤ Y) (hdet : x * Y - x' * y ≠ 0)
    (α : ℂ) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hx : ‖(x : ℂ) / (y : ℂ) - α‖ ≤ C / (y : ℝ) ^ r)
    (hx' : ‖(x' : ℂ) / (Y : ℂ) - α‖ ≤ C / (Y : ℝ) ^ r)
    (hcoefficient : 2 * C ≤ M ^ (r - 2)) :
    (y : ℝ) ^ (r - 1) / M ^ (r - 2) ≤ (Y : ℝ) := by
  apply (div_le_iff₀ (pow_pos hM _)).mpr
  have hY : (0 : ℝ) ≤ Y := by exact_mod_cast (hy.trans_le horder).le
  exact (same_root_power_gap (by omega) hy horder hdet α hC hx hx').trans
    (by nlinarith [mul_le_mul_of_nonneg_right hcoefficient hY])

end StewartFoundation
