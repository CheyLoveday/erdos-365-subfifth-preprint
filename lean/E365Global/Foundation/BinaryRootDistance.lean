/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.ComplexRootDistance
import E365Global.Foundation.GeneralProjectiveLaws
import E365Global.Foundation.FixedDegreeDiscriminantDegreeDrop
import E365Global.Foundation.FixedDegreeDiscriminantSingleInfinity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root distance in the two binary charts

The supplied homogeneous degree is retained. A nonzero fixed discriminant allows
one degree loss, whose leading-coefficient correction is absorbed by Mahler
measure. Each chart uses its own measure. Quotients have explicit nonzero
denominators, and divided conclusions have explicitly positive denominators.
-/

open Polynomial

namespace StewartFoundation

/-- Natural powers and the nonnegative square root give a nonnegative coefficient. -/
lemma rootDistanceConstant_nonneg (n : ℕ) : 0 ≤ rootDistanceConstant n := by
  unfold rootDistanceConstant
  positivity

/-- At positive degree, both factors in the exact coefficient are positive. -/
lemma rootDistanceConstant_pos {n : ℕ} (hn : 0 < n) : 0 < rootDistanceConstant n := by
  unfold rootDistanceConstant
  have hnc : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (by positivity) (pow_pos (Real.sqrt_pos.mpr hnc) _)

/-- The exact root-distance coefficient increases on positive natural degrees. -/
lemma rootDistanceConstant_monotone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    rootDistanceConstant m ≤ rootDistanceConstant n := by
  have hmn' : m - 1 ≤ n - 1 := Nat.sub_le_sub_right hmn 1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hs : (Real.sqrt (m : ℝ)) ^ (m - 1) ≤
      (Real.sqrt (n : ℝ)) ^ (n - 1) := by
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by
      exact_mod_cast hmn)) _).trans
      (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hn) hmn')
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn') hs
    (by positivity) (by positivity)

end StewartFoundation

namespace Polynomial

/-- The single-infinity correction remains exact after taking the norm and square root. -/
lemma sqrt_norm_fixedDegreeDiscr_of_natDegree_eq_pred {p : ℂ[X]} {r : ℕ}
    (hr : 2 ≤ r) (hp : p.natDegree = r - 1) :
    Real.sqrt ‖fixedDegreeDiscr p r‖ = ‖p.leadingCoeff‖ * Real.sqrt ‖p.discr‖ := by
  rw [fixedDegreeDiscr_of_natDegree_eq_pred hr hp, norm_mul, norm_pow,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- A nonzero fixed discriminant gives the supplied-degree root-distance estimate,
including exactly one lost affine degree. -/
theorem exists_closest_root_distance_le_fixedDegree (p : ℂ[X]) {r : ℕ}
    (hr : 3 ≤ r) (hp : p.natDegree ≤ r) (hD : fixedDegreeDiscr p r ≠ 0) (z : ℂ) :
    ∃ α ∈ p.roots, (∀ β ∈ p.roots, ‖z - α‖ ≤ ‖z - β‖) ∧
      Real.sqrt ‖fixedDegreeDiscr p r‖ * ‖z - α‖ ≤
        StewartFoundation.rootDistanceConstant r * p.mahlerMeasure ^ (r - 2) * ‖p.eval z‖ := by
  have hlo : r - 1 ≤ p.natDegree := natDegree_ge_of_fixedDegreeDiscr_ne_zero (by omega) hD
  obtain ⟨α, hα, hclosest, hbound⟩ :=
    StewartFoundation.exists_closest_root_distance_le p (by omega) z
  refine ⟨α, hα, hclosest, ?_⟩
  by_cases hfull : p.natDegree = r
  · simpa [fixedDegreeDiscr_eq_discr hfull, hfull] using hbound
  · have hdrop : p.natDegree = r - 1 := by omega
    rw [sqrt_norm_fixedDegreeDiscr_of_natDegree_eq_pred (by omega) hdrop]
    have hmul := mul_le_mul_of_nonneg_left hbound (norm_nonneg p.leadingCoeff)
    have hexp : p.natDegree - 2 = r - 3 := by omega
    have hcoef := StewartFoundation.rootDistanceConstant_monotone
      (m := p.natDegree) (n := r) (by omega) hp
    have hM : ‖p.leadingCoeff‖ * p.mahlerMeasure ^ (r - 3) ≤
        p.mahlerMeasure * p.mahlerMeasure ^ (r - 3) :=
      mul_le_mul_of_nonneg_right (leadingCoeff_le_mahlerMeasure p)
        (pow_nonneg p.mahlerMeasure_nonneg _)
    have hprod := mul_le_mul hcoef hM
      (mul_nonneg (norm_nonneg _) (pow_nonneg p.mahlerMeasure_nonneg _)) (by
        unfold StewartFoundation.rootDistanceConstant
        positivity)
    have hlast := mul_le_mul_of_nonneg_right hprod (norm_nonneg (p.eval z))
    have hsucc : r - 2 = (r - 3) + 1 := by omega
    calc
      _ ≤ ‖p.leadingCoeff‖ *
          (StewartFoundation.rootDistanceConstant p.natDegree *
            p.mahlerMeasure ^ (p.natDegree - 2) * ‖p.eval z‖) := by
        simpa [mul_assoc] using hmul
      _ = (StewartFoundation.rootDistanceConstant p.natDegree *
          (‖p.leadingCoeff‖ * p.mahlerMeasure ^ (r - 3))) * ‖p.eval z‖ := by
        rw [hexp]
        ring
      _ ≤ (StewartFoundation.rootDistanceConstant r *
          (p.mahlerMeasure * p.mahlerMeasure ^ (r - 3))) * ‖p.eval z‖ := hlast
      _ = _ := by rw [hsucc, pow_succ]; ring

end Polynomial

namespace MvPolynomial

/-- The right chart also commutes with a coefficient ring homomorphism. -/
lemma affineChartRight_map {R S : Type*} [CommRing R] [CommRing S]
    (F : MvPolynomial (Fin 2) R) (φ : R →+* S) :
    affineChartRight (map φ F) = (affineChartRight F).map φ := by
  calc
    affineChartRight (map φ F) =
        affineChartLeft (rename (Equiv.swap (0 : Fin 2) 1) (map φ F)) := by simp
    _ = affineChartLeft (map φ (rename (Equiv.swap (0 : Fin 2) 1) F)) := by
      rw [map_rename]
    _ = (affineChartLeft (rename (Equiv.swap (0 : Fin 2) 1) F)).map φ :=
      affineChartLeft_map _ φ
    _ = _ := by simp

namespace IsHomogeneous

variable {F : MvPolynomial (Fin 2) ℂ} {r : ℕ}

/-- Left-chart evaluation is an exact norm identity, including signed complex coordinates. -/
lemma norm_eval_affineChartLeft (hF : F.IsHomogeneous r) (x y : ℂ) (hy : y ≠ 0) :
    ‖eval ![x, y] F‖ = ‖(affineChartLeft F).eval (x / y)‖ * ‖y‖ ^ r := by
  rw [hF.eval_affineChartLeft ![x, y] (by simpa using hy)]
  simp [norm_pow]

/-- Right-chart evaluation has the analogous norm identity with the first coordinate nonzero. -/
lemma norm_eval_affineChartRight (hF : F.IsHomogeneous r) (x y : ℂ) (hx : x ≠ 0) :
    ‖eval ![x, y] F‖ = ‖(affineChartRight F).eval (y / x)‖ * ‖x‖ ^ r := by
  rw [hF.eval_affineChartRight ![x, y] (by simpa using hx)]
  simp [norm_pow]

/-- The left chart's multiplied root-distance estimate retains the supplied degree. -/
theorem exists_closest_root_distance_le_left_mul (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) (hD : fixedDegreeDiscr F r ≠ 0) (x y : ℂ) (hy : y ≠ 0) :
    ∃ α ∈ (affineChartLeft F).roots,
      (∀ β ∈ (affineChartLeft F).roots, ‖x / y - α‖ ≤ ‖x / y - β‖) ∧
      Real.sqrt ‖fixedDegreeDiscr F r‖ * ‖x / y - α‖ * ‖y‖ ^ r ≤
        StewartFoundation.rootDistanceConstant r * (affineChartLeft F).mahlerMeasure ^ (r - 2) *
          ‖eval ![x, y] F‖ := by
  obtain ⟨α, hα, hclosest, hbound⟩ :=
    (affineChartLeft F).exists_closest_root_distance_le_fixedDegree hr
      hF.natDegree_affineChartLeft_le hD (x / y)
  refine ⟨α, hα, hclosest, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hbound (pow_nonneg (norm_nonneg y) r)
  simpa [hF.norm_eval_affineChartLeft x y hy, mul_assoc, fixedDegreeDiscr] using hmul

/-- The right chart uses its own Mahler measure, and the accepted canonical chart law. -/
theorem exists_closest_root_distance_le_right_mul (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) (hD : fixedDegreeDiscr F r ≠ 0) (x y : ℂ) (hx : x ≠ 0) :
    ∃ α ∈ (affineChartRight F).roots,
      (∀ β ∈ (affineChartRight F).roots, ‖y / x - α‖ ≤ ‖y / x - β‖) ∧
      Real.sqrt ‖fixedDegreeDiscr F r‖ * ‖y / x - α‖ * ‖x‖ ^ r ≤
        StewartFoundation.rootDistanceConstant r * (affineChartRight F).mahlerMeasure ^ (r - 2) *
          ‖eval ![x, y] F‖ := by
  have hDr : Polynomial.fixedDegreeDiscr (affineChartRight F) r ≠ 0 := by
    rwa [← hF.fixedDegreeDiscr_eq_rightChart (by omega)]
  obtain ⟨α, hα, hclosest, hbound⟩ :=
    (affineChartRight F).exists_closest_root_distance_le_fixedDegree hr
      hF.natDegree_affineChartRight_le hDr (y / x)
  refine ⟨α, hα, hclosest, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hbound (pow_nonneg (norm_nonneg x) r)
  simpa [← hF.fixedDegreeDiscr_eq_rightChart (by omega),
    hF.norm_eval_affineChartRight x y hx, mul_assoc] using hmul

/-- The denominator of a binary divided estimate is positive exactly under its stated guards. -/
lemma root_distance_denominator_pos (hD : fixedDegreeDiscr F r ≠ 0)
    {y : ℂ} (hy : y ≠ 0) :
    0 < Real.sqrt ‖fixedDegreeDiscr F r‖ * ‖y‖ ^ r := by
  exact mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hD)) (pow_pos (norm_pos_iff.mpr hy) _)

/-- Divide the left-chart bound only after establishing positivity of both factors. -/
theorem exists_closest_root_distance_le_left (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) (hD : fixedDegreeDiscr F r ≠ 0) (x y : ℂ) (hy : y ≠ 0) :
    ∃ α ∈ (affineChartLeft F).roots,
      (∀ β ∈ (affineChartLeft F).roots, ‖x / y - α‖ ≤ ‖x / y - β‖) ∧
      ‖x / y - α‖ ≤
        (StewartFoundation.rootDistanceConstant r * (affineChartLeft F).mahlerMeasure ^ (r - 2) *
          ‖eval ![x, y] F‖) / (Real.sqrt ‖fixedDegreeDiscr F r‖ * ‖y‖ ^ r) := by
  obtain ⟨α, hα, hclosest, hbound⟩ := hF.exists_closest_root_distance_le_left_mul hr hD x y hy
  refine ⟨α, hα, hclosest, (le_div_iff₀ (root_distance_denominator_pos hD hy)).mpr ?_⟩
  simpa [mul_comm, mul_left_comm, mul_assoc] using hbound

/-- Divide the right-chart bound with the first coordinate as denominator. -/
theorem exists_closest_root_distance_le_right (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) (hD : fixedDegreeDiscr F r ≠ 0) (x y : ℂ) (hx : x ≠ 0) :
    ∃ α ∈ (affineChartRight F).roots,
      (∀ β ∈ (affineChartRight F).roots, ‖y / x - α‖ ≤ ‖y / x - β‖) ∧
      ‖y / x - α‖ ≤
        (StewartFoundation.rootDistanceConstant r * (affineChartRight F).mahlerMeasure ^ (r - 2) *
          ‖eval ![x, y] F‖) / (Real.sqrt ‖fixedDegreeDiscr F r‖ * ‖x‖ ^ r) := by
  obtain ⟨α, hα, hclosest, hbound⟩ := hF.exists_closest_root_distance_le_right_mul hr hD x y hx
  refine ⟨α, hα, hclosest, (le_div_iff₀ (root_distance_denominator_pos hD hx)).mpr ?_⟩
  simpa [mul_comm, mul_left_comm, mul_assoc] using hbound

end IsHomogeneous

/-- Integer evaluation commutes exactly with the complex cast, for signed coordinates. -/
lemma eval_map_intCast_pair (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    eval ![(x : ℂ), (y : ℂ)] (map (Int.castRingHom ℂ) F) = (eval ![x, y] F : ℂ) := by
  have hvec : (Int.castRingHom ℂ) ∘ ![x, y] = ![(x : ℂ), (y : ℂ)] := by
    funext i
    fin_cases i <;> simp
  rw [← hvec, ← map_eval]
  rfl

namespace IsHomogeneous

variable {F : MvPolynomial (Fin 2) ℤ} {r : ℕ}

/-- Stewart's left binary chart over integers, with absolute values as complex-cast norms. -/
theorem exists_closest_root_distance_le_left_int (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) (hD : fixedDegreeDiscr F r ≠ 0) (x y : ℤ) (hy : y ≠ 0) :
    ∃ α ∈ ((affineChartLeft F).map (Int.castRingHom ℂ)).roots,
      (∀ β ∈ ((affineChartLeft F).map (Int.castRingHom ℂ)).roots,
        ‖(x : ℂ) / (y : ℂ) - α‖ ≤ ‖(x : ℂ) / (y : ℂ) - β‖) ∧
      ‖(x : ℂ) / (y : ℂ) - α‖ ≤
        (StewartFoundation.rootDistanceConstant r *
          ((affineChartLeft F).map (Int.castRingHom ℂ)).mahlerMeasure ^ (r - 2) *
          ‖(eval ![x, y] F : ℂ)‖) /
        (Real.sqrt ‖((fixedDegreeDiscr F r : ℤ) : ℂ)‖ * ‖(y : ℂ)‖ ^ r) := by
  have hDc : fixedDegreeDiscr (map (Int.castRingHom ℂ) F) r ≠ 0 := by
    simpa [fixedDegreeDiscr_map] using hD
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  simpa only [affineChartLeft_map, fixedDegreeDiscr_map, eval_map_intCast_pair,
    Int.coe_castRingHom] using
    (hF.map (Int.castRingHom ℂ)).exists_closest_root_distance_le_left hr hDc
      (x : ℂ) (y : ℂ) hyc

/-- Stewart's right binary chart over integers, without identifying the two Mahler measures. -/
theorem exists_closest_root_distance_le_right_int (hF : F.IsHomogeneous r)
    (hr : 3 ≤ r) (hD : fixedDegreeDiscr F r ≠ 0) (x y : ℤ) (hx : x ≠ 0) :
    ∃ α ∈ ((affineChartRight F).map (Int.castRingHom ℂ)).roots,
      (∀ β ∈ ((affineChartRight F).map (Int.castRingHom ℂ)).roots,
        ‖(y : ℂ) / (x : ℂ) - α‖ ≤ ‖(y : ℂ) / (x : ℂ) - β‖) ∧
      ‖(y : ℂ) / (x : ℂ) - α‖ ≤
        (StewartFoundation.rootDistanceConstant r *
          ((affineChartRight F).map (Int.castRingHom ℂ)).mahlerMeasure ^ (r - 2) *
          ‖(eval ![x, y] F : ℂ)‖) /
        (Real.sqrt ‖((fixedDegreeDiscr F r : ℤ) : ℂ)‖ * ‖(x : ℂ)‖ ^ r) := by
  have hDc : fixedDegreeDiscr (map (Int.castRingHom ℂ) F) r ≠ 0 := by
    simpa [fixedDegreeDiscr_map] using hD
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  simpa only [affineChartRight_map, fixedDegreeDiscr_map, eval_map_intCast_pair,
    Int.coe_castRingHom] using
    (hF.map (Int.castRingHom ℂ)).exists_closest_root_distance_le_right hr hDc
      (x : ℂ) (y : ℂ) hxc

end IsHomogeneous

end MvPolynomial
