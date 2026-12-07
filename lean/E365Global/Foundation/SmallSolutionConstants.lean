/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.BinaryMahlerDiscriminant
import E365Global.Foundation.HeightInfrastructure
import E365Global.Foundation.SolutionSpacing

/-!
# Exact constants for Stewart's small solutions

Real powers retain the source constants. Natural powers retain the degree.
The zero-log case `|n| = 1` is included throughout.
-/

namespace StewartFoundation

noncomputable def smallMahlerBase : ℝ := (41 : ℝ) ^ (1 / 2 : ℝ) / (3 : ℝ) ^ (1 / 4 : ℝ)

noncomputable def smallThetaOne : ℝ := 1 - Real.log (7 / 2) / Real.log smallMahlerBase

noncomputable def smallTheta (r : ℕ) (ε : ℝ) : ℝ :=
  min (ε * r / (2 + ε * r)) smallThetaOne

/-- The exact degree comparison needs only induction, not a real-variable estimate. -/
lemma degree_sq_le_three_pow_pred {r : ℕ} (hr : 3 ≤ r) : r ^ 2 ≤ 3 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    calc
      (r + 1) ^ 2 ≤ 3 * r ^ 2 := by nlinarith only [hr]
      _ ≤ 3 * 3 ^ (r - 1) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (r + 1 - 1) := by
        rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]
        omega

/-- Taking an exact positive root gives Stewart's degree-uniform denominator. -/
lemma degree_rpow_inv_le_three_quarter {r : ℕ} (hr : 3 ≤ r) :
    (r : ℝ) ^ (((2 * (r - 1) : ℕ) : ℝ)⁻¹) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := by
  have hp : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) :=
    by exact_mod_cast (show 0 < r - 1 by omega)
  have hdegree : (r : ℝ) ^ 2 ≤ (3 : ℝ) ^ (r - 1) := by
    exact_mod_cast degree_sq_le_three_pow_pred hr
  have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
    hdegree (by positivity : (0 : ℝ) ≤ (4 * (r - 1 : ℕ) : ℝ)⁻¹)
  rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ r),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3)] at hroot
  norm_num only [Nat.cast_ofNat] at hroot
  have hleft : (2 : ℝ) * (4 * (r - 1 : ℕ) : ℝ)⁻¹ =
      ((2 * (r - 1) : ℕ) : ℝ)⁻¹ := by
    push_cast
    field_simp [ne_of_gt hp]
    ring
  have hright : ((r - 1 : ℕ) : ℝ) * (4 * (r - 1 : ℕ) : ℝ)⁻¹ = 1 / 4 := by
    field_simp [ne_of_gt hp]
  simpa only [hleft, hright] using hroot

private lemma smallMahlerBase_pos : 0 < smallMahlerBase := by
  unfold smallMahlerBase
  positivity

private lemma smallMahlerBase_pow_four : smallMahlerBase ^ 4 = (1681 / 3 : ℝ) := by
  unfold smallMahlerBase
  rw [div_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 41),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The logarithmic saving is positive because the exact base exceeds seven halves. -/
lemma seven_halves_lt_smallMahlerBase : (7 / 2 : ℝ) < smallMahlerBase := by
  by_contra h
  have hpow := pow_le_pow_left₀ smallMahlerBase_pos.le (le_of_not_gt h) 4
  rw [smallMahlerBase_pow_four] at hpow
  norm_num at hpow

lemma smallThetaOne_pos : 0 < smallThetaOne := by
  have hq : 1 < smallMahlerBase := (by norm_num : (1 : ℝ) < 7 / 2).trans
    seven_halves_lt_smallMahlerBase
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 7 / 2)
    seven_halves_lt_smallMahlerBase
  unfold smallThetaOne
  have := (div_lt_one (Real.log_pos hq)).2 hlog
  linarith

lemma smallThetaOne_lt_one : smallThetaOne < 1 := by
  have hq : 1 < smallMahlerBase := (by norm_num : (1 : ℝ) < 7 / 2).trans
    seven_halves_lt_smallMahlerBase
  unfold smallThetaOne
  have : 0 < Real.log (7 / 2 : ℝ) / Real.log smallMahlerBase :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos hq)
  linarith

lemma smallTheta_pos {r : ℕ} {ε : ℝ} (hr : 3 ≤ r) (hε : 0 < ε) :
    0 < smallTheta r ε := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  exact lt_min (div_pos (mul_pos hε hrr) (by positivity)) smallThetaOne_pos

lemma smallTheta_lt_one (r : ℕ) (ε : ℝ) : smallTheta r ε < 1 :=
  (min_le_right _ _).trans_lt smallThetaOne_lt_one

private lemma log_smallMahlerBase :
    Real.log smallMahlerBase = (1 / 2 : ℝ) * Real.log 41 - (1 / 4 : ℝ) * Real.log 3 := by
  unfold smallMahlerBase
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]

/-- Source (55) and Mahler's discriminant inequality imply the exact source (61). -/
lemma small_mahler_lower_bound {r : ℕ} {ε N M D : ℝ} (hr : 3 ≤ r)
    (_hε : 0 < ε) (hN : 1 ≤ N) (hM : 0 ≤ M)
    (hlo : (41 * N ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤ D)
    (hhi : D ≤ (r : ℝ) ^ r * M ^ (2 * (r - 1))) :
    smallMahlerBase ^ r * N ^ (1 + ε * r / 2) ≤ M := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hp : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) :=
    by exact_mod_cast (show 0 < r - 1 by omega)
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hsource : 0 < (41 * N ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) := by positivity
  have hcombined := hlo.trans hhi
  have hMp : 0 < M := by
    by_contra! h
    have hzero : M = 0 := le_antisymm h hM
    rw [hzero, zero_pow (by omega : 2 * (r - 1) ≠ 0), mul_zero] at hcombined
    exact (not_lt_of_ge hcombined) hsource
  have hlogs := Real.log_le_log hsource hcombined
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hNp, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlogs
  push_cast at hlogs
  have hdegree : (r : ℝ) ^ 2 ≤ (3 : ℝ) ^ (r - 1) := by
    exact_mod_cast degree_sq_le_three_pow_pred hr
  have hlogdegree := Real.log_le_log (pow_pos hrr 2) hdegree
  rw [Real.log_pow, Real.log_pow] at hlogdegree
  norm_num only [Nat.cast_ofNat] at hlogdegree
  have hcand : 0 < smallMahlerBase ^ r * N ^ (1 + ε * r / 2) := by
    exact mul_pos (pow_pos smallMahlerBase_pos _) (Real.rpow_pos_of_pos hNp _)
  apply (Real.log_le_log_iff hcand hMp).mp
  rw [Real.log_mul (ne_of_gt (pow_pos smallMahlerBase_pos _)) (by positivity), Real.log_pow,
    Real.log_rpow hNp, log_smallMahlerBase]
  have halgebra :
      2 * ((r - 1 : ℕ) : ℝ) *
        ((r : ℝ) * ((1 / 2 : ℝ) * Real.log 41 - (1 / 4 : ℝ) * Real.log 3) +
          (1 + ε * r / 2) * Real.log N) =
      (r : ℝ) * ((r - 1 : ℕ) : ℝ) *
        (Real.log 41 + (2 / (r : ℝ) + ε) * Real.log N) -
          ((r : ℝ) / 2) * (((r - 1 : ℕ) : ℝ) * Real.log 3) := by
    field_simp
    ring
  have hscaled :
      2 * ((r - 1 : ℕ) : ℝ) *
        ((r : ℝ) * ((1 / 2 : ℝ) * Real.log 41 - (1 / 4 : ℝ) * Real.log 3) +
          (1 + ε * r / 2) * Real.log N) ≤
      2 * ((r - 1 : ℕ) : ℝ) * Real.log M := by
    rw [halgebra]
    linarith only [hlogs,
      mul_le_mul_of_nonneg_left hlogdegree (show 0 ≤ (r : ℝ) / 2 by positivity)]
  exact (mul_le_mul_iff_right₀ (show 0 < 2 * ((r - 1 : ℕ) : ℝ) by positivity)).mp hscaled

/-- The source lower bound is strictly above one, including `N = 1`. -/
lemma one_lt_of_small_mahler_lower_bound {r : ℕ} {ε N M : ℝ} (hr : 3 ≤ r)
    (hε : 0 < ε) (hN : 1 ≤ N)
    (hM : smallMahlerBase ^ r * N ^ (1 + ε * r / 2) ≤ M) : 1 < M := by
  have hq : 1 < smallMahlerBase := (by norm_num : (1 : ℝ) < 7 / 2).trans
    seven_halves_lt_smallMahlerBase
  have hNpow : 1 ≤ N ^ (1 + ε * r / 2 : ℝ) := Real.one_le_rpow hN (by positivity)
  have hqpow : 1 < smallMahlerBase ^ r := one_lt_pow₀ hq (by omega)
  exact (hqpow.trans_le (le_mul_of_one_le_right (by positivity) hNpow)).trans_le hM

/-- The total denominator is positive even when `log N = 0`. -/
lemma small_log_denominator_pos {r : ℕ} {ε N : ℝ} (hr : 3 ≤ r)
    (hε : 0 < ε) (hN : 1 ≤ N) :
    0 < (1 + ε * r / 2) * Real.log N + r * Real.log smallMahlerBase := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hq : 1 < smallMahlerBase := (by norm_num : (1 : ℝ) < 7 / 2).trans
    seven_halves_lt_smallMahlerBase
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (Real.log_nonneg hN))
    (mul_pos hrr (Real.log_pos hq))

/-- Source (62) is a weighted-ratio estimate with a possibly zero first weight. -/
lemma small_log_ratio_le {r : ℕ} {ε N : ℝ} (hr : 3 ≤ r)
    (hε : 0 < ε) (hN : 1 ≤ N) :
    (Real.log N + r * Real.log (7 / 2)) /
        ((1 + ε * r / 2) * Real.log N + r * Real.log smallMahlerBase) ≤
      max (2 / (2 + ε * r)) (Real.log (7 / 2) / Real.log smallMahlerBase) := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hq : 1 < smallMahlerBase := (by norm_num : (1 : ℝ) < 7 / 2).trans
    seven_halves_lt_smallMahlerBase
  let K := max (2 / (2 + ε * r)) (Real.log (7 / 2) / Real.log smallMahlerBase)
  have hfirst : 1 ≤ K * (1 + ε * r / 2) := by
    have h := (div_le_iff₀ (show 0 < 2 + ε * r by positivity)).mp
      (le_max_left (2 / (2 + ε * r)) (Real.log (7 / 2) / Real.log smallMahlerBase))
    dsimp [K]
    nlinarith only [h]
  have hsecond : Real.log (7 / 2) ≤ K * Real.log smallMahlerBase :=
    (div_le_iff₀ (Real.log_pos hq)).mp (le_max_right _ _)
  apply (div_le_iff₀ (small_log_denominator_pos hr hε hN)).mpr
  have hNlog := mul_le_mul_of_nonneg_right hfirst (Real.log_nonneg hN)
  have hrlog := mul_le_mul_of_nonneg_left hsecond hrr.le
  dsimp [K] at *
  nlinarith only [hNlog, hrlog]

/-- Exact source (63), derived from (61), with no division by `log N`. -/
lemma small_power_gain {r : ℕ} {ε N M : ℝ} (hr : 3 ≤ r)
    (hε : 0 < ε) (hN : 1 ≤ N)
    (hM : smallMahlerBase ^ r * N ^ (1 + ε * r / 2) ≤ M) :
    M ^ smallTheta r ε ≤ (2 / 7 : ℝ) ^ r * M / N := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hMone := one_lt_of_small_mahler_lower_bound hr hε hN hM
  have hMp : 0 < M := zero_lt_one.trans hMone
  have hq : 1 < smallMahlerBase := (by norm_num : (1 : ℝ) < 7 / 2).trans
    seven_halves_lt_smallMahlerBase
  have hθone := smallTheta_lt_one r ε
  have hfirst : 1 ≤ (1 - smallTheta r ε) * (1 + ε * r / 2) := by
    have h := (le_div_iff₀ (show 0 < 2 + ε * r by positivity)).mp
      (min_le_left (ε * r / (2 + ε * r)) smallThetaOne)
    change smallTheta r ε * (2 + ε * r) ≤ ε * r at h
    nlinarith only [h]
  have hsecond : Real.log (7 / 2) ≤ (1 - smallTheta r ε) * Real.log smallMahlerBase := by
    have h : Real.log (7 / 2) / Real.log smallMahlerBase ≤ 1 - smallTheta r ε := by
      have hmin := min_le_right (ε * r / (2 + ε * r)) smallThetaOne
      change smallTheta r ε ≤ 1 - Real.log (7 / 2) / Real.log smallMahlerBase at hmin
      linarith
    exact (div_le_iff₀ (Real.log_pos hq)).mp h
  have hlogM := Real.log_le_log
    (mul_pos (pow_pos smallMahlerBase_pos _) (Real.rpow_pos_of_pos hNp _)) hM
  rw [Real.log_mul (ne_of_gt (pow_pos smallMahlerBase_pos _)) (by positivity), Real.log_pow,
    Real.log_rpow hNp] at hlogM
  have hmain : smallTheta r ε * Real.log M ≤
      Real.log M - r * Real.log (7 / 2) - Real.log N := by
    have h1 := mul_le_mul_of_nonneg_left hlogM (show 0 ≤ 1 - smallTheta r ε by linarith)
    have h2 := mul_le_mul_of_nonneg_right hfirst (Real.log_nonneg hN)
    have h3 := mul_le_mul_of_nonneg_left hsecond hrr.le
    nlinarith only [h1, h2, h3]
  apply (Real.rpow_le_iff_le_log hMp (by positivity)).mpr
  rw [Real.log_div (by positivity) hNp.ne', Real.log_mul (by positivity) hMp.ne',
    Real.log_pow, show (2 / 7 : ℝ) = (7 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith only [hmain]

/-- The canonical integer-form adapter derives all constants directly from source (55). -/
lemma small_solution_constants_of_discriminant
    {G : MvPolynomial (Fin 2) ℤ} {r : ℕ} {ε : ℝ} {n : ℤ}
    (hG : G.IsHomogeneous r) (hr : 3 ≤ r) (hε : 0 < ε) (hn : n ≠ 0)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr G r : ℤ) : ℂ)‖) :
    smallMahlerBase ^ r * ‖(n : ℂ)‖ ^ (1 + ε * r / 2) ≤
        integerMahlerMeasure (MvPolynomial.affineChartLeft G) ∧
      1 < integerMahlerMeasure (MvPolynomial.affineChartLeft G) ∧
      0 < smallTheta r ε ∧
      integerMahlerMeasure (MvPolynomial.affineChartLeft G) ^ smallTheta r ε ≤
        (2 / 7 : ℝ) ^ r * integerMahlerMeasure (MvPolynomial.affineChartLeft G) / ‖(n : ℂ)‖ := by
  have hN := one_le_norm_intCast_of_ne_zero hn
  have hupper := hG.norm_fixedDegreeDiscr_le_mahlerMeasure_left_int hr
  change ‖((MvPolynomial.fixedDegreeDiscr G r : ℤ) : ℂ)‖ ≤
    (r : ℝ) ^ r * integerMahlerMeasure (MvPolynomial.affineChartLeft G) ^ (2 * (r - 1)) at hupper
  have hM := small_mahler_lower_bound hr hε hN (integerMahlerMeasure_nonneg _) hD hupper
  exact ⟨hM, one_lt_of_small_mahler_lower_bound hr hε hN hM,
    smallTheta_pos hr hε, small_power_gain hr hε hN hM⟩

end StewartFoundation
