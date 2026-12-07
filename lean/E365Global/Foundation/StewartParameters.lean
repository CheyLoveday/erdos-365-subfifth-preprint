/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact parameters for Stewart's approximation interface

All decimal constants in the source are exact rational numbers here.
The interface hypotheses are proved; the approximation principle itself is not.
-/

@[expose] public section

namespace StewartFoundation

/-- Stewart's positive square-root parameter. -/
noncomputable def stewartT (d : ℕ) : ℝ := Real.sqrt (2 / ((d : ℝ) + 1 / 100))

/-- The auxiliary parameter, exactly twelve percent of `t`. -/
noncomputable def stewartTau (d : ℕ) : ℝ := (3 / 25) * stewartT d

/-- The approximation exponent. -/
noncomputable def stewartLambda (d : ℕ) : ℝ := 2 / (stewartT d - stewartTau d)

/-- The positive approximation margin for degrees at least two. -/
noncomputable def stewartGamma (d : ℕ) : ℝ :=
  ((d : ℝ) * stewartT d ^ 2 + stewartTau d ^ 2 - 2) / ((d : ℝ) - 1)

/-- The source's logarithmic parameter before simplification. -/
noncomputable def stewartA1 (d : ℕ) (M : ℝ) : ℝ :=
  stewartT d ^ 2 / (2 - (d : ℝ) * stewartT d ^ 2) *
    ((d : ℝ) * Real.log (M ^ ((d : ℝ)⁻¹)) + (d : ℝ) / 2)

lemma stewartT_pos (d : ℕ) : 0 < stewartT d := by
  unfold stewartT
  apply Real.sqrt_pos.mpr
  positivity

lemma stewartT_sq (d : ℕ) : stewartT d ^ 2 = 2 / ((d : ℝ) + 1 / 100) := by
  exact Real.sq_sqrt (by positivity)

lemma stewartT_sq_mul (d : ℕ) : ((d : ℝ) + 1 / 100) * stewartT d ^ 2 = 2 := by
  have hden : (d : ℝ) + 1 / 100 ≠ 0 := ne_of_gt (by positivity)
  rw [stewartT_sq]
  field_simp

lemma stewart_radical_margin (d : ℕ) :
    2 - (d : ℝ) * stewartT d ^ 2 = stewartT d ^ 2 / 100 := by
  nlinarith [stewartT_sq_mul d]

lemma stewart_radical_margin_pos (d : ℕ) : 0 < 2 - (d : ℝ) * stewartT d ^ 2 := by
  rw [stewart_radical_margin]
  exact div_pos (sq_pos_of_pos (stewartT_pos d)) (by norm_num)

lemma stewart_radical_eq (d : ℕ) :
    Real.sqrt (2 - (d : ℝ) * stewartT d ^ 2) = stewartT d / 10 := by
  rw [stewart_radical_margin]
  have h : stewartT d ^ 2 / 100 = (stewartT d / 10) ^ 2 := by ring
  rw [h, Real.sqrt_sq (div_nonneg (le_of_lt (stewartT_pos d)) (by norm_num))]

lemma stewartTau_pos (d : ℕ) : 0 < stewartTau d := by
  unfold stewartTau
  exact mul_pos (by norm_num) (stewartT_pos d)

lemma stewartTau_lt_t (d : ℕ) : stewartTau d < stewartT d := by
  unfold stewartTau
  linarith [stewartT_pos d]

lemma stewart_radical_lt_tau (d : ℕ) :
    Real.sqrt (2 - (d : ℝ) * stewartT d ^ 2) < stewartTau d := by
  rw [stewart_radical_eq]
  unfold stewartTau
  linarith [stewartT_pos d]

lemma stewartT_lt_sqrt {d : ℕ} (hd : 0 < d) :
    stewartT d < Real.sqrt (2 / (d : ℝ)) := by
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold stewartT
  apply Real.sqrt_lt_sqrt (by positivity)
  apply (div_lt_div_iff₀ (by positivity : 0 < (d : ℝ) + 1 / 100) hD).mpr
  nlinarith

lemma stewart_margin_ratio (d : ℕ) :
    stewartT d ^ 2 / (2 - (d : ℝ) * stewartT d ^ 2) = 100 := by
  rw [stewart_radical_margin]
  have ht : stewartT d ≠ 0 := ne_of_gt (stewartT_pos d)
  field_simp

lemma stewartLambda_eq (d : ℕ) : stewartLambda d = 25 / (11 * stewartT d) := by
  unfold stewartLambda stewartTau
  have ht : stewartT d ≠ 0 := ne_of_gt (stewartT_pos d)
  have hdiff : stewartT d - 3 / 25 * stewartT d ≠ 0 := by
    nlinarith [stewartT_pos d]
  field_simp
  ring

lemma stewartLambda_pos (d : ℕ) : 0 < stewartLambda d := by
  rw [stewartLambda_eq]
  exact div_pos (by norm_num) (mul_pos (by norm_num) (stewartT_pos d))

lemma stewartLambda_sq (d : ℕ) :
    stewartLambda d ^ 2 = (625 / 242) * ((d : ℝ) + 1 / 100) := by
  rw [stewartLambda_eq]
  rw [div_pow]
  have hmul : 0 < 11 * stewartT d := mul_pos (by norm_num) (stewartT_pos d)
  apply (div_eq_iff (ne_of_gt (sq_pos_of_pos hmul))).mpr
  have h := stewartT_sq_mul d
  nlinarith

lemma stewartLambda_lt {d : ℕ} (hd : 3 ≤ d) :
    stewartLambda d < (93 / 100) * (d : ℝ) := by
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd
  apply (sq_lt_sq₀ (le_of_lt (stewartLambda_pos d)) (by positivity)).mp
  rw [stewartLambda_sq]
  nlinarith [sq_nonneg ((d : ℝ) - 3)]

lemma stewartLambda_lt_degree {d : ℕ} (hd : 3 ≤ d) : stewartLambda d < (d : ℝ) := by
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd
  linarith [stewartLambda_lt hd]

lemma stewartGamma_eq {d : ℕ} (hd : 2 ≤ d) :
    stewartGamma d = (11 / 1250) / (((d : ℝ) + 1 / 100) * ((d : ℝ) - 1)) := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (d : ℝ) + 1 / 100 ≠ 0 := ne_of_gt (by positivity)
  have hsub : (d : ℝ) - 1 ≠ 0 := by linarith
  unfold stewartGamma stewartTau
  have hnum : (d : ℝ) * stewartT d ^ 2 + (3 / 25 * stewartT d) ^ 2 - 2 =
      (11 / 2500) * stewartT d ^ 2 := by nlinarith [stewartT_sq_mul d]
  rw [hnum, stewartT_sq]
  field_simp
  ring

lemma stewartGamma_pos {d : ℕ} (hd : 2 ≤ d) : 0 < stewartGamma d := by
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [stewartGamma_eq hd]
  exact div_pos (by norm_num) (mul_pos (by positivity) (by linarith))

lemma stewartGamma_inv_eq {d : ℕ} (hd : 2 ≤ d) :
    (stewartGamma d)⁻¹ = (1250 / 11) * ((d : ℝ) + 1 / 100) * ((d : ℝ) - 1) := by
  rw [stewartGamma_eq hd]
  field_simp

lemma stewartGamma_inv_lt {d : ℕ} (hd : 3 ≤ d) :
    (stewartGamma d)⁻¹ < 172 * ((d : ℝ) - 1) ^ 2 := by
  have hD : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [stewartGamma_inv_eq (by omega : 2 ≤ d)]
  nlinarith [sq_nonneg ((d : ℝ) - 3)]

/-- The source approximation hypotheses, with every parameter side condition explicit. -/
lemma stewart_parameter_hypotheses {d : ℕ} (hd : 3 ≤ d) :
    0 < stewartT d ∧ 0 < stewartTau d ∧
    stewartT d < Real.sqrt (2 / (d : ℝ)) ∧
    Real.sqrt (2 - (d : ℝ) * stewartT d ^ 2) < stewartTau d ∧
    stewartTau d < stewartT d ∧ 0 < stewartLambda d ∧
    stewartLambda d < (d : ℝ) ∧ 0 < stewartGamma d := by
  exact ⟨stewartT_pos d, stewartTau_pos d, stewartT_lt_sqrt (by omega),
    stewart_radical_lt_tau d, stewartTau_lt_t d, stewartLambda_pos d,
    stewartLambda_lt_degree hd, stewartGamma_pos (by omega)⟩

/-- A positive degree cancels the logarithm of the positive real degree root. -/
lemma degree_mul_log_rpow {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 < M) :
    (d : ℝ) * Real.log (M ^ ((d : ℝ)⁻¹)) = Real.log M := by
  rw [Real.log_rpow hM]
  have hD : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp

lemma stewartA1_eq {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 < M) :
    stewartA1 d M = 100 * (Real.log M + (d : ℝ) / 2) := by
  unfold stewartA1
  rw [stewart_margin_ratio, degree_mul_log_rpow hd hM]

/-- The cutoff absorbs the additive approximation offset. -/
lemma stewart_threshold_absorbs_offset {δ : ℝ} (hδ : 1794 ≤ δ) :
    (93 / 100) * (135 + δ) ≤ δ := by
  linarith

/-- The same cutoff gives the source span constant, before multiplying by `(d-1)^2`. -/
lemma stewart_threshold_span {δ : ℝ} (hδ : 1794 ≤ δ) :
    172 * (135 + δ) ≤ 185 * δ := by
  linarith

end StewartFoundation
