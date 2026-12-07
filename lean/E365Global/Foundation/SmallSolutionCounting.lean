/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.MahlerRepresentative
import E365Global.Foundation.SmallSolutionConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Logarithmic counting of complete positive-height solution sets

First bound every finite family. Then rule out an infinite complete set.
Natural cardinality is used only after genuine finiteness is established.
All heights are in the chosen minimum representative's coordinates.
-/

namespace StewartFoundation

/-- A product base above one turns a natural exponent into a logarithmic count. -/
lemma power_product_card_le_log {b Y₀ : ℝ} {r k : ℕ}
    (hb : 1 < b) (hY : 0 < Y₀) (hpow : b ^ k ≤ Y₀ ^ r) :
    (k : ℝ) ≤ r * Real.log Y₀ / Real.log b := by
  have hlog := (Real.log_le_log_iff (pow_pos (zero_lt_one.trans hb) k)
    (pow_pos hY r)).mpr hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos hb)).mpr hlog

/-- A positive real-power gain supplies the precise retained-family denominator. -/
lemma retained_card_le_log_of_power_gain {b M θ Y₀ : ℝ} {r k : ℕ}
    (hM : 1 < M) (hθ : 0 < θ) (hY : 0 < Y₀)
    (hgain : M ^ θ ≤ b) (hpow : b ^ k ≤ Y₀ ^ r) :
    (k : ℝ) ≤ r * Real.log Y₀ / (θ * Real.log M) := by
  have hbase : 1 < b := (Real.one_lt_rpow hM hθ).trans_le hgain
  have hlog := (le_div_iff₀ (Real.log_pos hbase)).mp
    (power_product_card_le_log hbase hY hpow)
  have hgainlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hM) θ) hgain
  rw [Real.log_rpow (zero_lt_one.trans hM)] at hgainlog
  exact (le_div_iff₀ (mul_pos hθ (Real.log_pos hM))).mpr
    ((mul_le_mul_of_nonneg_left hgainlog (Nat.cast_nonneg k)).trans hlog)

/-- Deleting at most one endpoint per root costs at most the number of roots. -/
lemma card_le_log_of_endpoint_deletion {α : Type*} [DecidableEq α]
    (S D : Finset α) {b M θ Y₀ : ℝ} {r : ℕ}
    (hDS : D ⊆ S) (hD : D.card ≤ r)
    (hM : 1 < M) (hθ : 0 < θ) (hY : 0 < Y₀)
    (hgain : M ^ θ ≤ b) (hpow : b ^ (S \ D).card ≤ Y₀ ^ r) :
    (S.card : ℝ) ≤ r + r * Real.log Y₀ / (θ * Real.log M) := by
  have hretained := retained_card_le_log_of_power_gain hM hθ hY hgain hpow
  have hcard := Finset.card_sdiff_add_card_eq_card hDS
  have hDreal : (D.card : ℝ) ≤ r := by exact_mod_cast hD
  have hcardreal : ((S \ D).card : ℝ) + D.card = S.card := by exact_mod_cast hcard
  linarith

/-- A uniform bound on every finite subfamily proves finiteness before natural counting. -/
lemma finite_and_ncard_cast_le_of_finset_bound {α : Type*} (T : Set α) {B : ℝ}
    (hbound : ∀ S : Finset α, (↑S : Set α) ⊆ T → (S.card : ℝ) ≤ B) :
    T.Finite ∧ (T.ncard : ℝ) ≤ B := by
  classical
  have hfinite : T.Finite := by
    by_contra hinfinite
    obtain ⟨N, hN⟩ := exists_nat_gt B
    obtain ⟨S, hST, hcard⟩ := Set.Infinite.exists_subset_card_eq hinfinite N
    have h := hbound S hST
    rw [hcard] at h
    exact (not_lt_of_ge h) hN
  refine ⟨hfinite, ?_⟩
  have h := hbound hfinite.toFinset (by simp)
  simpa only [Set.ncard_eq_toFinset_card T hfinite] using h

/-- All ordered primitive solutions with positive second coordinate below the bound. -/
def positiveSmallSolutions (G : MvPolynomial (Fin 2) ℤ) (n : ℤ) (Y₀ : ℝ) :
    Set (ℤ × ℤ) :=
  {z | IsCoprime z.1 z.2 ∧ MvPolynomial.eval ![z.1, z.2] G = n ∧
    0 < z.2 ∧ (z.2 : ℝ) ≤ Y₀}

/-- Actual finite solution families satisfy the whole-family logarithmic bound. -/
lemma positive_small_finset_card_le (S : Finset (ℤ × ℤ))
    {G : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hG : G.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hcoeff : (MvPolynomial.affineChartLeft G).coeff r = n)
    (hmin : ∀ p ∈ unimodularChartOrbit G, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft G) ≤ integerMahlerMeasure p)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr G r : ℤ) : ℂ)‖)
    {Y₀ : ℝ} (hY : 1 ≤ Y₀) (hS : (↑S : Set (ℤ × ℤ)) ⊆ positiveSmallSolutions G n Y₀) :
    (S.card : ℝ) ≤ r + r * Real.log Y₀ /
      (smallTheta r ε * Real.log (integerMahlerMeasure (MvPolynomial.affineChartLeft G))) := by
  obtain ⟨_, hM, hθ, hgain⟩ := small_solution_constants_of_discriminant hG hr hε hn hD
  obtain ⟨D, hDS, hDcard, hpow⟩ := exists_homogeneous_solution_product_bound S hG
    (by omega) hn hcoeff (fun z hz ↦ (hS hz).2.1) (fun z hz ↦ (hS hz).1)
    hY (fun z hz ↦ (hS hz).2.2) hmin
  exact card_le_log_of_endpoint_deletion S D hDS hDcard hM hθ
    (zero_lt_one.trans_le hY) hgain hpow

/-- Every bounded positive-height solution belongs to a genuinely finite set. -/
lemma positiveSmallSolutions_finite_and_ncard_le
    {G : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hG : G.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hcoeff : (MvPolynomial.affineChartLeft G).coeff r = n)
    (hmin : ∀ p ∈ unimodularChartOrbit G, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft G) ≤ integerMahlerMeasure p)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr G r : ℤ) : ℂ)‖)
    {Y₀ : ℝ} (hY : 1 ≤ Y₀) :
    (positiveSmallSolutions G n Y₀).Finite ∧
      ((positiveSmallSolutions G n Y₀).ncard : ℝ) ≤ r + r * Real.log Y₀ /
        (smallTheta r ε * Real.log (integerMahlerMeasure (MvPolynomial.affineChartLeft G))) := by
  exact finite_and_ncard_cast_le_of_finset_bound _ (fun S hS ↦
    positive_small_finset_card_le S hG hr hε hn hcoeff hmin hD hY hS)

/-- At squared Mahler height the positive-height bound has the source's exact constant. -/
lemma positiveSmallSolutions_mahler_sq_ncard_le
    {G : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hG : G.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hcoeff : (MvPolynomial.affineChartLeft G).coeff r = n)
    (hmin : ∀ p ∈ unimodularChartOrbit G, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft G) ≤ integerMahlerMeasure p)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr G r : ℤ) : ℂ)‖) :
    (positiveSmallSolutions G n (integerMahlerMeasure (MvPolynomial.affineChartLeft G) ^ 2)).Finite ∧
      ((positiveSmallSolutions G n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft G) ^ 2)).ncard : ℝ) ≤
          2 * r / smallTheta r ε + r := by
  obtain ⟨_, hM, hθ, _⟩ := small_solution_constants_of_discriminant hG hr hε hn hD
  have hY : 1 ≤ integerMahlerMeasure (MvPolynomial.affineChartLeft G) ^ 2 :=
    one_le_pow₀ hM.le
  obtain ⟨hfinite, hbound⟩ :=
    positiveSmallSolutions_finite_and_ncard_le hG hr hε hn hcoeff hmin hD hY
  refine ⟨hfinite, hbound.trans_eq ?_⟩
  rw [Real.log_pow]
  have hlog : Real.log (integerMahlerMeasure (MvPolynomial.affineChartLeft G)) ≠ 0 :=
    ne_of_gt (Real.log_pos hM)
  field_simp [ne_of_gt hθ, hlog]
  ring

/-- Choose one minimum representative before every subsequent height bound and family. -/
lemma exists_minimumMahlerRepresentative_small_count
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hS : {p ∈ unimodularChartOrbit F | p.coeff r = n}.Nonempty)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      (∀ Y₀ : ℝ, 1 ≤ Y₀ →
        (positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).Finite ∧
          ((positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).ncard : ℝ) ≤
            r + r * Real.log Y₀ / (smallTheta r ε * Real.log
              (integerMahlerMeasure (MvPolynomial.affineChartLeft
                (MvPolynomial.linearChange F a b c d))))) ∧
      (positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).Finite ∧
      ((positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).ncard : ℝ) ≤
            2 * r / smallTheta r ε + r := by
  obtain ⟨a, b, c, d, hdet, hrep, hdiscr⟩ :=
    exists_minimumMahlerRepresentative_preserving_discr hF (by omega) hn hS
  have hD' : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) r : ℤ) : ℂ)‖ := by
    simpa only [hdiscr] using hD
  refine ⟨a, b, c, d, hdet, hrep, ?_, ?_⟩
  · intro Y₀ hY
    exact positiveSmallSolutions_finite_and_ncard_le hrep.1 hr hε hn hrep.2.1
      hrep.2.2.2.2.2.2.2 hD' hY
  · exact positiveSmallSolutions_mahler_sq_ncard_le hrep.1 hr hε hn hrep.2.1
      hrep.2.2.2.2.2.2.2 hD'

/-- An actual primitive represented value suffices; no minimum is supplied by the caller. -/
lemma exists_minimumMahlerRepresentative_small_count_of_primitive_value
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {x₀ y₀ n : ℤ} (hn : n ≠ 0)
    (hprimitive : IsCoprime x₀ y₀) (hvalue : MvPolynomial.eval ![x₀, y₀] F = n)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      (∀ Y₀ : ℝ, 1 ≤ Y₀ →
        (positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).Finite ∧
          ((positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).ncard : ℝ) ≤
            r + r * Real.log Y₀ / (smallTheta r ε * Real.log
              (integerMahlerMeasure (MvPolynomial.affineChartLeft
                (MvPolynomial.linearChange F a b c d))))) ∧
      (positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).Finite ∧
      ((positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).ncard : ℝ) ≤
            2 * r / smallTheta r ε + r :=
  exists_minimumMahlerRepresentative_small_count hF hr hε hn
    (unimodularChartOrbit_with_coeff_nonempty_of_primitive_value hF hprimitive hvalue) hD

/-- The original top coefficient supplies the nonempty coefficient fiber directly. -/
lemma exists_minimumMahlerRepresentative_small_count_of_coeff
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hcoeff : (MvPolynomial.affineChartLeft F).coeff r = n)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      (∀ Y₀ : ℝ, 1 ≤ Y₀ →
        (positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).Finite ∧
          ((positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).ncard : ℝ) ≤
            r + r * Real.log Y₀ / (smallTheta r ε * Real.log
              (integerMahlerMeasure (MvPolynomial.affineChartLeft
                (MvPolynomial.linearChange F a b c d))))) ∧
      (positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).Finite ∧
      ((positiveSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).ncard : ℝ) ≤
            2 * r / smallTheta r ε + r :=
  exists_minimumMahlerRepresentative_small_count hF hr hε hn
    ⟨_, affineChartLeft_mem_unimodularChartOrbit F, hcoeff⟩ hD

end StewartFoundation
