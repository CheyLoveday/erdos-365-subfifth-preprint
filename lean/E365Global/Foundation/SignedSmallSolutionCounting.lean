/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
import E365Global.Foundation.SmallSolutionCounting
import E365Global.Foundation.MahlerReflection
import Mathlib.Algebra.Ring.Int.Units

/-!
# Complete signed small-solution counting

The second coordinate, not both coordinates, is reflected.
The represented signed integer is therefore unchanged in odd degree as well.
Zero-height primitive endpoints are counted separately and genuinely finitely.
-/

namespace StewartFoundation

/-- The actual primitive represented values on the zero-height line. -/
def zeroHeightSolutions (G : MvPolynomial (Fin 2) ℤ) (n : ℤ) : Set (ℤ × ℤ) :=
  {z | IsCoprime z.1 z.2 ∧ MvPolynomial.eval ![z.1, z.2] G = n ∧ z.2 = 0}

/-- All ordered primitive solutions with bounded absolute second coordinate. -/
def signedSmallSolutions (G : MvPolynomial (Fin 2) ℤ) (n : ℤ) (Y₀ : ℝ) :
    Set (ℤ × ℤ) :=
  {z | IsCoprime z.1 z.2 ∧ MvPolynomial.eval ![z.1, z.2] G = n ∧
    |(z.2 : ℝ)| ≤ Y₀}

/-- Primitivity leaves only the two unit endpoints on the zero-height line. -/
lemma zeroHeightSolutions_subset_pair (G : MvPolynomial (Fin 2) ℤ) (n : ℤ) :
    zeroHeightSolutions G n ⊆ {((1, 0) : ℤ × ℤ), (-1, 0)} := by
  intro z hz
  have hunit : IsUnit z.1 := isCoprime_zero_right.mp (hz.2.2 ▸ hz.1)
  rcases Int.isUnit_eq_one_or hunit with hx | hx
  · exact Set.mem_insert_iff.mpr (Or.inl (Prod.ext hx hz.2.2))
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext hx hz.2.2)))

/-- Endpoint finiteness is established before its natural cardinality is used. -/
lemma zeroHeightSolutions_finite_and_ncard_le (G : MvPolynomial (Fin 2) ℤ) (n : ℤ) :
    (zeroHeightSolutions G n).Finite ∧ (zeroHeightSolutions G n).ncard ≤ 2 := by
  have hp : ({((1, 0) : ℤ × ℤ), (-1, 0)} : Set (ℤ × ℤ)).Finite := Set.toFinite _
  refine ⟨hp.subset (zeroHeightSolutions_subset_pair G n), ?_⟩
  exact (Set.ncard_le_ncard (zeroHeightSolutions_subset_pair G n) hp).trans_eq
    (Set.ncard_pair (by decide))

/-- Negating the form negates the target, not the fixed-target solution set. -/
lemma signedSmallSolutions_neg (G : MvPolynomial (Fin 2) ℤ) (n : ℤ) (Y₀ : ℝ) :
    signedSmallSolutions (-G) n Y₀ = signedSmallSolutions G (-n) Y₀ := by
  ext z
  simp only [signedSmallSolutions, Set.mem_ofPred_eq, map_neg, neg_eq_iff_eq_neg]

/-- Reflect only the second coordinate, preserving the represented target. -/
def reflectSecondPair (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

/-- Reflection is its own inverse on actual ordered integer pairs. -/
lemma reflectSecondPair_involutive : Function.Involutive reflectSecondPair := by
  intro z
  simp [reflectSecondPair]

/-- In particular, no two different solutions are identified by reflection. -/
lemma reflectSecondPair_injective : Function.Injective reflectSecondPair :=
  reflectSecondPair_involutive.injective

/-- Positive, reflected-positive and zero-height solutions exhaust the signed set. -/
lemma signedSmallSolutions_eq_union (G : MvPolynomial (Fin 2) ℤ) (n : ℤ)
    {Y₀ : ℝ} (hY : 0 ≤ Y₀) :
    signedSmallSolutions G n Y₀ =
      (positiveSmallSolutions G n Y₀ ∪
        reflectSecondPair '' positiveSmallSolutions (MvPolynomial.reflectSecond G) n Y₀) ∪
      zeroHeightSolutions G n := by
  ext z
  constructor
  · intro hz
    by_cases hpos : 0 < z.2
    · exact Or.inl (Or.inl ⟨hz.1, hz.2.1, hpos, (le_abs_self _).trans hz.2.2⟩)
    · by_cases hzero : z.2 = 0
      · exact Or.inr ⟨hz.1, hz.2.1, hzero⟩
      · have hneg : z.2 < 0 := by omega
        have hnegreal : (z.2 : ℝ) < 0 := by exact_mod_cast hneg
        refine Or.inl (Or.inr ⟨reflectSecondPair z, ?_, reflectSecondPair_involutive z⟩)
        refine ⟨hz.1.neg_right, ?_, neg_pos.mpr hneg, ?_⟩
        · simpa only [reflectSecondPair, MvPolynomial.eval_reflectSecond, neg_neg]
            using hz.2.1
        · simpa only [reflectSecondPair, Int.cast_neg, abs_of_neg hnegreal] using hz.2.2
  · rintro ((hpos | hneg) | hzero)
    · refine ⟨hpos.1, hpos.2.1, ?_⟩
      have hy : (0 : ℝ) < z.2 := by exact_mod_cast hpos.2.2.1
      simpa only [abs_of_pos hy] using hpos.2.2.2
    · obtain ⟨w, hw, rfl⟩ := hneg
      refine ⟨hw.1.neg_right, ?_, ?_⟩
      · simpa only [reflectSecondPair, MvPolynomial.eval_reflectSecond] using hw.2.1
      · have hy : (0 : ℝ) < w.2 := by exact_mod_cast hw.2.2.1
        simpa only [reflectSecondPair, Int.cast_neg, abs_neg, abs_of_pos hy]
          using hw.2.2.2
    · refine ⟨hzero.1, hzero.2.1, ?_⟩
      simpa only [hzero.2.2, Int.cast_zero, abs_zero] using hY

/-- Two finite positive sets plus at most two endpoints give the complete signed bound. -/
lemma signedSmallSolutions_finite_and_ncard_le_of_positive_bounds
    (G : MvPolynomial (Fin 2) ℤ) (n : ℤ) {Y₀ B : ℝ} (hY : 0 ≤ Y₀)
    (hpos : (positiveSmallSolutions G n Y₀).Finite ∧
      ((positiveSmallSolutions G n Y₀).ncard : ℝ) ≤ B)
    (hneg : (positiveSmallSolutions (MvPolynomial.reflectSecond G) n Y₀).Finite ∧
      ((positiveSmallSolutions (MvPolynomial.reflectSecond G) n Y₀).ncard : ℝ) ≤ B) :
    (signedSmallSolutions G n Y₀).Finite ∧
      ((signedSmallSolutions G n Y₀).ncard : ℝ) ≤ 2 * (B + 1) := by
  obtain ⟨hzero, hzerocard⟩ := zeroHeightSolutions_finite_and_ncard_le G n
  have hfinite : (signedSmallSolutions G n Y₀).Finite := by
    rw [signedSmallSolutions_eq_union G n hY]
    exact (hpos.1.union (hneg.1.image reflectSecondPair)).union hzero
  refine ⟨hfinite, ?_⟩
  have hcard : (signedSmallSolutions G n Y₀).ncard ≤
      (positiveSmallSolutions G n Y₀).ncard +
        (positiveSmallSolutions (MvPolynomial.reflectSecond G) n Y₀).ncard + 2 := by
    rw [signedSmallSolutions_eq_union G n hY]
    exact (Set.ncard_union_le _ _).trans ((Nat.add_le_add_right
      (Set.ncard_union_le _ _) _).trans (Nat.add_le_add
        (Nat.add_le_add_left (Set.ncard_image_le hneg.1) _) hzerocard))
  have hcardreal : ((signedSmallSolutions G n Y₀).ncard : ℝ) ≤
      (positiveSmallSolutions G n Y₀).ncard +
        (positiveSmallSolutions (MvPolynomial.reflectSecond G) n Y₀).ncard + 2 := by
    exact_mod_cast hcard
  linarith [hpos.2, hneg.2]

/-- The reflected hypotheses are derived, so both complete positive sets can be counted. -/
lemma signedSmallSolutions_finite_and_ncard_le
    {G : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hG : G.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hcoeff : (MvPolynomial.affineChartLeft G).coeff r = n)
    (hmin : ∀ p ∈ unimodularChartOrbit G, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft G) ≤ integerMahlerMeasure p)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr G r : ℤ) : ℂ)‖)
    {Y₀ : ℝ} (hY : 1 ≤ Y₀) :
    (signedSmallSolutions G n Y₀).Finite ∧
      ((signedSmallSolutions G n Y₀).ncard : ℝ) ≤
        2 * (r + r * Real.log Y₀ /
          (smallTheta r ε * Real.log (integerMahlerMeasure (MvPolynomial.affineChartLeft G))) +
            1) := by
  have hcoeff' : (MvPolynomial.affineChartLeft (MvPolynomial.reflectSecond G)).coeff r = n := by
    rw [hG.coeff_affineChartLeft_reflectSecond]
    exact hcoeff
  have hD' : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr (MvPolynomial.reflectSecond G) r : ℤ) : ℂ)‖ := by
    rw [hG.fixedDegreeDiscr_reflectSecond (by omega)]
    exact hD
  have hneg := positiveSmallSolutions_finite_and_ncard_le hG.reflectSecond hr hε hn hcoeff'
    (mahler_minimum_reflectSecond hG hmin) hD' hY
  rw [integerMahlerMeasure_affineChartLeft_reflectSecond hG] at hneg
  exact signedSmallSolutions_finite_and_ncard_le_of_positive_bounds G n
    (zero_le_one.trans hY)
    (positiveSmallSolutions_finite_and_ncard_le hG hr hε hn hcoeff hmin hD hY) hneg

/-- At squared Mahler height, both signs and both possible endpoints are retained. -/
lemma signedSmallSolutions_mahler_sq_ncard_le
    {G : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hG : G.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hcoeff : (MvPolynomial.affineChartLeft G).coeff r = n)
    (hmin : ∀ p ∈ unimodularChartOrbit G, p.coeff r = n →
      integerMahlerMeasure (MvPolynomial.affineChartLeft G) ≤ integerMahlerMeasure p)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr G r : ℤ) : ℂ)‖) :
    (signedSmallSolutions G n
      (integerMahlerMeasure (MvPolynomial.affineChartLeft G) ^ 2)).Finite ∧
      ((signedSmallSolutions G n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft G) ^ 2)).ncard : ℝ) ≤
          2 * (2 * r / smallTheta r ε + r + 1) := by
  have hcoeff' : (MvPolynomial.affineChartLeft (MvPolynomial.reflectSecond G)).coeff r = n := by
    rw [hG.coeff_affineChartLeft_reflectSecond]
    exact hcoeff
  have hD' : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr (MvPolynomial.reflectSecond G) r : ℤ) : ℂ)‖ := by
    rw [hG.fixedDegreeDiscr_reflectSecond (by omega)]
    exact hD
  have hneg := positiveSmallSolutions_mahler_sq_ncard_le hG.reflectSecond hr hε hn hcoeff'
    (mahler_minimum_reflectSecond hG hmin) hD'
  rw [integerMahlerMeasure_affineChartLeft_reflectSecond hG] at hneg
  exact signedSmallSolutions_finite_and_ncard_le_of_positive_bounds G n (sq_nonneg _)
    (positiveSmallSolutions_mahler_sq_ncard_le hG hr hε hn hcoeff hmin hD) hneg

/-- Choose one actual minimum representative before every subsequent signed height bound. -/
lemma exists_minimumMahlerRepresentative_signed_small_count
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hS : {p ∈ unimodularChartOrbit F | p.coeff r = n}.Nonempty)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      (∀ Y₀ : ℝ, 1 ≤ Y₀ →
        (signedSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).Finite ∧
          ((signedSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).ncard : ℝ) ≤
            2 * (r + r * Real.log Y₀ / (smallTheta r ε * Real.log
              (integerMahlerMeasure (MvPolynomial.affineChartLeft
                (MvPolynomial.linearChange F a b c d)))) + 1)) ∧
      (signedSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).Finite ∧
      ((signedSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).ncard : ℝ) ≤
            2 * (2 * r / smallTheta r ε + r + 1) := by
  obtain ⟨a, b, c, d, hdet, hrep, hdiscr⟩ :=
    exists_minimumMahlerRepresentative_preserving_discr hF (by omega) hn hS
  have hD' : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr (MvPolynomial.linearChange F a b c d) r : ℤ) : ℂ)‖ := by
    simpa only [hdiscr] using hD
  refine ⟨a, b, c, d, hdet, hrep, ?_, ?_⟩
  · intro Y₀ hY
    exact signedSmallSolutions_finite_and_ncard_le hrep.1 hr hε hn hrep.2.1
      hrep.2.2.2.2.2.2.2 hD' hY
  · exact signedSmallSolutions_mahler_sq_ncard_le hrep.1 hr hε hn hrep.2.1
      hrep.2.2.2.2.2.2.2 hD'

/-- An actual primitive represented value supplies the coefficient fiber. -/
lemma exists_minimumMahlerRepresentative_signed_small_count_of_primitive_value
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {x₀ y₀ n : ℤ} (hn : n ≠ 0)
    (hprimitive : IsCoprime x₀ y₀) (hvalue : MvPolynomial.eval ![x₀, y₀] F = n)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      (∀ Y₀ : ℝ, 1 ≤ Y₀ →
        (signedSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).Finite ∧
          ((signedSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).ncard : ℝ) ≤
            2 * (r + r * Real.log Y₀ / (smallTheta r ε * Real.log
              (integerMahlerMeasure (MvPolynomial.affineChartLeft
                (MvPolynomial.linearChange F a b c d)))) + 1)) ∧
      (signedSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).Finite ∧
      ((signedSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).ncard : ℝ) ≤
            2 * (2 * r / smallTheta r ε + r + 1) :=
  exists_minimumMahlerRepresentative_signed_small_count hF hr hε hn
    (unimodularChartOrbit_with_coeff_nonempty_of_primitive_value hF hprimitive hvalue) hD

/-- The original top coefficient gives the second minimum-free input route. -/
lemma exists_minimumMahlerRepresentative_signed_small_count_of_coeff
    {F : MvPolynomial (Fin 2) ℤ} {r : ℕ} (hF : F.IsHomogeneous r) (hr : 3 ≤ r)
    {ε : ℝ} (hε : 0 < ε) {n : ℤ} (hn : n ≠ 0)
    (hcoeff : (MvPolynomial.affineChartLeft F).coeff r = n)
    (hD : (41 * ‖(n : ℂ)‖ ^ (2 / (r : ℝ) + ε)) ^ (r * (r - 1)) ≤
      ‖((MvPolynomial.fixedDegreeDiscr F r : ℤ) : ℂ)‖) :
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      MinimumMahlerRepresentative F (MvPolynomial.linearChange F a b c d) r n ∧
      (∀ Y₀ : ℝ, 1 ≤ Y₀ →
        (signedSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).Finite ∧
          ((signedSmallSolutions (MvPolynomial.linearChange F a b c d) n Y₀).ncard : ℝ) ≤
            2 * (r + r * Real.log Y₀ / (smallTheta r ε * Real.log
              (integerMahlerMeasure (MvPolynomial.affineChartLeft
                (MvPolynomial.linearChange F a b c d)))) + 1)) ∧
      (signedSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).Finite ∧
      ((signedSmallSolutions (MvPolynomial.linearChange F a b c d) n
        (integerMahlerMeasure (MvPolynomial.affineChartLeft
          (MvPolynomial.linearChange F a b c d)) ^ 2)).ncard : ℝ) ≤
            2 * (2 * r / smallTheta r ε + r + 1) :=
  exists_minimumMahlerRepresentative_signed_small_count hF hr hε hn
    ⟨_, affineChartLeft_mem_unimodularChartOrbit F, hcoeff⟩ hD

end StewartFoundation
