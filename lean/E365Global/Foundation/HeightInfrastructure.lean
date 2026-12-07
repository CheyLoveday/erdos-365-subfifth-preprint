/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import E365Global.Foundation.PrimitivePair
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.MahlerMeasure

/-!
# Heights and attained Mahler minima for Stewart's counting infrastructure

`pairHeight` keeps signs and the two coordinates explicit.
Rational normalization uses a positive denominator.
Mahler minimization uses Northcott finiteness, not real compactness.
-/

@[expose] public section

namespace StewartFoundation

open scoped NNReal

/-- The sup height of a signed ordered pair of integers. -/
def pairHeight (z : ℤ × ℤ) : ℕ := max z.1.natAbs z.2.natAbs

@[simp] lemma pairHeight_zero : pairHeight (0, 0) = 0 := rfl

lemma pairHeight_eq_zero_iff (z : ℤ × ℤ) : pairHeight z = 0 ↔ z = (0, 0) := by
  simp [pairHeight, Prod.ext_iff]

lemma pairHeight_pos_of_isCoprime {z : ℤ × ℤ} (hz : IsCoprime z.1 z.2) :
    0 < pairHeight z := by
  by_contra h
  have hzero : z = (0, 0) := (pairHeight_eq_zero_iff z).mp (by omega)
  subst z
  exact not_isCoprime_zero_zero hz

@[simp] lemma pairHeight_neg (z : ℤ × ℤ) : pairHeight (-z.1, -z.2) = pairHeight z := by
  simp [pairHeight]

@[simp] lemma pairHeight_neg_left (z : ℤ × ℤ) : pairHeight (-z.1, z.2) = pairHeight z := by
  simp [pairHeight]

@[simp] lemma pairHeight_neg_right (z : ℤ × ℤ) : pairHeight (z.1, -z.2) = pairHeight z := by
  simp [pairHeight]

@[simp] lemma pairHeight_swap (z : ℤ × ℤ) : pairHeight z.swap = pairHeight z := by
  simp [pairHeight, max_comm]

lemma pairHeight_mul (t : ℤ) (z : ℤ × ℤ) :
    pairHeight (t * z.1, t * z.2) = t.natAbs * pairHeight z := by
  simp only [pairHeight, Int.natAbs_mul]
  exact (mul_max _ _ _).symm

/-- Each transformed coordinate is bounded by its coefficient-row sum times height. -/
lemma natAbs_linearCombination_le (a b : ℤ) (z : ℤ × ℤ) :
    (a * z.1 + b * z.2).natAbs ≤ (a.natAbs + b.natAbs) * pairHeight z := by
  calc
    _ ≤ (a * z.1).natAbs + (b * z.2).natAbs := Int.natAbs_add_le _ _
    _ = a.natAbs * z.1.natAbs + b.natAbs * z.2.natAbs := by simp [Int.natAbs_mul]
    _ ≤ a.natAbs * pairHeight z + b.natAbs * pairHeight z := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by rw [Nat.add_mul]

/-- No determinant assumption is needed for this row-sum upper bound. -/
lemma pairHeight_linearChange_le (a b c d : ℤ) (z : ℤ × ℤ) :
    pairHeight (a * z.1 + b * z.2, c * z.1 + d * z.2) ≤
      max (a.natAbs + b.natAbs) (c.natAbs + d.natAbs) * pairHeight z := by
  refine max_le ?_ ?_
  · exact (natAbs_linearCombination_le a b z).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  · exact (natAbs_linearCombination_le c d z).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))

/-- The unique reduced representative with positive denominator. -/
def rationalPair (q : ℚ) : ℤ × ℤ := (q.num, q.den)

lemma rationalPair_den_pos (q : ℚ) : 0 < (rationalPair q).2 := by
  change 0 < (q.den : ℤ)
  exact_mod_cast q.den_pos

lemma rationalPair_isCoprime (q : ℚ) : IsCoprime (rationalPair q).1 (rationalPair q).2 :=
  Rat.isCoprime_num_den q

lemma rationalPair_quotient (q : ℚ) :
    ((rationalPair q).1 : ℚ) / (rationalPair q).2 = q := by
  simpa [rationalPair] using q.num_div_den

lemma rationalPair_eq_of_isCoprime_of_pos {z : ℤ × ℤ}
    (hz : IsCoprime z.1 z.2) (hpos : 0 < z.2) :
    rationalPair ((z.1 : ℚ) / z.2) = z := by
  have hcop : Nat.Coprime z.1.natAbs z.2.natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp hz
  exact Prod.ext (Rat.num_div_eq_of_coprime hpos hcop)
    (Rat.den_div_eq_of_coprime hpos hcop)

lemma positive_primitive_pair_unique {z w : ℤ × ℤ}
    (hz : IsCoprime z.1 z.2) (hw : IsCoprime w.1 w.2)
    (hzpos : 0 < z.2) (hwpos : 0 < w.2)
    (hquot : (z.1 : ℚ) / z.2 = (w.1 : ℚ) / w.2) : z = w := by
  rw [← rationalPair_eq_of_isCoprime_of_pos hz hzpos,
    ← rationalPair_eq_of_isCoprime_of_pos hw hwpos, hquot]

lemma mulHeight₁_eq_pairHeight_rationalPair (q : ℚ) :
    Height.mulHeight₁ q = (pairHeight (rationalPair q) : ℝ) := by
  simpa [pairHeight, rationalPair, Nat.cast_max] using Rat.mulHeight₁_eq_max q

lemma mulHeight₁_eq_pairHeight_of_isCoprime_of_pos {z : ℤ × ℤ}
    (hz : IsCoprime z.1 z.2) (hpos : 0 < z.2) :
    Height.mulHeight₁ ((z.1 : ℚ) / z.2) = (pairHeight z : ℝ) := by
  rw [mulHeight₁_eq_pairHeight_rationalPair, rationalPair_eq_of_isCoprime_of_pos hz hpos]

/-- This is box finiteness, not a coefficient-uniform Thue bound. -/
lemma finite_pairHeight_le (B : ℕ) : {z : ℤ × ℤ | pairHeight z ≤ B}.Finite := by
  refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (-(B : ℤ)) B)).subset ?_
  intro z hz
  have hx : z.1.natAbs ≤ B := (le_max_left _ _).trans hz
  have hy : z.2.natAbs ≤ B := (le_max_right _ _).trans hz
  constructor <;> constructor <;> omega

lemma finite_rational_mulHeight_le (B : ℝ) : {q : ℚ | Height.mulHeight₁ q ≤ B}.Finite :=
  NumberField.finite_setOfPred_mulHeight₁_le ℚ B

/-- The existing complex Mahler measure of an integer polynomial. -/
noncomputable def integerMahlerMeasure (p : Polynomial ℤ) : ℝ :=
  (p.map (Int.castRingHom ℂ)).mahlerMeasure

lemma integerMahlerMeasure_nonneg (p : Polynomial ℤ) : 0 ≤ integerMahlerMeasure p :=
  Polynomial.mahlerMeasure_nonneg _

lemma one_le_integerMahlerMeasure_of_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) :
    1 ≤ integerMahlerMeasure p := Polynomial.one_le_mahlerMeasure_of_ne_zero hp

lemma integerMahlerMeasure_pos_of_ne_zero {p : Polynomial ℤ} (hp : p ≠ 0) :
    0 < integerMahlerMeasure p :=
  lt_of_lt_of_le zero_lt_one (one_le_integerMahlerMeasure_of_ne_zero hp)

lemma finite_integerMahlerMeasure_le (d : ℕ) (B : ℝ≥0) :
    {p : Polynomial ℤ | p.natDegree ≤ d ∧ integerMahlerMeasure p ≤ B}.Finite :=
  Polynomial.finite_mahlerMeasure_le d B

/-- A bounded-degree nonempty family attains its minimum, even when the family is infinite. -/
lemma exists_integerMahlerMeasure_min {S : Set (Polynomial ℤ)} {d : ℕ}
    (hS : S.Nonempty) (hdegree : ∀ p ∈ S, p.natDegree ≤ d) :
    ∃ p ∈ S, ∀ q ∈ S, integerMahlerMeasure p ≤ integerMahlerMeasure q := by
  obtain ⟨p₀, hp₀⟩ := hS
  let B : ℝ≥0 := ⟨integerMahlerMeasure p₀, integerMahlerMeasure_nonneg p₀⟩
  let T := {p ∈ S | integerMahlerMeasure p ≤ integerMahlerMeasure p₀}
  have hT : T.Finite := (finite_integerMahlerMeasure_le d B).subset fun p hp ↦
    ⟨hdegree p hp.1, hp.2⟩
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image T integerMahlerMeasure hT ⟨p₀, hp₀, le_rfl⟩
  refine ⟨p, hp.1, fun q hq ↦ ?_⟩
  by_cases hq₀ : integerMahlerMeasure q ≤ integerMahlerMeasure p₀
  · exact hmin q ⟨hq, hq₀⟩
  · exact hp.2.trans (le_of_not_ge hq₀)

/-- The source's nonzero hypothesis gives a positive minimizing measure. -/
lemma exists_positive_integerMahlerMeasure_min {S : Set (Polynomial ℤ)} {d : ℕ}
    (hS : S.Nonempty) (hdegree : ∀ p ∈ S, p.natDegree ≤ d)
    (hne : ∀ p ∈ S, p ≠ 0) :
    ∃ p ∈ S, 1 ≤ integerMahlerMeasure p ∧ 0 < integerMahlerMeasure p ∧
      ∀ q ∈ S, integerMahlerMeasure p ≤ integerMahlerMeasure q := by
  obtain ⟨p, hp, hmin⟩ := exists_integerMahlerMeasure_min hS hdegree
  exact ⟨p, hp, one_le_integerMahlerMeasure_of_ne_zero (hne p hp),
    integerMahlerMeasure_pos_of_ne_zero (hne p hp), hmin⟩

end StewartFoundation
