import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Euclidean lengths in the inverse triangular lattice of RESULT.md §2.
Here `s = √(R Δ)` and `z = R y`. The two integer coordinates include both
signs and both axes. -/
namespace E365Global
noncomputable section

def inverseLength (s z : ℝ) (p q : ℤ) : ℝ :=
  Real.sqrt ((((p : ℝ) - z * q) / s)^2 + ((q : ℝ) * s)^2)

def latticeLengths (s z : ℝ) : Set ℝ :=
  {l | ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ inverseLength s z p q = l}

def shortestLength (s z : ℝ) : ℝ := sInf (latticeLengths s z)

private theorem lengths_nonempty (s z : ℝ) : (latticeLengths s z).Nonempty :=
  ⟨_, 1, 0, Or.inl one_ne_zero, rfl⟩

theorem inverseLength_components (s z : ℝ) (p q : ℤ) :
    |((p : ℝ) - z*q)/s| ≤ inverseLength s z p q ∧
    |(q : ℝ)*s| ≤ inverseLength s z p q := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem one_le_real_abs {p : ℤ} (hp : p ≠ 0) : 1 ≤ |(p : ℝ)| := by
  exact_mod_cast Int.one_le_abs hp

private theorem axis_lower (s z : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (p : ℤ) (hp : p ≠ 0) : 1 ≤ inverseLength s z p 0 := by
  have hx := (inverseLength_components s z p 0).1
  simp only [Int.cast_zero, mul_zero, sub_zero, abs_div, abs_of_pos hs] at hx
  exact ((le_div_iff₀ hs).2 (by simpa using hs₁.trans (one_le_real_abs hp))).trans hx

theorem scale_le_shortestLength (s z : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) :
    s ≤ shortestLength s z := by
  apply le_csInf (lengths_nonempty s z)
  rintro _ ⟨p, q, h, rfl⟩
  by_cases hq : q = 0
  · subst q
    exact hs₁.trans (axis_lower s z hs hs₁ p (h.resolve_right (by simp)))
  · have hy := (inverseLength_components s z p q).2
    rw [abs_mul, abs_of_pos hs] at hy
    exact (by simpa using mul_le_mul_of_nonneg_right (one_le_real_abs hq) hs.le :
      s ≤ |(q : ℝ)| * s).trans hy

/-- A strict tail event has a witness with positive denominator. The zero
denominator is excluded even at threshold 1. The numerator stays signed. -/
theorem shortestLength_lt_witness (s z v : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hv₁ : v ≤ 1) (h : shortestLength s z < v) :
    ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ v/s ∧ |(p : ℝ) - z*q| < v*s := by
  have hb : BddBelow (latticeLengths s z) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, q, _, rfl⟩
    exact Real.sqrt_nonneg _
  obtain ⟨_, ⟨p, q, hn, rfl⟩, hl⟩ := (csInf_lt_iff hb (lengths_nonempty s z)).mp h
  have hq : q ≠ 0 := by
    intro he
    subst q
    exact (not_lt_of_ge (axis_lower s z hs hs₁ p (hn.resolve_right (by simp))))
      (hl.trans_le hv₁)
  have hpos : ∃ a b : ℤ, 0 < b ∧ inverseLength s z a b < v := by
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · refine ⟨-p, -q, neg_pos.mpr hneg, ?_⟩
      have he : inverseLength s z (-p) (-q) = inverseLength s z p q := by
        unfold inverseLength
        push_cast
        congr 1
        ring
      rwa [he]
    · exact ⟨p, q, hpos, hl⟩
  obtain ⟨a, b, hb₀, hab⟩ := hpos
  lift b to ℕ using hb₀.le
  have hbℕ : 0 < b := by exact_mod_cast hb₀
  have hbℝ : 0 < (b : ℝ) := by exact_mod_cast hbℕ
  obtain ⟨hx, hy⟩ := inverseLength_components s z a (b : ℤ)
  simp only [Int.cast_natCast] at hx hy
  rw [abs_of_nonneg (mul_nonneg hbℝ.le hs.le)] at hy
  rw [abs_div, abs_of_pos hs] at hx
  exact ⟨a, b, hbℕ, (le_div_iff₀ hs).mpr (hy.trans hab.le),
    (div_lt_iff₀ hs).mp (hx.trans_lt hab)⟩

end
end E365Global
