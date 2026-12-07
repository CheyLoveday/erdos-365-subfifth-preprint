import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperTargets.DividedMinors

/-! The original M1 interval cover after division by the box ratio `B/E`.
The grid index is retained so shared root windows can charge the original cover. -/
namespace E365M1

noncomputable section

/-- The original left endpoint divided by the box ratio. -/
def gridLeft (M j : ℕ) : ℝ := 1 / 2 + (j : ℝ) / (2 * M)

/-- The original relative right endpoint, in the same normalized coordinate. -/
def gridRight (M j : ℕ) : ℝ := gridLeft M j * (1 + 1 / (M : ℝ))

/-- Indices of original relative intervals meeting a closed normalized window. -/
def gridWindow (M : ℕ) (lo hi : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (3 * M + 1)).filter fun j => gridLeft M j ≤ hi ∧ lo ≤ gridRight M j

theorem grid_covers_normalized_ratio (M : ℕ) (hM : 0 < M) (s : ℝ)
    (hlo : 1 / 2 ≤ s) (hhi : s ≤ 2) :
    ∃ j ∈ Finset.range (3 * M + 1), gridLeft M j ≤ s ∧ s ≤ gridRight M j := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  let q : ℝ := 2 * M * (s - 1 / 2)
  let j := Nat.floor q
  have hq : 0 ≤ q := mul_nonneg (by positivity) (sub_nonneg.mpr hlo)
  have hjl : (j : ℝ) ≤ q := Nat.floor_le hq
  have hjr : q < (j : ℝ) + 1 := Nat.lt_floor_add_one q
  have hqmax : q ≤ ((3 * M : ℕ) : ℝ) := by
    push_cast
    dsimp [q]
    nlinarith [mul_nonneg hMr.le (sub_nonneg.mpr hhi)]
  have hj : j ≤ 3 * M := Nat.floor_le_of_le hqmax
  refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_, ?_⟩
  · dsimp [gridLeft]
    have h : (j : ℝ) / (2 * (M : ℝ)) ≤ s - 1 / 2 :=
      (div_le_iff₀ (by positivity)).2 (by simpa only [q, mul_comm] using hjl)
    linarith
  · have h : q / (2 * (M : ℝ)) < ((j : ℝ) + 1) / (2 * M) :=
      (div_lt_div_iff_of_pos_right (by positivity)).2 hjr
    have hq' : q / (2 * (M : ℝ)) = s - 1 / 2 := by dsimp [q]; field_simp
    rw [hq', add_div] at h
    have hhalf : (1 / 2 : ℝ) ≤ gridLeft M j := by
      dsimp [gridLeft]
      exact le_add_of_nonneg_right (by positivity)
    have hw : 1 / (2 * (M : ℝ)) ≤ gridLeft M j / M := by
      have hh := div_le_div_of_nonneg_right hhalf hMr.le
      rw [div_div] at hh
      exact hh
    dsimp [gridRight]
    rw [mul_add, mul_one, mul_one_div]
    dsimp [gridLeft] at h ⊢
    dsimp [gridLeft] at hw
    linarith

private theorem nat_card_in_closed_window (S : Finset ℕ) (lo hi : ℝ) (hlo : lo ≤ hi)
    (h : ∀ j ∈ S, lo ≤ (j : ℝ) ∧ (j : ℝ) ≤ hi) : (S.card : ℝ) ≤ hi - lo + 1 := by
  classical
  by_cases he : S.Nonempty
  · let a : ℤ := ⌈lo⌉
    let b : ℤ := ⌊hi⌋
    have hm : ∀ j ∈ S, (j : ℤ) ∈ Finset.Icc a b := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := h j hj
      exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by exact_mod_cast h₁),
        Int.le_floor.mpr (by exact_mod_cast h₂)⟩
    obtain ⟨j,hj⟩ := he
    obtain ⟨haj,hjb⟩ := Finset.mem_Icc.mp (hm j hj)
    have hab : a ≤ b + 1 := by omega
    have hc := Finset.card_le_card_of_injOn (fun j : ℕ => (j : ℤ))
      (fun j hj => hm j hj) (fun i _ j _ e => by
        change (i : ℤ) = (j : ℤ) at e
        exact_mod_cast e)
    have hr : (S.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by exact_mod_cast hc
    have hcard : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - (a : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le a b hab
    rw [hcard] at hr
    have ha : lo ≤ (a : ℝ) := Int.le_ceil lo
    have hb : (b : ℝ) ≤ hi := Int.floor_le hi
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simpa only [Finset.card_empty, Nat.cast_zero] using (show 0 ≤ hi - lo + 1 by linarith)

theorem grid_window_card (M : ℕ) (hM : 0 < M) (lo hi : ℝ) (hlo : lo ≤ hi) :
    ((gridWindow M lo hi).card : ℝ) ≤ 2 * M * (hi - lo) + 5 := by
  classical
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hp : 0 < 2 * (M : ℝ) := by positivity
  have hlength : 2 * (M : ℝ) * (lo - 1 / 2) - 4 ≤ 2 * M * (hi - 1 / 2) := by
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hlo)]
  refine (nat_card_in_closed_window (gridWindow M lo hi) _ _ hlength ?_).trans ?_
  swap
  · ring_nf
    exact le_rfl
  intro j hj
  obtain ⟨hjrange,hjlo,hjhi⟩ := Finset.mem_filter.mp hj
  have hJ : (j : ℝ) ≤ 3 * M := by
    exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hjrange))
  have hEnd : gridLeft M j ≤ 2 := by
    dsimp [gridLeft]
    have h := (div_le_iff₀ hp).2 (show (j : ℝ) ≤ (3 / 2 : ℝ) * (2 * M) by nlinarith)
    linarith
  have hRight : gridRight M j ≤ gridLeft M j + 2 / M := by
    dsimp [gridRight]
    rw [mul_add, mul_one, mul_one_div]
    linarith [div_le_div_of_nonneg_right hEnd hMr.le]
  have hf : 2 * (M : ℝ) * gridLeft M j = (M : ℝ) + j := by
    dsimp [gridLeft]
    field_simp
    <;> ring
  have hs : 2 * (M : ℝ) * (2 / (M : ℝ)) = 4 := by field_simp <;> norm_num
  constructor
  · have hl := mul_le_mul_of_nonneg_left (hjhi.trans hRight) hp.le
    rw [mul_add, hf, hs] at hl
    linarith
  · have hh := mul_le_mul_of_nonneg_left hjlo hp.le
    rw [hf] at hh
    linarith

end
end E365M1
