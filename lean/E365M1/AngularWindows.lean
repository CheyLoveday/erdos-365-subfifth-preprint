import E365M1.IndexedGrid

/-! A window in the angular coordinate meets a bounded number of the
original grid intervals, in either source orientation. -/
namespace E365M1

noncomputable section

/-- Pull an angular window back to the original normalized kernel ratio. -/
def angularGridWindow (M : ℕ) (inverse : Bool) (lo hi : ℝ) : Finset ℕ :=
  if inverse then gridWindow M (1 / hi^2) (1 / lo^2) else gridWindow M (lo^2) (hi^2)

private theorem square_interval_width (lo hi : ℝ) (hlo : 1/2 ≤ lo) (hle : lo ≤ hi)
    (hhi : hi ≤ 2) : hi^2 - lo^2 ≤ 4*(hi-lo) := by
  have hl : lo ≤ 2 := hle.trans hhi
  have hf : hi+lo ≤ 4 := by linarith
  have hh := mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hle)
  nlinarith

private theorem reciprocal_square_interval_width (lo hi : ℝ) (hlo : 1/2 ≤ lo)
    (hle : lo ≤ hi) (hhi : hi ≤ 2) : 1/lo^2 - 1/hi^2 ≤ 64*(hi-lo) := by
  have hLo : 0 < lo := by linarith
  have hHi : 0 < hi := hLo.trans_le hle
  have hProduct : (1/16 : ℝ) ≤ lo^2*hi^2 := by
    have h₁ : (1/4 : ℝ) ≤ lo^2 := by
      nlinarith [mul_nonneg (show 0 ≤ lo-1/2 by linarith) (show 0 ≤ lo+1/2 by linarith)]
    have h₂ : (1/4 : ℝ) ≤ hi^2 := by
      nlinarith [mul_nonneg (show 0 ≤ hi-1/2 by linarith) (show 0 ≤ hi+1/2 by linarith)]
    calc
      (1/16 : ℝ) = (1/4)*(1/4) := by norm_num
      _ ≤ lo^2*hi^2 := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [show 1/lo^2 - 1/hi^2 = (hi^2-lo^2)/(lo^2*hi^2) by field_simp <;> ring]
  apply (div_le_iff₀ (by positivity : 0 < lo^2*hi^2)).2
  calc
    hi^2-lo^2 ≤ 4*(hi-lo) := square_interval_width lo hi hlo hle hhi
    _ = 64*(hi-lo)*(1/16) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hProduct (by linarith)

theorem angular_grid_window_card (M : ℕ) (hM : 0 < M) (inverse : Bool) (lo hi : ℝ)
    (hlo : 1/2 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 2) :
    ((angularGridWindow M inverse lo hi).card : ℝ) ≤ 128*M*(hi-lo)+5 := by
  have hLo : 0 < lo := by linarith
  have hSq : lo^2 ≤ hi^2 := pow_le_pow_left₀ hLo.le hle _
  have hM2 : 0 ≤ 2*(M : ℝ) := by positivity
  cases inverse with
  | false =>
    simp only [angularGridWindow, Bool.false_eq_true, ite_false]
    apply (grid_window_card M hM _ _ hSq).trans
    have hW := mul_le_mul_of_nonneg_left (square_interval_width lo hi hlo hle hhi) hM2
    nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) by positivity) (sub_nonneg.mpr hle)]
  | true =>
    simp only [angularGridWindow, ite_true]
    apply (grid_window_card M hM _ _ (one_div_le_one_div_of_le (by positivity) hSq)).trans
    have hW := mul_le_mul_of_nonneg_left (reciprocal_square_interval_width lo hi hlo hle hhi) hM2
    nlinarith only [hW]

/-- A source in the angular window is charged to its existing interval. -/
theorem angular_grid_window_contains (M j : ℕ) (reverse : Bool) (lo hi w s : ℝ)
    (hlo : 0 < lo) (hwLo : lo ≤ w) (hwHi : w ≤ hi)
    (hcoord : s = if reverse then 1/w^2 else w^2) (hj : j ∈ Finset.range (3*M+1))
    (hL : gridLeft M j ≤ s) (hR : s ≤ gridRight M j) : j ∈ angularGridWindow M reverse lo hi := by
  classical
  have hw : 0 < w := hlo.trans_le hwLo
  have hwl : lo^2 ≤ w^2 := pow_le_pow_left₀ hlo.le hwLo _
  have hwh : w^2 ≤ hi^2 := pow_le_pow_left₀ hw.le hwHi _
  cases reverse with
  | false =>
    simp only [angularGridWindow, Bool.false_eq_true, ite_false]
    simp only [Bool.false_eq_true, ite_false] at hcoord
    exact Finset.mem_filter.mpr ⟨hj, hL.trans (hcoord.symm ▸ hwh),
      (hcoord.symm ▸ hwl).trans hR⟩
  | true =>
    simp only [angularGridWindow, ite_true]
    simp only [ite_true] at hcoord
    have hlow : 1/hi^2 ≤ s := hcoord ▸ one_div_le_one_div_of_le (by positivity) hwh
    have hhigh : s ≤ 1/lo^2 := hcoord ▸ one_div_le_one_div_of_le (by positivity) hwl
    exact Finset.mem_filter.mpr ⟨hj, hL.trans hhigh, hlow.trans hR⟩

end
end E365M1
