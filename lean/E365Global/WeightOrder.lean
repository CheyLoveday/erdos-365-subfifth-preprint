import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! A finite real-weight count for the original determinant modes. The
normal exponent indexes rows and the tangent exponent indexes each row. -/
namespace E365Global
noncomputable section

def modeWeight (m : ℝ) (e : ℕ × ℕ) : ℝ := (e.1 : ℝ)*m+e.2

/-- Sum the floor bound for each normal exponent and complete the square.
The half unit here suffices for the one-unit error in the ordinary proof. -/
theorem real_mode_card (m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t)
    (S : Finset (ℕ × ℕ)) (hS : ∀ e ∈ S, modeWeight m e ≤ t) :
    2*m*(S.card : ℝ) ≤ (t+m+1/2)^2 := by
  let n := ⌊t⌋₊+1
  let row := fun j : ℕ => S.filter (fun e => e.2=j)
  have hf : ∀ e ∈ S, e.2 ∈ Finset.range n := by
    intro e he
    have hv : (e.2 : ℝ) ≤ t := by
      have h := hS e he
      unfold modeWeight at h
      linarith [mul_nonneg (Nat.cast_nonneg e.1) hm.le]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff ht).2 hv))
  have hc : (S.card : ℝ) = ∑ j ∈ Finset.range n, ((row j).card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) hf
    exact_mod_cast h
  have hrow (j : ℕ) (hj : j∈Finset.range n) : ((row j).card : ℝ) ≤ (t-j)/m+1 := by
    have hj' : (j : ℝ) ≤ t :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (Nat.floor_le ht)
    have hnonneg : 0 ≤ (t-j)/m := div_nonneg (sub_nonneg.mpr hj') hm.le
    let a := ⌊(t-j)/m⌋₊
    have hinj : Set.InjOn (fun e : ℕ × ℕ => e.1) (↑(row j) : Set (ℕ × ℕ)) := by
      intro e he f hff h
      exact Prod.ext h ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hff).2.symm)
    have hsub : (row j).image Prod.fst ⊆ Finset.range (a+1) := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hes,hej⟩ := Finset.mem_filter.mp he
      have hv := hS e hes
      simp only [modeWeight,hej] at hv
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hnonneg).2
        ((le_div_iff₀ hm).2 (by linarith))))
    have hn : (row j).card ≤ a+1 := by
      rw [← Finset.card_image_of_injOn hinj, ← Finset.card_range (a+1)]
      exact Finset.card_le_card hsub
    calc
      ((row j).card : ℝ) ≤ (a : ℝ)+1 := by exact_mod_cast hn
      _ ≤ _ := add_le_add_left (Nat.floor_le hnonneg) 1
  have hsum : ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ)*((n : ℝ)-1)/2 := by
    have h := Finset.sum_range_id_mul_two n
    have hc' : ((∑ j ∈ Finset.range n, j : ℕ) : ℝ)*2 = (n : ℝ)*(n-1 : ℕ) := by exact_mod_cast h
    rw [Nat.cast_sub (show 1 ≤ n from Nat.succ_le_succ (Nat.zero_le _)),Nat.cast_one,Nat.cast_sum] at hc'
    exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2 hc'
  have hbound : (S.card : ℝ) ≤ ((n : ℝ)*(t+m) - (n : ℝ)*((n : ℝ)-1)/2)/m := by
    rw [hc]
    refine (Finset.sum_le_sum hrow).trans_eq ?_
    calc
      _ = ∑ j ∈ Finset.range n, (t+m-j)/m := by
        apply Finset.sum_congr rfl
        intro j _
        field_simp <;> ring
      _ = _ := by
        rw [← Finset.sum_div,Finset.sum_sub_distrib,hsum]
        simp [mul_comm] <;> ring
  have hmul := (le_div_iff₀ hm).mp hbound
  nlinarith only [hmul,sq_nonneg (t+m+1/2-(n : ℝ))]

/-- A least-weight shift set can have ties at its cutoff. The excess number
of distinct augmented modes pays the weight of the cutoff in every case. -/
theorem real_weight_difference (m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t)
    (shifts used : Finset (ℕ × ℕ)) (h : ℕ) (hcard : used.card = shifts.card+h)
    (hlow : ∀ e ∈ shifts, modeWeight m e ≤ t)
    (hhigh : ∀ e ∈ used, e ∉ shifts → t ≤ modeWeight m e) :
    (∑ e ∈ shifts, modeWeight m e) +
      (h : ℝ)*(Real.sqrt (2*m*shifts.card)-1-m) ≤ ∑ e ∈ used, modeWeight m e := by
  have hroot : Real.sqrt (2*m*shifts.card) ≤ t+m+1/2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact real_mode_card m t hm ht shifts hlow
  let f := fun e => modeWeight m e - t
  have hsum : (∑ e ∈ shifts, f e) ≤ ∑ e ∈ used, f e := by
    calc
      _ ≤ ∑ e ∈ shifts ∩ used, f e :=
        Finset.sum_le_sum_of_subset_of_nonpos (Finset.inter_subset_left) (fun e he _ => sub_nonpos.mpr (hlow e he))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by
        intro e he hnot
        exact sub_nonneg.mpr (hhigh e he (fun hmem => hnot (Finset.mem_inter.mpr ⟨hmem,he⟩))))
  unfold f at hsum
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_add] at hsum
  have hs := mul_le_mul_of_nonneg_left
    (show Real.sqrt (2*m*shifts.card)-1-m ≤ t by linarith) (Nat.cast_nonneg h)
  linarith

end
end E365Global
