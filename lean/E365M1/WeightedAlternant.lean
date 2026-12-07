import E365M1.TaylorTail
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm

/-! Finite Taylor modes share an evaluation vector across every column.
Their determinant vanishes on a repeated mode. A remainder for a column
may be represented by its own extra mode. -/
universe u v

namespace E365M1
open scoped BigOperators
noncomputable section

private theorem det_norm_le_column_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (b : ι → ℝ) (hb : ∀ i j, ‖M i j‖ ≤ b j) :
    ‖M.det‖ ≤ (Fintype.card ι).factorial * ∏ j, b j := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ j, b j := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [norm_mul, Complex.norm_intCast, abs_unit_intCast, one_mul, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hb _ j)
    _ = _ := by simp [Fintype.card_perm]

/-- If any injection of Taylor modes into the selected columns has total
weight at least W, the evaluation determinant saves the whole power X^W.
Both the evaluation points and the coefficients may vary within their bounds. -/
def FiniteWeightedEvaluationBound : Prop :=
  ∀ {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X A B W : ℝ) (hx : 1 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (weight : κ → ℝ) (v : κ → ι → ℂ) (a : ι → κ → ℂ)
    (hv : ∀ k i, ‖v k i‖ ≤ B * X^(-weight k))
    (ha : ∀ j k, ‖a j k‖ ≤ A)
    (hw : ∀ r : ι → κ, Function.Injective r → W ≤ ∑ j, weight (r j)),
  ‖(Matrix.of fun i j => ∑ k, a j k * v k i).det‖ ≤
      ((Fintype.card κ : ℝ)^(Fintype.card ι) *
        (Fintype.card ι).factorial * (A*B)^(Fintype.card ι)) * X^(-W)

theorem finite_weighted_evaluation_determinant : FiniteWeightedEvaluationBound.{u,v} := by
  intro ι κ _ _ _ X A B W hx hA hB weight v a hv ha hw
  classical
  let V (r : ι → κ) : Matrix ι ι ℂ := Matrix.of fun i j => v (r j) i
  let T (r : ι → κ) : Matrix ι ι ℂ := Matrix.of fun i j => a j (r j) * V r i j
  let g (j : ι) (k : κ) : ι → ℂ := fun i => a j k * v k i
  have hrow := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum_finset
    g (fun _ => Finset.univ)
  change Matrix.det (fun j => ∑ k, g j k) =
    ∑ r ∈ Fintype.piFinset (fun _ : ι => (Finset.univ : Finset κ)),
      Matrix.det (fun j => g j (r j)) at hrow
  rw [Fintype.piFinset_univ] at hrow
  have hexpand : (Matrix.of fun i j => ∑ k, a j k * v k i).det = ∑ r, (T r).det := by
    rw [← Matrix.det_transpose]
    change Matrix.det (fun j i => ∑ k, a j k * v k i) = _
    calc
      _ = Matrix.det (fun j => ∑ k, g j k) := by
        congr 1
        funext j i
        simp only [Finset.sum_apply, g]
      _ = _ := hrow.trans (Finset.sum_congr rfl (fun r _ => Matrix.det_transpose (T r)))
  have hterm (r : ι → κ) : ‖(T r).det‖ ≤
      (Fintype.card ι).factorial * (A*B)^(Fintype.card ι) * X^(-W) := by
    by_cases hinj : Function.Injective r
    · have hb (i j : ι) : ‖T r i j‖ ≤ (A*B) * X^(-weight (r j)) := by
        change ‖a j (r j) * v (r j) i‖ ≤ _
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (ha j _) (hv _ i) (norm_nonneg _) hA
      have heq : (∏ j, (A*B) * X^(-weight (r j))) =
          (A*B)^(Fintype.card ι) * X^(-(∑ j, weight (r j))) := by
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (zero_lt_one.trans_le hx)]
        simp only [Finset.prod_const, Finset.card_univ, Finset.sum_neg_distrib]
      have hh := det_norm_le_column_bounds (T r) _ hb
      rw [heq, ← mul_assoc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (hw r hinj))) (by positivity))
    · obtain ⟨i,j,hr,hij⟩ := Function.not_injective_iff.mp hinj
      have hz : (V r).det = 0 := Matrix.det_zero_of_column_eq hij (fun k => by
        change v (r i) k = v (r j) k
        rw [hr])
      have hzero : (T r).det = 0 := by
        change (Matrix.of fun i j => a j (r j) * V r i j).det = 0
        rw [Matrix.det_mul_row, hz, mul_zero]
      rw [hzero, norm_zero]
      positivity
  rw [hexpand]
  calc
    _ ≤ ∑ r, ‖(T r).det‖ := norm_sum_le _ _
    _ ≤ ∑ _r : ι → κ, (Fintype.card ι).factorial * (A*B)^(Fintype.card ι) * X^(-W) :=
      Finset.sum_le_sum (fun r _ => hterm r)
    _ = _ := by simp [Fintype.card_fun]; ring

/-- Giving each column its own remainder mode of weight W preserves the
same lower bound on all injective selections, even when the Taylor rank
alone is smaller than the number of columns. -/
def TaylorWeightWithTail : Prop :=
  ∀ {ι : Type u} {κ : Type v} [Fintype ι]
    (w : κ → ℝ) (W : ℝ) (hw : ∀ k, 0 ≤ w k) (hW : 0 ≤ W)
    (hmin : ∀ r : ι → κ, Function.Injective r → W ≤ ∑ j, w (r j)),
  ∀ r : ι → κ ⊕ ι, Function.Injective r →
      W ≤ ∑ j, (r j).elim w (fun _ => W)

theorem taylor_weights_with_tail : TaylorWeightWithTail.{u,v} := by
  intro ι κ _ w W hw hW hmin
  classical
  intro r hr
  by_cases tail : ∃ i j, r i = Sum.inr j
  · obtain ⟨i,j,hij⟩ := tail
    have hn (l : ι) : 0 ≤ (r l).elim w (fun _ => W) := by
      cases r l with
      | inl k => exact hw k
      | inr _ => exact hW
    simpa [hij] using (Finset.single_le_sum (s := Finset.univ)
      (f := fun l : ι => (r l).elim w (fun _ => W)) (fun l _ => hn l) (Finset.mem_univ i))
  · have hn (i : ι) : ∃ k, r i = Sum.inl k := by
      cases h : r i with
      | inl k => exact ⟨k, rfl⟩
      | inr j => exact (tail ⟨i,j,h⟩).elim
    choose s hs using hn
    have hi : Function.Injective s := fun i j h => hr (by rw [hs i, hs j, h])
    simpa only [hs, Sum.elim_inl] using hmin s hi

/-- Bound the full evaluation matrix with one genuine column remainder for
each truncated Taylor series. The entries may be evaluated at distinct
sources lying on the same chart. -/
def WeightedTaylorDeterminantBound : Prop :=
  ∀ {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (X A B W : ℝ) (hx : 1 ≤ X)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (w : κ → ℝ) (v : κ → ι → ℂ) (a : ι → κ → ℂ) (tail : ι → ι → ℂ)
    (hw : ∀ k, 0 ≤ w k)
    (hv : ∀ k i, ‖v k i‖ ≤ B * X^(-w k))
    (ha : ∀ j k, ‖a j k‖ ≤ A) (ht : ∀ i j, ‖tail i j‖ ≤ B * X^(-W))
    (hmin : ∀ r : ι → κ, Function.Injective r → W ≤ ∑ j, w (r j)),
  ‖(Matrix.of fun i j => (∑ k, a j k * v k i) + tail i j).det‖ ≤
      ((Fintype.card (κ ⊕ ι) : ℝ)^(Fintype.card ι) *
        (Fintype.card ι).factorial * (A*B)^(Fintype.card ι)) * X^(-W)

theorem weighted_taylor_determinant_with_remainder : WeightedTaylorDeterminantBound.{u,v} := by
  intro ι κ _ _ _ X A B W hx hA hB hW w v a tail hw hv ha ht hmin
  classical
  let V : κ ⊕ ι → ι → ℂ := Sum.elim v (fun j i => tail i j)
  let C (j : ι) : κ ⊕ ι → ℂ := Sum.elim (a j) (fun l => if j = l then 1 else 0)
  let weight : κ ⊕ ι → ℝ := Sum.elim w (fun _ => W)
  have hV (l : κ ⊕ ι) (i : ι) : ‖V l i‖ ≤ B * X^(-weight l) := by
    cases l with
    | inl k => exact hv k i
    | inr j => exact ht i j
  have hC (j : ι) (l : κ ⊕ ι) : ‖C j l‖ ≤ A := by
    cases l with
    | inl k => exact ha j k
    | inr i =>
      by_cases hij : j = i
      · simpa [C, hij] using hA
      · simpa [C, hij] using (zero_le_one.trans hA)
  have he (i j : ι) : (∑ l, C j l * V l i) = (∑ k, a j k * v k i) + tail i j := by
    simp [C, V, Fintype.sum_sum_type, ite_mul]
  have h := finite_weighted_evaluation_determinant X A B W hx (zero_le_one.trans hA) hB
    weight V C hV hC (taylor_weights_with_tail w W hw hW hmin)
  simpa only [he] using h

end
end E365M1
