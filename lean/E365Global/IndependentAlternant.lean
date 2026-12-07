import E365M1.WeightedAlternant

/-! In the Taylor determinant the coefficients of a mode selection appear
as their own minor. The power bound therefore uses independent selections. -/
namespace E365Global

universe u v
noncomputable section

private theorem determinant_expansion {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (V : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) :
    (V*C).det = ∑ r : ι → κ, (V.submatrix id r).det * ∏ i, C (r i) i := by
  classical
  let g (i : ι) (k : κ) : ι → ℂ := fun j => C k i * V j k
  have hrow := (Matrix.detRowAlternating (n := ι) (R := ℂ)).toMultilinearMap.map_sum_finset
    g (fun _ => Finset.univ)
  change Matrix.det (fun i => ∑ k, g i k) = ∑ r ∈ Fintype.piFinset (fun _ : ι =>
    (Finset.univ : Finset κ)), Matrix.det (fun i => g i (r i)) at hrow
  rw [Fintype.piFinset_univ] at hrow
  rw [← Matrix.det_transpose (V*C)]
  calc
    (V*C).transpose.det = Matrix.det (fun i => ∑ k, g i k) := by
      congr 1
      funext i j
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_apply, g, mul_comm]
    _ = ∑ r : ι → κ, (Matrix.of fun i j => C (r i) i * V j (r i)).det := hrow
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Matrix.det_transpose (Matrix.of _)]
      change (Matrix.of (fun i j => C (r j) j * (V.submatrix id r) i j)).det = _
      rw [Matrix.det_mul_row, mul_comm]

private theorem symmetrized_determinant {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (V : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) :
    (∑ r : ι → κ, (V.submatrix id r).det * (C.submatrix r id).det) =
      ((Fintype.card ι).factorial : ℂ)*(V*C).det := by
  classical
  let s (σ : Equiv.Perm ι) : ℂ := (Equiv.Perm.sign σ : ℤ)
  have hσ (σ : Equiv.Perm ι) :
      (∑ r : ι → κ, (V.submatrix id r).det * (s σ * ∏ i, C (r (σ i)) i)) = (V*C).det := by
    let π : (ι → κ) ≃ (ι → κ) :=
      { toFun := fun r i => r (σ i)
        invFun := fun r i => r (σ.symm i)
        left_inv := fun r => funext fun i => by simp
        right_inv := fun r => funext fun i => by simp }
    rw [determinant_expansion]
    calc
      _ = ∑ r : ι → κ, (V.submatrix id (π r)).det * ∏ i, C ((π r) i) i := by
        apply Finset.sum_congr rfl
        intro r _
        have h := Matrix.det_permute' σ (V.submatrix id r)
        change (V.submatrix id (π r)).det = s σ * (V.submatrix id r).det at h
        rw [h]
        change _ = (s σ * (V.submatrix id r).det) * ∏ i, C (r (σ i)) i
        ring
      _ = _ := Equiv.sum_comp π (fun r => (V.submatrix id r).det * ∏ i, C (r i) i)
  have hdet (r : ι → κ) : (C.submatrix r id).det = ∑ σ : Equiv.Perm ι,
      s σ * ∏ i, C (r (σ i)) i := Matrix.det_apply' _
  simp_rw [hdet, Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ σ : Equiv.Perm ι, ∑ r : ι → κ,
    (V.submatrix id r).det * (s σ * ∏ i, C (r (σ i)) i)) = _
  simp_rw [hσ]
  simp [Fintype.card_perm, nsmul_eq_mul]

private theorem column_norm_bound {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : ι → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b j) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * ∏ i, b i := by
  classical
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, b i := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [norm_mul, Complex.norm_intCast, abs_unit_intCast, one_mul, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hb _ i)
    _ = _ := by simp [Fintype.card_perm]

/-- An independent coefficient minor is the only kind of selection that can
contribute to the determinant of the actual evaluation matrix. -/
theorem independent_weighted_determinant {ι : Type u} {κ : Type v}
    [fintypeRows : Fintype ι] [decEqRows : DecidableEq ι] [fintypeModes : Fintype κ]
    (V : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (X A B W : ℝ)
    (hX : 1 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B) (weight : κ → ℝ)
    (hV : ∀ i k, ‖V i k‖ ≤ B*X^(-weight k)) (hC : ∀ k i, ‖C k i‖ ≤ A)
    (hw : ∀ r : ι → κ, (C.submatrix r id).det ≠ 0 → W ≤ ∑ i, weight (r i)) :
    ‖(V*C).det‖ ≤ (Fintype.card κ : ℝ)^(Fintype.card ι) *
      ((Fintype.card ι).factorial : ℝ)^2 * (A*B)^(Fintype.card ι) * X^(-W) := by
  classical
  let f : ℝ := (Fintype.card ι).factorial
  let n := Fintype.card ι
  have hfac : 1 ≤ f := by
    dsimp [f]
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (Fintype.card ι))
  have hterm (r : ι → κ) :
      ‖(V.submatrix id r).det * (C.submatrix r id).det‖ ≤ f^2*(A*B)^n * X^(-W) := by
    by_cases hc : (C.submatrix r id).det = 0
    · rw [hc, mul_zero, norm_zero]
      positivity
    · have hv := column_norm_bound (V.submatrix id r) (fun i => B*X^(-weight (r i)))
        (fun i k => hV i (r k))
      have ha := column_norm_bound (C.submatrix r id) (fun _ => A) (fun k i => hC (r k) i)
      have hprod : (∏ i : ι, B*X^(-weight (r i))) = B^n*X^(-(∑ i, weight (r i))) := by
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (zero_lt_one.trans_le hX)]
        simp only [Finset.prod_const, Finset.card_univ, n, Finset.sum_neg_distrib]
      rw [hprod] at hv
      have hv' : ‖(V.submatrix id r).det‖ ≤ f*(B^n*X^(-W)) :=
        hv.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg (hw r hc))) (by positivity)) (by positivity))
      have ha' : ‖(C.submatrix r id).det‖ ≤ f*A^n := by
        simpa only [f,n,Finset.prod_const,Finset.card_univ] using ha
      calc
        _ ≤ (f*(B^n*X^(-W)))*(f*A^n) := by
          rw [norm_mul]
          apply mul_le_mul hv' ha' (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_pow]; ring
  calc
    ‖(V*C).det‖ ≤ f*‖(V*C).det‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (norm_nonneg (V*C).det)
    _ = ‖(((Fintype.card ι).factorial : ℂ)*(V*C).det)‖ := by rw [norm_mul, Complex.norm_natCast]
    _ = ‖∑ r : ι → κ, (V.submatrix id r).det * (C.submatrix r id).det‖ := by
      rw [symmetrized_determinant]
    _ ≤ ∑ _r : ι → κ, f^2*(A*B)^n * X^(-W) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hterm r)
    _ = _ := by simp [n,f,nsmul_eq_mul]; ring

end
end E365Global
