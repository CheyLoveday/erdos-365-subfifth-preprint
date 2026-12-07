import E365M1.WeightedAlternant
import E365M1.ShiftExterior
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A bordered determinant computes the quotient estimate on the very same
evaluation rows. The extra rows can be coordinate evaluations selecting a
nonzero minor of the scaled shifts. -/
namespace E365Global

universe uRow uShift uCol
noncomputable section

def scaleModes {κ ι : Type*} (X : ℝ) (weight : κ → ℝ) (C : Matrix κ ι ℂ) : Matrix κ ι ℂ :=
  Matrix.of fun k j => (X^(-weight k) : ℝ) * C k j

/-- Select an actual translated minor and retain the product of the individual
shift scales. In the application v is the coefficient vector after scaling
the polynomial; each extra row factor is the scale of its own monomial. -/
theorem selected_shift_minor (r q l : ℕ) (s : Fin l → Fin 2 →₀ ℕ) (B : ℕ)
    (hs : StrictMono (fun i => s i 0+B*s i 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E365M1.ShapeIndex r q → ℂ, v ≠ 0 →
      ∀ t : Fin l → ℝ, (∀ i, 0 ≤ t i) → ∃ j : E365M1.ShapeIndex r q,
        c*‖v‖^l*(∏ i, t i) ≤
          ‖(Matrix.of fun i k => (t i : ℂ)*
            E365M1.shiftMinor (E365M1.polynomialOfShape v) s (E365M1.shapeExponent j) i k).det‖ := by
  classical
  obtain ⟨c, hc, hbound⟩ := E365M1.uniform_shift_exterior_lower r q l s B hs
  refine ⟨c, hc, ?_⟩
  intro v hv t ht
  have hpos : 0 < c*‖v‖^l := mul_pos hc (pow_pos (norm_pos_iff.mpr hv) _)
  obtain ⟨j, hj⟩ : ∃ j, c*‖v‖^l ≤ ‖E365M1.shiftExterior s v j‖ := by
    by_contra! he
    exact (not_lt_of_ge (hbound v hv)) ((pi_norm_lt_iff hpos).2 he)
  refine ⟨j, ?_⟩
  let A := E365M1.shiftMinor (E365M1.polynomialOfShape v) s (E365M1.shapeExponent j)
  change c*‖v‖^l*(∏ i, t i) ≤ ‖(Matrix.of fun i k => (t i : ℂ)*A i k).det‖
  have ht' (i : Fin l) : ‖(t i : ℂ)‖ = t i := by
    rw [Complex.norm_real, Real.norm_of_nonneg (ht i)]
  rw [Matrix.det_mul_column, norm_mul, norm_prod]
  simp only [ht']
  calc
    c*‖v‖^l*(∏ i, t i) ≤ ‖A.det‖*(∏ i, t i) :=
      mul_le_mul_of_nonneg_right hj (Finset.prod_nonneg fun i _ => ht i)
    _ = _ := mul_comm _ _

/-- The upper estimate before division by the selected shift minor. The
single matrix E occurs in the zero block and the original determinant. -/
theorem augmented_weighted_minor {ι : Type uRow} {η : Type uShift} {κ : Type uCol} [finiteRow : Fintype ι] [decEqRow : DecidableEq ι]
    [finiteShift : Fintype η] [decEqShift : DecidableEq η] [finiteCol : Fintype κ]
    (X A B W : ℝ) (hx : 1 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B) (w : κ → ℝ)
    (E : Matrix ι κ ℂ) (L : Matrix η κ ℂ) (C : Matrix κ ι ℂ) (S : Matrix κ η ℂ)
    (hE : ∀ i k, ‖E i k‖ ≤ B) (hL : ∀ i k, ‖L i k‖ ≤ B)
    (hC : ∀ k j, ‖C k j‖ ≤ A) (hS : ∀ k j, ‖S k j‖ ≤ A)
    (hvanish : E * scaleModes X w S = 0)
    (hw : ∀ f : ι ⊕ η → κ, Function.Injective f → W ≤ ∑ j, w (f j)) :
    ‖(E * scaleModes X w C).det‖ * ‖(L * scaleModes X w S).det‖ ≤
      ((Fintype.card κ : ℝ)^(Fintype.card (ι ⊕ η)) *
        (Fintype.card (ι ⊕ η)).factorial * (A*B)^(Fintype.card (ι ⊕ η))) * X^(-W) := by
  classical
  let V := Matrix.fromRows E L
  let T := Matrix.fromCols C S
  let T' := Matrix.fromCols (scaleModes X w C) (scaleModes X w S)
  let v (k : κ) (i : ι ⊕ η) : ℂ := V i k * (X^(-w k) : ℝ)
  let a (j : ι ⊕ η) (k : κ) := T k j
  have hv (k : κ) (i : ι ⊕ η) : ‖v k i‖ ≤ B*X^(-w k) := by
    have hn : 0 ≤ X^(-w k) := Real.rpow_nonneg (zero_le_one.trans hx) _
    have hb : ‖V i k‖ ≤ B := by cases i with
      | inl i => exact hE i k
      | inr j => exact hL j k
    simpa only [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn] using
      mul_le_mul_of_nonneg_right hb hn
  have ha (j : ι ⊕ η) (k : κ) : ‖a j k‖ ≤ A := by
    cases j with
    | inl i => exact hC k i
    | inr j => exact hS k j
  have he : (Matrix.of fun i j => ∑ k, a j k * v k i) = V*T' := by
    ext i j
    change (∑ k, a j k * v k i) = ∑ k, V i k*T' k j
    apply Finset.sum_congr rfl
    intro k _
    cases j <;> dsimp [v, a, T, T', scaleModes, Matrix.fromCols] <;> ring
  have hprod : (V*T').det = (E*scaleModes X w C).det * (L*scaleModes X w S).det := by
    rw [show V*T' = Matrix.fromBlocks (E*scaleModes X w C) (E*scaleModes X w S)
      (L*scaleModes X w C) (L*scaleModes X w S) from Matrix.fromRows_mul_fromCols ..,
      hvanish, Matrix.det_fromBlocks_zero₁₂]
  have est := E365M1.finite_weighted_evaluation_determinant X A B W hx hA hB w v a hv ha hw
  rwa [he, hprod, norm_mul] at est

end
end E365Global
