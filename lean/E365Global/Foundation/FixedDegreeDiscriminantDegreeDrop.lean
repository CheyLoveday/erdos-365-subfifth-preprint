import E365Global.Foundation.FixedDegreeDiscriminant

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Losing at least two affine degrees gives a repeated root at infinity and zero determinant. -/
theorem fixedDegreeDiscr_eq_zero_of_natDegree_lt {f : R[X]} {n : ℕ} (hn : 2 ≤ n)
    (hdeg : f.natDegree < n - 1) : fixedDegreeDiscr f n = 0 := by
  unfold fixedDegreeDiscr
  suffices hdet : (fixedDegreeSylvesterDeriv f n).det = 0 by rw [hdet, zero_mul]
  -- The penultimate row is zero; the prescribed replacement only changes the final row.
  let i : Fin (n - 1 + n) := ⟨2 * n - 3, by omega⟩
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  have hn0 : n ≠ 0 := by omega
  have hi : i ≠ (⟨2 * n - 2, by omega⟩ : Fin (n - 1 + n)) := by
    apply Fin.ne_of_val_ne
    dsimp [i]
    omega
  rw [fixedDegreeSylvesterDeriv, dite_eq_right hn0, Matrix.updateRow_ne hi]
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · apply coeff_eq_zero_of_natDegree_lt
      have hj := j.isLt
      dsimp [i]
      omega
    · rfl
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt]
      · simp
      · have hj := j.isLt
        dsimp [i]
        omega
    · rfl

/-- A nonzero fixed discriminant forces the affine chart to lose at most one degree. -/
theorem natDegree_ge_of_fixedDegreeDiscr_ne_zero {f : R[X]} {n : ℕ} (hn : 2 ≤ n)
    (hD : fixedDegreeDiscr f n ≠ 0) : n - 1 ≤ f.natDegree := by
  by_contra hdeg
  exact hD (fixedDegreeDiscr_eq_zero_of_natDegree_lt hn (lt_of_not_ge hdeg))

end Polynomial
