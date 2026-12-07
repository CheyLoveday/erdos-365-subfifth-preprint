import E365Global.Foundation.FixedDegreeDiscriminant

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Multiplying the prescribed final row by the top coefficient recovers the fixed Sylvester
matrix. No nonzero coefficient or actual-degree assumption is needed. -/
theorem fixedDegreeSylvesterDeriv_updateRow (f : R[X]) {n : ℕ} (hn : 0 < n) :
    (fixedDegreeSylvesterDeriv f n).updateRow ⟨2 * n - 2, by omega⟩
      (f.coeff n • (fixedDegreeSylvesterDeriv f n ⟨2 * n - 2, by omega⟩)) =
        f.derivative.sylvester f (n - 1) n := by
  have hn0 : n ≠ 0 := by omega
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [fixedDegreeSylvesterDeriv, dite_eq_right hn0]
  rcases ne_or_eq i (2 * n - 2) with hi' | rfl
  · rw [Matrix.updateRow_ne (Fin.ne_of_val_ne hi'),
      Matrix.updateRow_ne (Fin.ne_of_val_ne hi')]
  · -- The final row has only the top coefficient and n times that coefficient.
    simp only [sylvester, Fin.addCases, Set.mem_Icc, coeff_derivative, eq_rec_constant,
      Matrix.updateRow_self, Matrix.updateRow_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Matrix.of_apply, Fin.castLT_mk, tsub_le_iff_right,
      Fin.cast_mk, Fin.subNat_mk, dite_eq_ite]
    split_ifs
    on_goal 2 => rw [show n = 1 by omega]
    on_goal 3 =>
      rw [← Nat.cast_one (R := R), ← Nat.cast_add, show n = 1 by omega]
      simp
    on_goal 6 =>
      rw [← Nat.cast_one (R := R), ← Nat.cast_add]
      have : 2 * n - 2 - (j - (n - 1)) + 1 = n := by omega
      simp [this]
    all_goals grind

/-- The fixed-degree resultant/discriminant relation keeps the top coefficient, even if zero.
It is not permission to cancel that coefficient in a dropped-degree chart. -/
theorem resultant_deriv_fixedDegree (f : R[X]) {n : ℕ} (hn : 0 < n) :
    resultant f f.derivative n (n - 1) =
      (-1) ^ (n * (n - 1) / 2) * f.coeff n * fixedDegreeDiscr f n := by
  rw [resultant_comm, resultant, ← fixedDegreeSylvesterDeriv_updateRow f hn,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, fixedDegreeDiscr, mul_comm n]
  ring_nf
  rw [Nat.div_mul_cancel (by
    convert Nat.two_dvd_mul_add_one (n - 1) using 2
    omega)]

end Polynomial
