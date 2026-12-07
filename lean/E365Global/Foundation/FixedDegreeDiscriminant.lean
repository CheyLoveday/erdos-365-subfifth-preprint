import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The modified Sylvester matrix with a supplied degree, including coefficients zero at infinity.
The degree-zero branch is a totalized extension, not a binary-discriminant convention. -/
noncomputable def fixedDegreeSylvesterDeriv (f : R[X]) (n : ℕ) :
    Matrix (Fin (n - 1 + n)) (Fin (n - 1 + n)) R :=
  if hn : n = 0 then 0
  else (f.derivative.sylvester f (n - 1) n).updateRow ⟨2 * n - 2, by omega⟩
    (fun j ↦ if ↑j = n - 2 then 1 else (if ↑j = 2 * n - 2 then n else 0))

/-- A division-free fixed-degree discriminant determinant. Its projective laws are proved
separately; its name does not by itself identify an intrinsic binary-form invariant. -/
noncomputable def fixedDegreeDiscr (f : R[X]) (n : ℕ) : R :=
  (fixedDegreeSylvesterDeriv f n).det * (-1) ^ (n * (n - 1) / 2)

/-- At the actual polynomial degree, the matrix is exactly Mathlib's existing matrix. -/
theorem fixedDegreeSylvesterDeriv_natDegree (f : R[X]) :
    fixedDegreeSylvesterDeriv f f.natDegree = f.sylvesterDeriv := rfl

/-- Keeping the actual polynomial degree recovers the existing discriminant. -/
theorem fixedDegreeDiscr_natDegree (f : R[X]) :
    fixedDegreeDiscr f f.natDegree = f.discr := rfl

/-- Ordinary discriminant agreement requires the actual-degree chart hypothesis. -/
theorem fixedDegreeDiscr_eq_discr {f : R[X]} {n : ℕ} (hf : f.natDegree = n) :
    fixedDegreeDiscr f n = f.discr := by
  subst n
  exact fixedDegreeDiscr_natDegree f

private theorem sylvester_C_mul_both (f g : R[X]) (m n : ℕ) (t : R) :
    sylvester (C t * f) (C t * g) m n = t • sylvester f g m n := by
  ext i j
  induction j using Fin.addCases <;>
    simp [sylvester, coeff_C_mul, smul_eq_mul, mul_ite]

/-- Scaling every coefficient scales every unmodified row, but not the prescribed final row. -/
theorem fixedDegreeDiscr_C_mul (f : R[X]) {n : ℕ} (hn : 0 < n) (t : R) :
    fixedDegreeDiscr (C t * f) n = t ^ (2 * (n - 1)) * fixedDegreeDiscr f n := by
  have hn0 : n ≠ 0 := by omega
  unfold fixedDegreeDiscr fixedDegreeSylvesterDeriv
  simp only [hn0, ↓reduceDIte, derivative_C_mul, sylvester_C_mul_both]
  rw [Matrix.det_updateRow_smul_left]
  have hsize : Fintype.card (Fin (n - 1 + n)) - 1 = 2 * (n - 1) := by
    simp only [Fintype.card_fin]
    omega
  rw [hsize, mul_assoc]

/-- The zero form has zero determinant in source degrees; the linear extension is different. -/
theorem fixedDegreeDiscr_zero {n : ℕ} (hn : 2 ≤ n) :
    fixedDegreeDiscr (0 : R[X]) n = 0 := by
  have hpos : 0 < 2 * (n - 1) := by omega
  simpa [ne_of_gt hpos] using
    fixedDegreeDiscr_C_mul (0 : R[X]) (n := n) (by omega) (0 : R)

/-- Negating a form leaves its discriminant unchanged, not its signed solution set. -/
theorem fixedDegreeDiscr_neg (f : R[X]) {n : ℕ} (hn : 0 < n) :
    fixedDegreeDiscr (-f) n = fixedDegreeDiscr f n := by
  simpa [pow_mul] using fixedDegreeDiscr_C_mul f hn (-1 : R)

/-- Coefficient mapping preserves the matrix because the supplied degree is not recomputed. -/
theorem fixedDegreeSylvesterDeriv_map (f : R[X]) (n : ℕ) (φ : R →+* S) :
    fixedDegreeSylvesterDeriv (f.map φ) n = φ.mapMatrix (fixedDegreeSylvesterDeriv f n) := by
  by_cases hn : n = 0
  · subst n
    simp [fixedDegreeSylvesterDeriv]
  · simp only [fixedDegreeSylvesterDeriv, hn, ↓reduceDIte, derivative_map,
      sylvester_map_map]
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.updateRow_apply, apply_ite φ]

/-- The fixed-degree determinant is compatible with any coefficient ring homomorphism. -/
theorem fixedDegreeDiscr_map (f : R[X]) (n : ℕ) (φ : R →+* S) :
    fixedDegreeDiscr (f.map φ) n = φ (fixedDegreeDiscr f n) := by
  simp [fixedDegreeDiscr, fixedDegreeSylvesterDeriv_map, RingHom.map_det]

end Polynomial
