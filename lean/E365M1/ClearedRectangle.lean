import E365M1.BranchGeometry
import Mathlib.Analysis.Complex.Norm

/-! Real and modular estimates for the very same row and rectangular column
selection. The field equality keeps the row denominators and all powers of R. -/
namespace E365M1
open P0365Subquarter
open scoped BigOperators
noncomputable section

def scaledRectangleMatrix {n : ℕ} (R : ℂ) (b d u v I J : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((b i : ℂ) / d i / R^2)^(I j) * ((v i : ℂ) / u i / R^3)^(J j)

private theorem clear_coordinate_power (s t a k : ℕ) (ht : 0 < t) (hk : k ≤ a) :
    (s : ℂ)^k * (t : ℂ)^(a-k) = (t : ℂ)^a * ((s : ℂ)/t)^k := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hh : (t : ℂ)^a = (t : ℂ)^k * (t : ℂ)^(a-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hh, div_pow]
  field_simp
  <;> ring

/-- The exact complex image of the integral minor equals the scaled
evaluation minor times its row and column factors. -/
theorem scaled_cleared_rectangle_minor {n : ℕ} (R : ℂ) (hR : R ≠ 0) (a c : ℕ)
    (b d u v I J : Fin n → ℕ) (hI : ∀ j, I j ≤ a) (hJ : ∀ j, J j ≤ c)
    (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i) :
    (((Matrix.of fun i j => rectangleRow a c (b i) (d i) (u i) (v i) (I j) (J j)).det : ℤ) : ℂ) =
      (∏ i, (d i : ℂ)^a * (u i : ℂ)^c) * (∏ j, R^(2*I j + 3*J j)) *
        (scaledRectangleMatrix R b d u v I J).det := by
  classical
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    rectangleRow a c (b i) (d i) (u i) (v i) (I j) (J j)
  let A := scaledRectangleMatrix R b d u v I J
  let row (i : Fin n) := (d i : ℂ)^a * (u i : ℂ)^c
  let col (j : Fin n) := R^(2*I j + 3*J j)
  have hentry (i j : Fin n) : ((M i j : ℤ) : ℂ) = row i * (col j * A i j) := by
    change ((rectangleRow a c (b i) (d i) (u i) (v i) (I j) (J j) : ℤ) : ℂ) = _
    simp only [rectangleRow, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    rw [mul_assoc ((b i : ℂ)^I j * (d i : ℂ)^(a-I j)),
      clear_coordinate_power _ _ _ _ (hd i) (hI j), clear_coordinate_power _ _ _ _ (hu i) (hJ j)]
    have h1 : (b i : ℂ) / d i = R^2 * ((b i : ℂ) / d i / R^2) := by field_simp
    have h2 : (v i : ℂ) / u i = R^3 * ((v i : ℂ) / u i / R^3) := by field_simp
    conv_lhs => rw [h1, h2, mul_pow, mul_pow]
    simp only [row, col, A, scaledRectangleMatrix, Matrix.of_apply, pow_add, pow_mul]
    ring
  have he : (Int.castRingHom ℂ).mapMatrix M = (Matrix.of fun i j => row i * (col j * A i j)) := by
    ext i j
    exact hentry i j
  change (Int.castRingHom ℂ) M.det = (∏ i, row i) * (∏ j, col j) * A.det
  rw [RingHom.map_det, he]
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => col j * A i j
  change (Matrix.of fun i j => row i * C i j).det = _
  rw [Matrix.det_mul_column]
  change (∏ i, row i) * (Matrix.of fun i j => col j * A i j).det = _
  rw [Matrix.det_mul_row, mul_assoc]

/-- An estimate for the scaled complex evaluation matrix can be used
directly on a single smooth original residue class. -/
theorem smooth_scaled_rectangle_minor_vanishes {n : ℕ} (hn : 0 < n)
    (F : SourcePolynomial) (p a c : ℕ) (hp : p.Prime) (R : ℂ) (hR : R ≠ 0)
    (b d u v I J : Fin n → ℕ) (hI : ∀ j, I j ≤ a) (hJ : ∀ j, J j ≤ c)
    (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i)
    (hF : ∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0)
    (hg : ∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p)
    (hres : ∀ i j, sourceReduction (b i) (d i) (u i) (v i) p =
      sourceReduction (b j) (d j) (u j) (v j) p)
    (hsmall : ‖∏ i, (d i : ℂ)^a * (u i : ℂ)^c‖ * ‖∏ j, R^(2*I j + 3*J j)‖ *
      ‖(scaledRectangleMatrix R b d u v I J).det‖ < (p : ℝ)^n.choose 2) :
    (Matrix.of fun i j => rectangleRow a c (b i) (d i) (u i) (v i) (I j) (J j)).det = 0 := by
  apply integer_minor_vanishes_of_strict_bound p (n.choose 2) _
    (smooth_rectangle_minor_divisible hn F p a c hp b d u v I J hI hJ hd hu hF hg hres)
  rw [← Complex.norm_intCast, scaled_cleared_rectangle_minor R hR a c b d u v I J hI hJ hd hu,
    norm_mul, norm_mul]
  exact hsmall

end
end E365M1
