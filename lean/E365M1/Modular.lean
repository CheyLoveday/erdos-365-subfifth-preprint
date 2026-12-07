import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic

/-!
M1.03 determinant divisibility for any positive number of sections.
The argument generalizes the frozen eight-column lemma in
`PaperProofs.SmoothSources`.
-/

namespace E365M1
open Polynomial
open scoped BigOperators
noncomputable section

theorem evaluation_det_zero {R : Type*} [CommRing R] {n : ℕ}
    (hn : 0 < n) (a : R) (ha : a ^ (∑ j : Fin n, j.val) = 0)
    (z : Fin n → R) (hz : ∀ i, ∃ w : R, z i = a * w)
    (f : Fin n → Polynomial R) :
    (Matrix.of (fun i j : Fin n => (f j).eval (z i))).det = 0 := by
  classical
  cases subsingleton_or_nontrivial R with
  | inl h =>
      letI := h
      exact Subsingleton.elim _ _
  | inr h =>
    letI : Nontrivial R := h
    let Q : Polynomial R := ∏ i : Fin n, (X - C (z i))
    have hmon : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))
    have hdegree : Q.natDegree = n := by
      dsimp [Q]
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))]
      simp
    have hQone : Q ≠ 1 := by intro h; rw [h, natDegree_one] at hdegree; omega
    let rem (j : Fin n) := f j %ₘ Q
    have hrem (j : Fin n) : (rem j).natDegree < n := by
      simpa [rem, hdegree] using natDegree_modByMonic_lt (f j) hmon hQone
    have hroot (i : Fin n) : Q.eval (z i) = 0 := by
      dsimp [Q]
      rw [eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    have heval (i j : Fin n) : (rem j).eval (z i) = (f j).eval (z i) := by
      exact eval₂_modByMonic_eq_self_of_root (f := RingHom.id R) (hroot i)
    let B : Matrix (Fin n) (Fin n) R := fun k j => (rem j).coeff k
    have hmatrix : Matrix.of (fun i j => (f j).eval (z i)) = Matrix.vandermonde z * B := by
      ext i j
      simp only [Matrix.of_apply]
      rw [← heval i j, Matrix.mul_apply]
      simp only [Matrix.vandermonde_apply, B]
      rw [show (∑ k : Fin n, z i ^ k.val * (rem j).coeff k.val) =
      ∑ k ∈ Finset.range n, z i ^ k * (rem j).coeff k from
        Fin.sum_univ_eq_sum_range (fun k : ℕ => z i ^ k * (rem j).coeff k) n]
      simpa only [mul_comm] using (eval_eq_sum_range' (hrem j) (z i))
    choose w hw using hz
    have hv : Matrix.vandermonde z =
        Matrix.of (fun i j : Fin n => a^(j.val) * Matrix.vandermonde w i j) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.vandermonde_apply, hw i, mul_pow]
    have hprod : (∏ j : Fin n, a^j.val) = 0 := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact ha
    rw [hmatrix, Matrix.det_mul, hv, Matrix.det_mul_row, hprod, zero_mul, zero_mul]

/-- Integer minors with a common polynomial chart modulo the indicated power.
The row scalars represent the original integer clearing on that same tuple. -/
theorem chart_minor_divisible {n : ℕ} (hn : 0 < n) (p : ℕ)
    (V : Matrix (Fin n) (Fin n) ℤ)
    (z scale : Fin n → ZMod (p ^ (∑ j : Fin n, j.val)))
    (f : Fin n → Polynomial (ZMod (p ^ (∑ j : Fin n, j.val))))
    (hz : ∀ i, ∃ w, z i = (p : ZMod (p ^ (∑ j : Fin n, j.val))) * w)
    (hV : V.map (Int.castRingHom _) =
      Matrix.of (fun i j => scale i * (f j).eval (z i))) :
    ((p ^ (∑ j : Fin n, j.val) : ℕ) : ℤ) ∣ V.det := by
  let k := ∑ j : Fin n, j.val
  let R := ZMod (p ^ k)
  have ha : (p : R) ^ k = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ k)
  have hzero := evaluation_det_zero hn (p : R) ha z hz f
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd V.det (p ^ k)).mp
  change (Int.castRingHom R) V.det = 0
  rw [RingHom.map_det]
  change (V.map (Int.castRingHom R)).det = 0
  rw [hV]
  calc
    _ = (∏ i, scale i) * (Matrix.of (fun i j : Fin n => (f j).eval (z i))).det :=
      Matrix.det_mul_column scale _
    _ = 0 := by rw [hzero, mul_zero]

theorem modular_exponent_eq_choose (n : ℕ) :
    (∑ j : Fin n, j.val) = n.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j), Finset.sum_range_id, Nat.choose_two_right]

end
end E365M1
