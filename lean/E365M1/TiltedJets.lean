import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Cast.Field

/-! Exact coefficients of the Taylor jets of the sections
`(y + ξ)^(2i) * ((y + ξ)^3 + z)^j`. The order-six cutoff is
checked by a denominator-cleared left inverse on selected rows. -/

namespace E365M1
open Matrix
open scoped BigOperators

def jetEntry (i j a b : ℕ) : ℤ :=
  (j.choose b : ℤ) * ((2*i + 3*(j-b)).choose a : ℤ)

def jetMatrix {n : ℕ} (q : ℕ) (jets : Fin n → ℕ × ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun row col => jetEntry (col.val/(q+1)) (col.val%(q+1)) (jets row).1 (jets row).2

private theorem left_inverse_detect {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (h : B * A = Matrix.diagonal (fun _ => d)) (v : Fin n → K) (hv : A.map (Int.castRingHom K) *ᵥ v = 0) : v = 0 := by
  have hscaled : B.map (Int.castRingHom K) * A.map (Int.castRingHom K) =
      (d : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    rw [← Matrix.map_mul, h]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Int.coe_castRingHom, Matrix.diagonal_apply,
      smul_eq_mul, Matrix.one_apply]
    split_ifs <;> simp
  have hzero : (B.map (Int.castRingHom K) * A.map (Int.castRingHom K)) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [hscaled, Matrix.smul_mulVec, Matrix.one_mulVec] at hzero
  ext i
  have hi : (d : K) * v i = 0 := congrFun hzero i
  exact (mul_eq_zero.mp hi).resolve_left (Int.cast_ne_zero.mpr hd)

/-- An integer certificate establishes the row cutoff over any characteristic
zero field. This lets the real and complex arguments share the same certificate. -/
theorem jet_cutoff_of_left_inverse {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (q cutoff : ℕ) (jets : Fin n → ℕ × ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (hd : d ≠ 0) (hjets : ∀ k, (jets k).1 + 6*(jets k).2 ≤ cutoff)
    (hinv : B * jetMatrix q jets = Matrix.diagonal (fun _ => d))
    (v : Fin n → K)
    (h : ∀ a b, a + 6*b ≤ cutoff →
      ∑ k : Fin n, (jetEntry (k.val/(q+1)) (k.val%(q+1)) a b : K) * v k = 0) :
    v = 0 := by
  apply left_inverse_detect _ B d hd hinv v
  ext i
  exact h _ _ (hjets i)

end E365M1
