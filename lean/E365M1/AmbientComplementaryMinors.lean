import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A determinant identity for an evaluation row space and its orthogonal
shift row space. The ratio is independent of the selected ambient columns. -/
namespace E365M1
open Matrix
open scoped Matrix BigOperators

/-- Orthogonality makes the product of the two stacked determinants
block triangular, for every choice of bottom selector rows. -/
theorem stacked_orthogonal_determinants {ι κ K : Type*}
    [finLeft : Fintype ι] [finRight : Fintype κ] [decLeft : DecidableEq ι] [decRight : DecidableEq κ] [ringK : CommRing K]
    (A : Matrix ι (ι ⊕ κ) K) (B E : Matrix κ (ι ⊕ κ) K)
    (hAB : A * B.transpose = 0) :
    (fromRows A E).det * (fromRows A B).det =
      (A * A.transpose).det * (E * B.transpose).det := by
  rw [← det_transpose (fromRows A B), ← det_mul, transpose_fromRows,
      fromRows_mul_fromCols, hAB, det_fromBlocks_zero₁₂]

private def complementarySelector {ι κ K : Type*}
    [DecidableEq ι] [DecidableEq κ] [Zero K] [One K]
    (e : Equiv.Perm (ι ⊕ κ)) : Matrix κ (ι ⊕ κ) K :=
  fun i j => if j = e (Sum.inr i) then 1 else 0

/-- All signed complementary minors share the same scalar. The
nonsingularity premise is on one stacked matrix and precedes the choice
of columns. -/
theorem complementary_minor_scalar {ι κ K : Type*}
    [finLeft : Fintype ι] [finRight : Fintype κ] [decLeft : DecidableEq ι] [decRight : DecidableEq κ] [fieldK : Field K]
    (A : Matrix ι (ι ⊕ κ) K) (B : Matrix κ (ι ⊕ κ) K)
    (hAB : A * B.transpose = 0) (hdet : (fromRows A B).det ≠ 0) :
    ∃ scalar : K, ∀ e : Equiv.Perm (ι ⊕ κ),
      (A.submatrix id (e ∘ Sum.inl)).det =
      ((↑(Equiv.Perm.sign e) : ℤ):K)*scalar*(B.submatrix id (e ∘ Sum.inr)).det := by
  refine ⟨(A*A.transpose).det/(fromRows A B).det,?_⟩
  intro e
  let E : Matrix κ (ι ⊕ κ) K := complementarySelector e
  have hE : E * B.transpose = (B.submatrix id (e ∘ Sum.inr)).transpose := by
    ext i j
    simp [E, complementarySelector, Matrix.mul_apply, Matrix.submatrix_apply, ite_mul]
  have hblocks : (fromRows A E).submatrix id e =
      fromBlocks (A.submatrix id (e ∘ Sum.inl)) (A.submatrix id (e ∘ Sum.inr))
        0 (1 : Matrix κ κ K) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · simp [E, complementarySelector, Matrix.submatrix_apply]
    · simp [E, complementarySelector, Matrix.submatrix_apply, Matrix.one_apply, eq_comm]
  have hr : (fromRows A E).det =
      ((A*A.transpose).det/(fromRows A B).det)*(B.submatrix id (e ∘ Sum.inr)).det := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hdet).2
    rw [stacked_orthogonal_determinants A B E hAB,hE,det_transpose]
  calc
    _ = ((fromRows A E).submatrix id e).det := by
      rw [hblocks,det_fromBlocks_zero₂₁,det_one,mul_one]
    _ = ((↑(Equiv.Perm.sign e) : ℤ):K)*(fromRows A E).det := det_permute' e _
    _ = _ := by rw [hr]; ring

private theorem gram_det_ne_zero {ι ν K : Type*}
    [Fintype ι] [Fintype ν] [DecidableEq ι]
    [fieldK : Field K] [orderK : LinearOrder K] [strictK : IsStrictOrderedRing K]
    (A : Matrix ι ν K) (hA : Function.Injective A.vecMul) :
    (A*A.transpose).det ≠ 0 := by
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.vecMul_injective_iff_isUnit]
  intro x y hxy
  have hxy' : x ᵥ* (A*A.transpose) = y ᵥ* (A*A.transpose) := hxy
  let w := x-y
  have hw : w ᵥ* (A*A.transpose)=0 := by
    dsimp [w]
    rw [sub_vecMul,hxy',sub_self]
  have hdot : (w ᵥ* A) ⬝ᵥ (w ᵥ* A) = 0 := by
    calc
      _ = (w ᵥ* A) ⬝ᵥ (A.transpose *ᵥ w) := by rw [mulVec_transpose]
      _ = ((w ᵥ* A) ᵥ* A.transpose) ⬝ᵥ w := dotProduct_mulVec (w ᵥ* A) A.transpose w
      _ = 0 := by rw [vecMul_vecMul,hw,zero_dotProduct]
  have hwA : w ᵥ* A = 0 :=
    funext fun i => (Finset.sum_mul_self_eq_zero_iff _ _).mp hdot i (Finset.mem_univ _)
  have hw0 : w=0 := hA (hwA.trans (zero_vecMul A).symm)
  exact sub_eq_zero.mp hw0

/-- Row independence and orthogonality over an ordered field suffice for
the common scalar across all signed complementary minors. -/
theorem complementary_minor_scalar_of_row_independent {ι κ K : Type*}
    [finLeft : Fintype ι] [finRight : Fintype κ] [decLeft : DecidableEq ι] [decRight : DecidableEq κ]
    [fieldK : Field K] [orderK : LinearOrder K] [strictK : IsStrictOrderedRing K]
    (A : Matrix ι (ι ⊕ κ) K) (B : Matrix κ (ι ⊕ κ) K)
    (hAB : A * B.transpose = 0)
    (hA : Function.Injective A.vecMul) (hB : Function.Injective B.vecMul) :
    ∃ scalar : K, ∀ e : Equiv.Perm (ι ⊕ κ),
      (A.submatrix id (e ∘ Sum.inl)).det =
      ((↑(Equiv.Perm.sign e) : ℤ):K)*scalar*(B.submatrix id (e ∘ Sum.inr)).det := by
  apply complementary_minor_scalar A B hAB
  intro hz
  have he := stacked_orthogonal_determinants A B B hAB
  rw [hz,zero_mul] at he
  exact (mul_ne_zero (gram_det_ne_zero A hA) (gram_det_ne_zero B hB)) he.symm

end E365M1
