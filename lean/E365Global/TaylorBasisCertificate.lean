import E365Global.TaylorBasisData
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Matrix.Mul

namespace E365Global

def rectIndex₀ (c : ℕ) {n : ℕ} (i : Fin n) : ℕ := i.val/(c+1)
def rectIndex₁ (c : ℕ) {n : ℕ} (i : Fin n) : ℕ := i.val%(c+1)

def integerJetEntry (i j p q : ℕ) : ℤ :=
  ((j.choose q)*(2*i+3*(j-q)).choose p : ℕ)

def integerJetMatrix (a c : ℕ) :
    Matrix (Fin (c+1) × Fin (2*a+3*c+1)) (Fin ((a+1)*(c+1))) ℤ :=
  Matrix.of (fun e j => integerJetEntry (rectIndex₀ c j) (rectIndex₁ c j) e.2.val e.1.val)

def meshLower (e : Fin c × Fin a) : ℕ := e.2.val + 7*e.1.val
def meshUpper (e : Fin c × Fin a) : ℕ := 3*e.2.val + 16*e.1.val

def diagonalCheck {n a c : ℕ}
    (J : Matrix (Fin c × Fin a) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ)
    (basis : Fin n → Fin c × Fin a) (d : Fin n → ℤ) : Prop :=
  ∀ i j, (J.submatrix basis id * T) i j = Matrix.diagonal d i j

def supportCheck {n a c : ℕ}
    (J : Matrix (Fin c × Fin a) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ)
    (basis : Fin n → Fin c × Fin a) : Prop :=
  ∀ e i, (meshLower e < meshLower (basis i) ∨ meshUpper e < meshUpper (basis i)) → (J*T) e i = 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem basis54_diagonal : diagonalCheck (integerJetMatrix 5 4) transform54 basis54 scale54 := by
  have h : ∀ k : Fin 30 × Fin 30,
      ((integerJetMatrix 5 4).submatrix basis54 id * transform54) k.1 k.2 =
        Matrix.diagonal scale54 k.1 k.2 := by
    decide +kernel
  exact fun i j => h (i,j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem basis54_support : supportCheck (integerJetMatrix 5 4) transform54 basis54 := by
  unfold supportCheck
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem basis63_diagonal : diagonalCheck (integerJetMatrix 6 3) transform63 basis63 scale63 := by
  have h : ∀ k : Fin 28 × Fin 28,
      ((integerJetMatrix 6 3).submatrix basis63 id * transform63) k.1 k.2 =
        Matrix.diagonal scale63 k.1 k.2 := by
    decide +kernel
  exact fun i j => h (i,j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem basis63_support : supportCheck (integerJetMatrix 6 3) transform63 basis63 := by
  unfold supportCheck
  decide +kernel

end E365Global
