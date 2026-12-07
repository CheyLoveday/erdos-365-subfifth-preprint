import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

/-! Construct an actual nonzero bivariate auxiliary polynomial over the integers.
Prescribed mixed divided derivatives vanish at the diagonal algebraic point.
The coefficient estimate is stated for the explicit reduced integer matrix. -/
namespace E365Global.Stewart
open Polynomial
noncomputable section
set_option autoImplicit false
attribute [local instance] Matrix.seminormedAddCommGroup

abbrev rectangle (m n : ℕ) := Fin (m+1) × Fin (n+1)

def exponentPair (k l : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 l

def auxiliaryPolynomial {m n : ℕ} (c : rectangle m n → ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ t, MvPolynomial.monomial (exponentPair t.1.val t.2.val) (c t)

private theorem exponentPair_injective {m n : ℕ} :
    Function.Injective (fun t : rectangle m n => exponentPair t.1.val t.2.val) := by
  intro x y h
  have h0 := congrFun (congrArg DFunLike.coe h) (0:Fin 2)
  have h1 := congrFun (congrArg DFunLike.coe h) (1:Fin 2)
  apply Prod.ext <;> apply Fin.ext
  · simpa [exponentPair] using h0
  · simpa [exponentPair] using h1

theorem auxiliary_coeff {m n : ℕ} (c : rectangle m n → ℤ) (t : rectangle m n) :
    (auxiliaryPolynomial c).coeff (exponentPair t.1.val t.2.val) = c t := by
  classical
  unfold auxiliaryPolynomial
  rw [MvPolynomial.coeff_sum,Finset.sum_eq_single t]
  · simp
  · intro b _ hbt
    simp only [MvPolynomial.coeff_monomial]
    split
    · rename_i h
      exact (hbt (exponentPair_injective h)).elim
    · rfl
  · simp

/-- The normalized mixed derivative at (alpha,alpha) of the individual monomial.
Reduction modulo the minimal polynomial preserves its value at alpha. -/
def jetRemainder (g : Polynomial ℤ) (i : ℕ × ℕ) (k l : ℕ) : Polynomial ℤ :=
  (monomial ((k-i.1)+(l-i.2)) ((k.choose i.1 : ℤ)*(l.choose i.2 : ℤ))) %ₘ g

def jetMatrix (g : Polynomial ℤ) (m n : ℕ) (J : Finset (ℕ × ℕ)) :
    Matrix (↥J × Fin g.natDegree) (rectangle m n) ℤ :=
  fun row t => (jetRemainder g row.1.val t.1.val t.2.val).coeff row.2.val

def auxiliaryHeightBound (g : Polynomial ℤ) (m n : ℕ) (J : Finset (ℕ × ℕ)) : ℝ :=
  let R := Fintype.card (↥J × Fin g.natDegree)
  let N := Fintype.card (rectangle m n)
  ((N:ℝ)*max 1 ‖jetMatrix g m n J‖)^((R:ℝ)/((N:ℝ)-R))

/-- Mixed divided derivative at the diagonal point, for a polynomial on the
specified degree rectangle. The two binomial coefficients retain both orders. -/
def diagonalJet (m n : ℕ) (P : MvPolynomial (Fin 2) ℤ) (α : ℂ) (i : ℕ × ℕ) : ℂ :=
  ∑ t : rectangle m n, (P.coeff (exponentPair t.1.val t.2.val):ℂ) *
    ((t.1.val.choose i.1:ℂ)*(t.2.val.choose i.2:ℂ)*α^((t.1.val-i.1)+(t.2.val-i.2)))

/-- Integer coefficients, nonzero polynomial, explicit coefficient norm and
vanishing mixed derivatives hold simultaneously whenever the integer system
has positive row count less than its column count. -/
theorem exists_jet_auxiliary (α : ℂ) (hα : IsIntegral ℤ α) (m n : ℕ) (J : Finset (ℕ × ℕ))
    (hrows : 0 < J.card*(minpoly ℤ α).natDegree)
    (hspace : J.card*(minpoly ℤ α).natDegree < (m+1)*(n+1)) :
    ∃ c : rectangle m n → ℤ, auxiliaryPolynomial c ≠ 0 ∧
      ‖c‖ ≤ auxiliaryHeightBound (minpoly ℤ α) m n J ∧
      ∀ i ∈ J, diagonalJet m n (auxiliaryPolynomial c) α i=0 := by
  classical
  let g := minpoly ℤ α
  let A := jetMatrix g m n J
  obtain ⟨c,hc,hker,hbound⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by simpa [rectangle,g] using hspace) (by simpa [g] using hrows)
  refine ⟨c,?_,hbound,?_⟩
  · intro hz
    apply hc
    funext t
    have h := auxiliary_coeff c t
    simpa [hz] using h.symm
  · intro i hi
    have heq : (∑ t : rectangle m n, C (c t)*jetRemainder g i t.1.val t.2.val) = 0 := by
      ext k
      rw [finsetSum_coeff,coeff_zero]
      by_cases hk : k < g.natDegree
      · have line := congrFun hker (⟨i,hi⟩,⟨k,hk⟩)
        simp only [coeff_C_mul]
        simpa only [A,jetMatrix,Matrix.mulVec,dotProduct,Pi.zero_apply,mul_comm] using line
      · apply Finset.sum_eq_zero
        intro t _
        have hg : g ≠ 1 := by intro hh; simp [← show g=minpoly ℤ α from rfl,hh] at hrows
        have hlt := Polynomial.natDegree_modByMonic_lt
          (monomial ((t.1.val-i.1)+(t.2.val-i.2)) ((t.1.val.choose i.1:ℤ)*(t.2.val.choose i.2:ℤ)))
          (minpoly.monic hα) hg
        rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (show (jetRemainder g i _ _).natDegree < k from hlt.trans_le (le_of_not_gt hk)),mul_zero]
    have ev := congrArg (Polynomial.aeval α) heq
    simpa only [diagonalJet,auxiliary_coeff, map_sum,map_mul,map_zero,Polynomial.aeval_C,
      jetRemainder,g,minpoly.aeval_modByMonic_minpoly,Polynomial.aeval_monomial,Int.cast_mul,Int.cast_natCast,
      algebraMap_int_eq,Int.coe_castRingHom,Int.cast_natCast] using ev

end
end E365Global.Stewart
