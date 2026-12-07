import E365Global.CuspRigidity
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Matrix.Mul

/-! Vanishing of the scaled shifts at the original rational source points,
with one shared set of rows and an explicit finite coefficient rectangle. -/
namespace E365Global

universe uRow uShift
open Polynomial P0365Subquarter
noncomputable section

def sourceChart (x : Fin 2 → ℚ) (R Δ y h : ℝ) : Fin 2 → ℝ :=
  let w := Real.sqrt (x 0 : ℝ)
  ![(w-R*y)/(R*Δ), ((x 1 : ℝ)-w^3)/h]

private theorem scaledEquation_value (F : SourcePolynomial) (s z h ξ ζ : ℝ) :
    (scaledEquation s z h F).evalEval ξ ζ =
      polynomialValue F ![(z+s^2*ξ)^2, (z+s^2*ξ)^3+h*ζ] := by
  let left := (evalEvalRingHom ξ ζ).comp (scaledEquation s z h)
  let right := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) ![(z+s^2*ξ)^2, (z+s^2*ξ)^3+h*ζ]
  have he : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [left, right, scaledEquation, evalEvalRingHom]
    · intro i
      fin_cases i <;> simp [left, right, scaledEquation, evalEvalRingHom]
  exact DFunLike.congr_fun he F

theorem normalized_source_shift_zero (F : SourcePolynomial) (D b d u v : ℕ)
    (R Δ y h : ℝ) (hR : 0 < R) (hΔ : 0 < Δ) (hh : h ≠ 0)
    (hF : polynomialValue F (sourcePoint b d u v) = 0) (G : Polynomial (Polynomial ℝ)) :
    let xy := sourceChart (sourcePoint b d u v) R Δ y h
    (G * normalizedEquation F D R Δ y h).evalEval (xy 0) (xy 1) = 0 := by
  let x := sourcePoint b d u v
  let xy := sourceChart x R Δ y h
  let w := Real.sqrt (x 0 : ℝ)
  have hx : 0 ≤ (x 0 : ℝ) := by
    have hq : (0 : ℚ) ≤ x 0 := by change 0 ≤ (b : ℚ)/d; positivity
    exact_mod_cast hq
  have hs : 0 < R*Δ := mul_pos hR hΔ
  have hx' : R*y+(Real.sqrt (R*Δ))^2*xy 0 = w := by
    change R*y+(Real.sqrt (R*Δ))^2*((w-R*y)/(R*Δ)) = w
    rw [Real.sq_sqrt hs.le]
    field_simp [hs.ne'] <;> ring
  have hy' : w^3+h*xy 1 = (x 1 : ℝ) := by
    change w^3+h*(((x 1 : ℝ)-w^3)/h) = _
    field_simp [hh] <;> ring
  have hxy : (![(R*y+(Real.sqrt (R*Δ))^2*xy 0)^2,
      (R*y+(Real.sqrt (R*Δ))^2*xy 0)^3+h*xy 1] : Fin 2 → ℝ) =
        (fun i => (x i : ℝ)) := by
    rw [hx', hy', show w^2 = (x 0 : ℝ) from Real.sq_sqrt hx]
    funext i
    fin_cases i <;> rfl
  have hcomp : (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := Subsingleton.elim _ _
  have he : polynomialValue F (fun i => (x i : ℝ)) = 0 := by
    have hz := congrArg (Rat.castHom ℝ) hF
    change (Rat.castHom ℝ) (F.eval₂ (Int.castRingHom ℚ) x) = _ at hz
    rw [MvPolynomial.hom_eval₂, hcomp, map_zero] at hz
    exact hz
  change (G * normalizedEquation F D R Δ y h).evalEval (xy 0) (xy 1) = 0
  simp only [normalizedEquation, evalEval_mul, scaledEquation_value, hxy, he, mul_zero]

theorem eval_rectangle (P : Polynomial (Polynomial ℝ)) (ξ ζ : ℝ) (a c : ℕ)
    (hc : P.natDegree < c) (ha : ∀ j < c, (P.coeff j).natDegree < a) :
    (∑ e : Fin c × Fin a, (ξ^(e.2 : ℕ)*ζ^(e.1 : ℕ))*(P.coeff e.1).coeff e.2) =
      P.evalEval ξ ζ := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin c, (P.coeff j).eval ξ * ζ^(j : ℕ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [eval_eq_sum_range' (ha j j.isLt), ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = P.evalEval ξ ζ := by
      rw [← eval₂_evalRingHom, eval₂_eq_sum_range' (evalRingHom ξ) hc,
        ← Fin.sum_univ_eq_sum_range] <;> rfl

/-- The evaluation block for the complete finite rectangle of scaled modes.
The outer index is the normal power and the inner index the tangent power.
The same ordered tuple b,d,u,v indexes every column. -/
private theorem occupied_shift_block_proof {ι : Type uRow} {η : Type uShift} (F : SourcePolynomial) (D a c : ℕ)
    (b d u v : ι → ℕ) (R Δ y h : ℝ) (hR : 0 < R) (hΔ : 0 < Δ) (hh : h ≠ 0)
    (hF : ∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0)
    (G : η → Polynomial (Polynomial ℝ))
    (hc : ∀ j, (G j * normalizedEquation F D R Δ y h).natDegree < c)
    (ha : ∀ j k, k < c → ((G j * normalizedEquation F D R Δ y h).coeff k).natDegree < a) :
    let xy := fun i => sourceChart (sourcePoint (b i) (d i) (u i) (v i)) R Δ y h
    let E : Matrix ι (Fin c × Fin a) ℂ := Matrix.of fun i e =>
      Complex.ofRealHom ((xy i 0)^(e.2 : ℕ)*(xy i 1)^(e.1 : ℕ))
    let S : Matrix (Fin c × Fin a) η ℂ := Matrix.of fun e j =>
      Complex.ofRealHom (((G j * normalizedEquation F D R Δ y h).coeff e.1).coeff e.2)
    E*S = 0 := by
  classical
  intro xy E S
  ext i j
  have h0 := (eval_rectangle (G j * normalizedEquation F D R Δ y h) (xy i 0) (xy i 1)
    a c (hc j) (ha j)).trans (normalized_source_shift_zero F D (b i) (d i) (u i) (v i)
      R Δ y h hR hΔ hh (hF i) (G j))
  change (∑ k : Fin c × Fin a,
    Complex.ofRealHom ((xy i 0)^(k.2 : ℕ)*(xy i 1)^(k.1 : ℕ)) *
    Complex.ofRealHom (((G j * normalizedEquation F D R Δ y h).coeff k.1).coeff k.2)) = 0
  simpa only [map_sum, map_mul, map_zero] using congrArg Complex.ofRealHom h0

/-- The full evaluation identity for arbitrary row and shift index types. -/
theorem occupied_shift_block : type_of% (@occupied_shift_block_proof.{uRow,uShift}) :=
  @occupied_shift_block_proof.{uRow,uShift}

end
end E365Global
