import E365Global.ReciprocalFactor
import E365M1.ActualCenteredAmbientHeight
import Mathlib.Logic.Equiv.Fin.Basic

/-! Enumerate the integral monomial shifts and the full ambient rectangle
used by the centered modular comparison. This order is independent of the
real-weight selection used for the archimedean bound. -/
namespace E365Global

open P0365Subquarter
noncomputable section

abbrev IntegralShiftIndex (a c : ℕ) := Fin ((c+1)*(a+1))

structure AmbientRankLayout (n a c r q : ℕ) where
  shift : IntegralShiftIndex a c → Fin 2 →₀ ℕ
  horder : StrictMono (fun i => shift i 0+(a+1)*shift i 1)
  shiftLayout : E365M1.CenteredRectangleEnumeration (IntegralShiftIndex a c) a c shift
  covers : ∀ t : Fin 2 →₀ ℕ, t 0 ≤ a → t 1 ≤ c → ∃ i, shift i = t
  col : (Fin n ⊕ IntegralShiftIndex a c) → Fin 2 →₀ ℕ
  columnLayout : E365M1.CenteredRectangleEnumeration (Fin n ⊕ IntegralShiftIndex a c) (a+r) (c+q) col
  columnInjective : Function.Injective col
  select : E365M1.ShapeIndex r q → IntegralShiftIndex a c → Fin n ⊕ IntegralShiftIndex a c
  translated : ∀ t i, col (select t i) = shift i + E365M1.shapeExponent t

theorem ambient_rank_layout (n a c r q : ℕ)
    (hcount : n+(c+1)*(a+1) = (a+r+1)*(c+q+1)) :
    Nonempty (AmbientRankLayout n a c r q) := by
  classical
  let S : IntegralShiftIndex a c ≃ E365M1.ShapeIndex a c :=
    finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  let A : (Fin n ⊕ IntegralShiftIndex a c) ≃ E365M1.ShapeIndex (a+r) (c+q) :=
    Fintype.equivOfCardEq (by simpa [E365M1.ShapeIndex,IntegralShiftIndex] using hcount)
  let shift := fun i => E365M1.shapeExponent (S i)
  let col := fun i => E365M1.shapeExponent (A i)
  have hs₁ (j : IntegralShiftIndex a c) : shift j 0 = (S j).1.val := by simp [shift,E365M1.shapeExponent]
  have hs₂ (j : IntegralShiftIndex a c) : shift j 1 = (S j).2.val := by simp [shift,E365M1.shapeExponent]
  have hc₁ (j : Fin n ⊕ IntegralShiftIndex a c) : col j 0 = (A j).1.val := by simp [col,E365M1.shapeExponent]
  have hc₂ (j : Fin n ⊕ IntegralShiftIndex a c) : col j 1 = (A j).2.val := by simp [col,E365M1.shapeExponent]
  have hcode (j : IntegralShiftIndex a c) : shift j 0+(a+1)*shift j 1 = j.val := by
    rw [hs₁,hs₂]
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  let translate (t : E365M1.ShapeIndex r q) (i : IntegralShiftIndex a c) : E365M1.ShapeIndex (a+r) (c+q) :=
    (⟨(S i).1.val+t.1.val, by have := (S i).1.isLt; have := t.1.isLt; omega⟩,
     ⟨(S i).2.val+t.2.val, by have := (S i).2.isLt; have := t.2.isLt; omega⟩)
  refine ⟨{
    shift := shift
    horder := fun i j h => by
      change shift i 0 + (a+1)*shift i 1 < shift j 0 + (a+1)*shift j 1
      rw [hcode i,hcode j]
      exact Fin.lt_def.mp h
    shiftLayout := ⟨S, hs₁, hs₂⟩
    covers := ?_
    col := col
    columnLayout := ⟨A, hc₁, hc₂⟩
    columnInjective := (shapeExponent_injective _ _).comp A.injective
    select := fun t i => A.symm (translate t i)
    translated := ?_
  }⟩
  · intro t ht₀ ht₁
    obtain ⟨k,hk⟩ := shapeExponent_exists a c t ht₀ ht₁
    exact ⟨S.symm k, by simp [shift,hk]⟩
  · intro t i
    simp only [col,Equiv.apply_symm_apply,shift]
    ext j
    fin_cases j <;> simp [translate,E365M1.shapeExponent]

end
end E365Global
