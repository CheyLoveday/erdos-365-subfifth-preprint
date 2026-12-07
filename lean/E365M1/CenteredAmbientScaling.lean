import E365M1.ClearedRectangle
import E365M1.TopEightSourceData
import Mathlib.Data.Fin.Rev

/-! The ambient column centering with half powers represented by a
positive square root of the original normalization parameter. -/
namespace E365M1
open Polynomial P0365Subquarter
open scoped BigOperators
noncomputable section

def centeredColumn (R : ℂ) (a c i j : ℕ) : ℂ :=
  R ^ (4*(i:ℤ)+6*(j:ℤ)-(2*(a:ℤ)+3*(c:ℤ)))

/-- The ambient diagonal splits along a coefficient and its
translation for any shift inside the complement rectangle. -/
theorem centered_column_product_coordinates (R : ℂ) (hR : R ≠ 0)
    (a c r q i j s t : ℕ) :
    centeredColumn R (a+r) (c+q) (i+s) (j+t) =
      centeredColumn R r q i j * centeredColumn R a c s t := by
  unfold centeredColumn
  rw [←zpow_add₀ hR]
  congr 1
  push_cast
  ring

private theorem zpow_finset_product {ι : Type*} (R : ℂ) (hR : R ≠ 0) (s : Finset ι)
    (f : ι → ℤ) : (∏ x ∈ s, R^(f x)) = R^(∑ x ∈ s,f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ hR]

/-- The whole centered diagonal has determinant one. -/
theorem centered_columns_prod_one (R : ℂ) (hR : R ≠ 0) (a c : ℕ) :
    (∏ k : Fin (a+1) × Fin (c+1), centeredColumn R a c k.1.val k.2.val)=1 := by
  let e : Equiv.Perm (Fin (a+1)×Fin (c+1)) :=
    Equiv.prodCongr Fin.revPerm Fin.revPerm
  let f (k : Fin (a+1)×Fin (c+1)) : ℤ :=
    4*(k.1.val:ℤ)+6*(k.2.val:ℤ)-(2*(a:ℤ)+3*(c:ℤ))
  have he (k : Fin (a+1) × Fin (c+1)) : f (e k) = -(f k) := by
    have h₁ : k.1.rev.val+k.1.val=a := by
      have hk := k.1.isLt
      change a+1-(k.1.val+1)+k.1.val=a
      omega
    have h₂ : k.2.rev.val+k.2.val=c := by
      have hk := k.2.isLt
      change c+1-(k.2.val+1)+k.2.val=c
      omega
    have hh₁ : (k.1.rev.val:ℤ)+(k.1.val:ℤ)=a := by exact_mod_cast h₁
    have hh₂ : (k.2.rev.val:ℤ)+(k.2.val:ℤ)=c := by exact_mod_cast h₂
    change 4*(k.1.rev.val:ℤ)+6*(k.2.rev.val:ℤ)-(2*(a:ℤ)+3*(c:ℤ)) =
      -(4*(k.1.val:ℤ)+6*(k.2.val:ℤ)-(2*(a:ℤ)+3*(c:ℤ)))
    linear_combination 4*hh₁+6*hh₂
  have hf : (∑ k, f k)=0 := by
    have heq : (∑ k, f k) = ∑ k, -(f k) :=
      (Equiv.sum_comp e f).symm.trans (Finset.sum_congr rfl (fun k _ => he k))
    rw [Finset.sum_neg_distrib] at heq
    linarith
  unfold centeredColumn
  change (∏ k, R^(f k))=1
  rw [zpow_finset_product R hR, hf, zpow_zero]

/-- Exact evaluation-minor identity with the centered column diagonal
and its corresponding noncentered factor on the rows. -/
theorem centered_scaled_cleared_minor {n : ℕ} (R : ℂ) (hR : R ≠ 0) (a c : ℕ)
    (b d u v I J : Fin n → ℕ) (hI : ∀ j, I j ≤ a) (hJ : ∀ j, J j ≤ c)
    (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i) :
    (((Matrix.of fun i j => rectangleRow a c (b i) (d i) (u i) (v i) (I j) (J j)).det : ℤ) : ℂ) =
      ((∏ i, (d i : ℂ)^a*(u i : ℂ)^c) * (R^(2*a+3*c))^n) *
        (∏ j, centeredColumn R a c (I j) (J j)) *
        (scaledRectangleMatrix (R^2) b d u v I J).det := by
  rw [scaled_cleared_rectangle_minor (R^2) (pow_ne_zero _ hR) a c b d u v I J hI hJ hd hu]
  have hpow (j : Fin n) : (R^2)^(2*I j+3*J j) =
      R^(2*a+3*c)*centeredColumn R a c (I j) (J j) := by
    rw [←pow_mul]
    unfold centeredColumn
    rw [←zpow_natCast R (2*a+3*c),←zpow_add₀ hR,
      ←zpow_natCast R (2*(2*I j+3*J j))]
    congr 1
    push_cast
    ring
  rw [show (∏ j, (R^2)^(2*I j+3*J j)) =
      (R^(2*a+3*c))^n*(∏ j, centeredColumn R a c (I j) (J j)) from by
    simp only [hpow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]]
  ring

/-- The nonzero coefficient supplying top degree eight gives the
original large-base bound from the centered height of that same factor. -/
theorem top_eight_skew_from_height (c : ℕ → ℕ → ℤ)
    (X ψ K B E : ℝ) (hX : 0 < X) (hB : 0 < B) (hE : 0 < E) (hBE : B*E=X^ψ)
    (h8 : cuspCoefficient c 8 ≠ 0)
    (hHt : |(c 1 2:ℝ)| * (B/E) ≤ X^K) :
    B ≤ X^((ψ+K)/2) := by
  have hc : c 1 2 ≠ 0 := fun he => h8 ((high_cusp_coefficients c).1.trans he)
  have habs : 1 ≤ |(c 1 2:ℝ)| := by
    have hn : 1 ≤ (c 1 2).natAbs := Int.natAbs_pos.mpr hc
    have hh : (1:ℝ) ≤ ((c 1 2).natAbs:ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hh
  have hr : B/E ≤ X^K :=
    (le_mul_of_one_le_left (by positivity) habs).trans hHt
  have hb : B^2 ≤ X^(ψ+K) := by
    calc
      B^2 = (B/E)*(B*E) := by field_simp <;> ring
      _ ≤ X^K*(B*E) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by rw [hBE,mul_comm,←Real.rpow_add hX]
  have he : (X^((ψ+K)/2))^2=X^(ψ+K) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hX.le]
    congr 1
    norm_num
  exact (sq_le_sq₀ hB.le (by positivity)).mp (by rw [he]; exact hb)

end
end E365M1
