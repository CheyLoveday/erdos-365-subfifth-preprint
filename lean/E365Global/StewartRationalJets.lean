import E365Global.StewartAuxiliary

/-! The denominator bound for a nonzero mixed divided derivative at the two
rational approximants. Both losses in the differentiation orders are retained. -/
namespace E365Global.Stewart
noncomputable section
set_option autoImplicit false

def rectangleJet (m n : ℕ) (P : MvPolynomial (Fin 2) ℤ) (z w : ℂ) (i : ℕ × ℕ) : ℂ :=
  ∑ t : rectangle m n, (P.coeff (exponentPair t.1.val t.2.val):ℂ) *
    ((t.1.val.choose i.1:ℂ)*(t.2.val.choose i.2:ℂ)*z^(t.1.val-i.1)*w^(t.2.val-i.2))

theorem rectangleJet_diagonal (m n : ℕ) (P : MvPolynomial (Fin 2) ℤ) (α : ℂ) (i : ℕ × ℕ) :
    rectangleJet m n P α α i = diagonalJet m n P α i := by
  unfold rectangleJet diagonalJet
  apply Finset.sum_congr rfl
  intro t _
  rw [pow_add]
  ring

private theorem clear_monomial (x y : ℤ) (hy : y ≠ 0) (u N : ℕ) (hu : u ≤ N) :
    ((x:ℂ)/y)^u*(y:ℂ)^N = ((x^u*y^(N-u):ℤ):ℂ) := by
  have hyc : (y:ℂ) ≠ 0 := by exact_mod_cast hy
  have he : (y:ℂ)^N=(y:ℂ)^u*(y:ℂ)^(N-u) := by rw [← pow_add,Nat.add_sub_of_le hu]
  rw [he,div_pow]
  push_cast
  field_simp [hyc]

theorem rational_jet_denominator (m n : ℕ) (P : MvPolynomial (Fin 2) ℤ) (i : ℕ × ℕ)
    (v w : ℤ × ℤ) (hv : 0 < v.2) (hw : 0 < w.2)
    (hne : rectangleJet m n P ((v.1:ℂ)/v.2) ((w.1:ℂ)/w.2) i ≠ 0) :
    1 ≤ ‖rectangleJet m n P ((v.1:ℂ)/v.2) ((w.1:ℂ)/w.2) i‖ *
      (v.2:ℝ)^(m-i.1)*(w.2:ℝ)^(n-i.2) := by
  let num (t : rectangle m n) : ℤ := P.coeff (exponentPair t.1.val t.2.val) *
    ((t.1.val.choose i.1:ℤ)*(t.2.val.choose i.2:ℤ)) *
    (v.1^(t.1.val-i.1)*v.2^((m-i.1)-(t.1.val-i.1))) *
    (w.1^(t.2.val-i.2)*w.2^((n-i.2)-(t.2.val-i.2)))
  let N := ∑ t, num t
  have he : rectangleJet m n P ((v.1:ℂ)/v.2) ((w.1:ℂ)/w.2) i *
      (v.2:ℂ)^(m-i.1)*(w.2:ℂ)^(n-i.2) = (N:ℂ) := by
    unfold rectangleJet N
    rw [Finset.sum_mul,Finset.sum_mul,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro t _
    have h₁ := clear_monomial v.1 v.2 hv.ne' (t.1.val-i.1) (m-i.1) (Nat.sub_le_sub_right (by have h := t.1.isLt; omega) _)
    have h₂ := clear_monomial w.1 w.2 hw.ne' (t.2.val-i.2) (n-i.2) (Nat.sub_le_sub_right (by have h := t.2.isLt; omega) _)
    unfold num
    push_cast
    push_cast at h₁ h₂
    rw [← h₁,← h₂]
    ring
  have hN : N ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    exact mul_ne_zero (mul_ne_zero hne (pow_ne_zero _ (by exact_mod_cast hv.ne'))) (pow_ne_zero _ (by exact_mod_cast hw.ne')) he
  have hbound : 1 ≤ ‖(N:ℂ)‖ := by
    rw [Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hN
  rw [← he,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
    abs_of_pos (by exact_mod_cast hv),abs_of_pos (by exact_mod_cast hw)] at hbound
  exact hbound

end
end E365Global.Stewart
