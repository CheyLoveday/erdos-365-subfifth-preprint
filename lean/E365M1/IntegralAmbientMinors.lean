import E365M1.AmbientComplementaryMinors
import E365M1.PrimitiveMinors
import Mathlib.Logic.Equiv.Fintype

/-! An integral multiplier for the actual ambient complementary minors. -/
namespace E365M1

open Matrix
open scoped Matrix

private theorem rat_cast_submatrix_det {α β ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix α β ℤ) (rows : ι → α) (cols : ι → β) :
    (((M.submatrix rows cols).det : ℤ) : ℚ) =
      ((M.map (Int.castRingHom ℚ)).submatrix rows cols).det := by
  change (Int.castRingHom ℚ) ((M.submatrix rows cols).det) = _
  rw [RingHom.map_det] <;> rfl

private theorem int_unit_inv_mul_rat (u : ℤˣ) :
    ((↑(u⁻¹) : ℤ) : ℚ) * ((↑u : ℤ) : ℚ) = 1 := by
  have hint : (↑(u⁻¹) : ℤ) * (↑u : ℤ) = 1 := by
    change (↑(u⁻¹ * u) : ℤ) = 1
    simp
  exact_mod_cast hint

private theorem rat_rows_injective_of_integer_minor {α β : Type*}
    [Fintype α] [DecidableEq α] (M : Matrix α β ℤ) (cols : α → β)
    (hdet : (M.submatrix id cols).det ≠ 0) :
    Function.Injective (M.map (Int.castRingHom ℚ)).vecMul := by
  let Q := M.map (Int.castRingHom ℚ)
  have hcast : (Q.submatrix id cols).det ≠ 0 := by
    rw [← rat_cast_submatrix_det M]
    exact_mod_cast hdet
  have hsub : Function.Injective (Q.submatrix id cols).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hcast))
  intro x y hxy
  apply hsub
  funext j
  exact congrFun hxy (cols j)

/-- Ordered column selections certifying primitive shift minors give a single
nonzero integral multiplier for every signed complementary minor. Every
common divisor of the evaluation minors divides that multiplier. -/
theorem integral_ambient_complementary_minor_multiplier {ι κ τ : Type*}
    [finLeft : Fintype ι] [finRight : Fintype κ] [finWitness : Fintype τ]
    [decLeft : DecidableEq ι] [decRight : DecidableEq κ]
    (A : Matrix ι (ι ⊕ κ) ℤ) (B : Matrix κ (ι ⊕ κ) ℤ)
    (select : τ → κ → ι ⊕ κ) (d : ℤ)
    (hselect : ∀ j, Function.Injective (select j))
    (hAB : A.map (Int.castRingHom ℚ) *
      (B.map (Int.castRingHom ℚ)).transpose = 0)
    (hprim : ∀ p : ℕ, p.Prime → ∃ j, ¬(p : ℤ) ∣ (B.submatrix id (select j)).det)
    (hdiv : ∀ e : Equiv.Perm (ι ⊕ κ), d ∣ (A.submatrix id (e ∘ Sum.inl)).det)
    (hfull : ∃ cols : ι → ι ⊕ κ, Function.Injective cols ∧ (A.submatrix id cols).det ≠ 0) :
    ∃ l : ℤ, l ≠ 0 ∧ d ∣ l ∧ ∀ e : Equiv.Perm (ι ⊕ κ),
      (A.submatrix id (e ∘ Sum.inl)).det =
        (↑(Equiv.Perm.sign e) : ℤ) * l * (B.submatrix id (e ∘ Sum.inr)).det := by
  obtain ⟨cols, hcols, hdetA⟩ := hfull
  obtain ⟨witness, hwitness⟩ := hprim 2 Nat.prime_two
  have hdetB : (B.submatrix id (select witness)).det ≠ 0 := by
    intro hzero
    apply hwitness
    rw [hzero]
    exact dvd_zero _
  obtain ⟨scalar, hscalar⟩ := complementary_minor_scalar_of_row_independent
    (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) hAB
    (rat_rows_injective_of_integer_minor A cols hdetA)
    (rat_rows_injective_of_integer_minor B (select witness) hdetB)
  have hperm (j : τ) : ∃ e : Equiv.Perm (ι ⊕ κ), ∀ k, e (Sum.inr k) = select j k :=
    Equiv.Perm.exists_extending_pair Sum.inr (select j) Sum.inr_injective (hselect j)
  choose perm hperm_apply using hperm
  have hperm_cols (j : τ) : (perm j ∘ Sum.inr) = select j := funext (hperm_apply j)
  let v (j : τ) : ℤ :=
    (↑((Equiv.Perm.sign (perm j))⁻¹) : ℤ) * (A.submatrix id (perm j ∘ Sum.inl)).det
  let w (j : τ) : ℤ := (B.submatrix id (select j)).det
  have hproportional (j : τ) : (v j : ℚ) = scalar * (w j : ℚ) := by
    dsimp only [v, w]
    rw [Int.cast_mul, rat_cast_submatrix_det A, rat_cast_submatrix_det B, hscalar (perm j),
      hperm_cols]
    simp only [← mul_assoc, int_unit_inv_mul_rat, one_mul]
  have hdivV (j : τ) : d ∣ v j :=
    dvd_mul_of_dvd_right (hdiv (perm j)) _
  obtain ⟨l, hl, _, hdl⟩ :=
    primitive_minor_multiplier v w scalar d hprim hproportional hdivV
  have hminor (e : Equiv.Perm (ι ⊕ κ)) :
      (A.submatrix id (e ∘ Sum.inl)).det =
        (↑(Equiv.Perm.sign e) : ℤ) * l * (B.submatrix id (e ∘ Sum.inr)).det := by
    have he := hscalar e
    rw [← rat_cast_submatrix_det A, ← rat_cast_submatrix_det B, ← hl] at he
    exact_mod_cast he
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair Sum.inl cols Sum.inl_injective hcols
  have hleft : (e ∘ Sum.inl) = cols := funext he
  refine ⟨l, ?_, hdl, hminor⟩
  intro hl0
  exact hdetA (by simpa only [hleft, hl0, mul_zero, zero_mul] using hminor e)

end E365M1
