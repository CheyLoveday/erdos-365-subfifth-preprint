import E365M1.IntegralAmbientMinors
import E365M1.ShiftMinors

/-! Specialize ambient shift primitivity to the original assigned polynomial. -/
namespace E365M1

open Matrix MvPolynomial P0365Subquarter

/-- The integral coefficients of every monomial shift in the same fixed
list of ambient columns. -/
noncomputable def ambientShiftRows {κ ν : Type*} (F : SourcePolynomial)
    (shifts : κ → Fin 2 →₀ ℕ) (columnExponent : ν → Fin 2 →₀ ℕ) : Matrix κ ν ℤ :=
  fun i j => (monomial (shifts i) 1 * F).coeff (columnExponent j)

/-- The translated leading-monomial minors of a primitive assigned curve
are actual complementary minors of its ambient shift matrix. -/
theorem original_ambient_shift_multiplier {ι κ : Type*}
    [finLeft : Fintype ι] [finRight : Fintype κ] [decLeft : DecidableEq ι]
    [ordRight : LinearOrder κ]
    (F : SourcePolynomial) (hF : coarseIntegralPrimitive F)
    (shifts : κ → Fin 2 →₀ ℕ) (B : ℕ)
    (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (columnExponent : (ι ⊕ κ) → Fin 2 →₀ ℕ)
    (htranslate : ∀ t ∈ F.support, ∀ i, ∃ j, columnExponent j = shifts i + t)
    (A : Matrix ι (ι ⊕ κ) ℤ) (d : ℤ)
    (hAB : A.map (Int.castRingHom ℚ) *
      ((ambientShiftRows F shifts columnExponent).map (Int.castRingHom ℚ)).transpose = 0)
    (hdiv : ∀ e : Equiv.Perm (ι ⊕ κ), d ∣ (A.submatrix id (e ∘ Sum.inl)).det)
    (hfull : ∃ cols : ι → ι ⊕ κ, Function.Injective cols ∧ (A.submatrix id cols).det ≠ 0) :
    ∃ l : ℤ, l ≠ 0 ∧ d ∣ l ∧ ∀ e : Equiv.Perm (ι ⊕ κ),
      (A.submatrix id (e ∘ Sum.inl)).det =
        (↑(Equiv.Perm.sign e) : ℤ) * l *
          ((ambientShiftRows F shifts columnExponent).submatrix id (e ∘ Sum.inr)).det := by
  have hex (t : F.support) (i : κ) : ∃ j, columnExponent j = shifts i + t.val :=
    htranslate t.val t.property i
  choose select hselect using hex
  have hinjective (t : F.support) : Function.Injective (select t) := by
    intro i j hij
    have hs : shifts i + t.val = shifts j + t.val := by
      simpa only [hselect] using congrArg columnExponent hij
    have hshift := add_right_cancel hs
    exact horder.injective (congrArg (fun e : Fin 2 →₀ ℕ => e 0 + B * e 1) hshift)
  have hmatrix (t : F.support) :
      (ambientShiftRows F shifts columnExponent).submatrix id (select t) =
        shiftMinor F shifts t.val := by
    ext i j
    change (monomial (shifts i) 1 * F).coeff (columnExponent (select t j)) =
      (monomial (shifts i) 1 * F).coeff (shifts j + t.val)
    rw [hselect]
  apply integral_ambient_complementary_minor_multiplier A
    (ambientShiftRows F shifts columnExponent) select d hinjective hAB _ hdiv hfull
  intro p hp
  obtain ⟨t, ht, hnotDiv⟩ := primitive_shift_minor_avoids_prime F hF shifts B horder p hp
  refine ⟨⟨t, ht⟩, ?_⟩
  rw [hmatrix]
  exact hnotDiv

end E365M1
