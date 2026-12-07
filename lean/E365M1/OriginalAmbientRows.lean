import E365M1.OriginalAmbientShiftMinors
import E365M1.SmoothChart

/-! The original cleared evaluation tuple is orthogonal to its curve's
shift rows. The same integer matrix supplies modular divisibility. -/
namespace E365M1

open Matrix MvPolynomial P0365Subquarter
open scoped Matrix BigOperators
noncomputable section

def clearedAmbientRows {n : ℕ} {ν : Type*} (a c : ℕ)
    (b d u v : Fin n → ℕ) (columnExponent : ν → Fin 2 →₀ ℕ) : Matrix (Fin n) ν ℤ :=
  fun i j => rectangleRow a c (b i) (d i) (u i) (v i)
    (columnExponent j 0) (columnExponent j 1)

private theorem rat_clear_ambient_power (s t a k : ℕ) (ht : 0 < t) (hk : k ≤ a) :
    (s : ℚ)^k * (t : ℚ)^(a-k) = (t : ℚ)^a * ((s : ℚ)/t)^k := by
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have hh : (t : ℚ)^a = (t : ℚ)^k * (t : ℚ)^(a-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hh, div_pow]
  field_simp
  <;> ring

private theorem rat_rectangle_row (a c b d u v i j : ℕ)
    (hd : 0 < d) (hu : 0 < u) (hi : i ≤ a) (hj : j ≤ c) :
    (rectangleRow a c b d u v i j : ℚ) =
      ((d : ℚ)^a * (u : ℚ)^c) * (((b : ℚ)/d)^i * ((v : ℚ)/u)^j) := by
  simp only [rectangleRow, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
  rw [mul_assoc ((b : ℚ)^i * (d : ℚ)^(a-i)), rat_clear_ambient_power b d a i hd hi,
    rat_clear_ambient_power v u c j hu hj]
  ring

/-- Evaluating every shift of the assigned polynomial at a genuine
source proves orthogonality of the original integer row matrices over ℚ. -/
theorem original_cleared_rows_orthogonal {n : ℕ} {κ ν : Type*}
    [finColumn : Fintype ν]
    (F : SourcePolynomial) (shifts : κ → Fin 2 →₀ ℕ) (a c : ℕ)
    (columnExponent : ν → Fin 2 →₀ ℕ)
    (hcolumn : Function.Injective columnExponent)
    (ha : ∀ j, columnExponent j 0 ≤ a) (hc : ∀ j, columnExponent j 1 ≤ c)
    (htranslate : ∀ t ∈ F.support, ∀ s, ∃ j, columnExponent j = shifts s + t)
    (b d u v : Fin n → ℕ) (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i)
    (hroot : ∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) :
    (clearedAmbientRows a c b d u v columnExponent).map (Int.castRingHom ℚ) *
      ((ambientShiftRows F shifts columnExponent).map (Int.castRingHom ℚ)).transpose = 0 := by
  classical
  ext i s
  let G : SourcePolynomial := monomial (shifts s) 1 * F
  let z := sourcePoint (b i) (d i) (u i) (v i)
  let denom : ℚ := (d i : ℚ)^a * (u i : ℚ)^c
  let φ (e : Fin 2 →₀ ℕ) : ℚ := (G.coeff e : ℚ) * (z 0 ^ e 0 * z 1 ^ e 1)
  change (∑ j : ν,
      (rectangleRow a c (b i) (d i) (u i) (v i) (columnExponent j 0)
        (columnExponent j 1) : ℚ) * (G.coeff (columnExponent j) : ℚ)) = 0
  have hG : G.support ⊆ Finset.univ.image columnExponent := by
    intro e he
    have hcoeff := MvPolynomial.mem_support_iff.mp he
    dsimp only [G] at hcoeff
    rw [MvPolynomial.coeff_monomial_mul'] at hcoeff
    split_ifs at hcoeff with hle
    · have ht : e - shifts s ∈ F.support :=
        MvPolynomial.mem_support_iff.mpr (by simpa only [one_mul] using hcoeff)
      obtain ⟨j, hjs⟩ := htranslate _ ht s
      apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [hjs, add_comm, tsub_add_cancel_of_le hle]
    · exact (hcoeff rfl).elim
  have hsum : (∑ j : ν, φ (columnExponent j)) = ∑ e ∈ G.support, φ e := by
    calc
      _ = ∑ e ∈ Finset.univ.image columnExponent, φ e :=
        (Finset.sum_image hcolumn.injOn).symm
      _ = _ := by
        symm
        apply Finset.sum_subset hG
        intro e _ he
        simp only [φ, MvPolynomial.notMem_support_iff.mp he, Int.cast_zero, zero_mul]
  have hrootG : polynomialValue G z = 0 := by
    simp only [G, polynomialValue, MvPolynomial.eval₂_mul]
    have hz : F.eval₂ (Int.castRingHom ℚ) z = 0 := hroot i
    rw [hz, mul_zero]
  calc
    _ = ∑ j, denom * φ (columnExponent j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [rat_rectangle_row _ _ _ _ _ _ _ _ (hd i) (hu i) (ha j) (hc j)]
      simp only [φ, denom, z, sourcePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    _ = denom * polynomialValue G z := by
      rw [← Finset.mul_sum, hsum]
      simp only [φ, polynomialValue, MvPolynomial.eval₂_eq', Fin.prod_univ_two, Int.coe_castRingHom]
    _ = 0 := by rw [hrootG, mul_zero]

/-- A signed family of complementary minors of the same original smooth class. -/
def OriginalAmbientMultiplier {n : ℕ} {κ : Type*}
    [finRight : Fintype κ] [ordRight : LinearOrder κ]
    (F : SourcePolynomial) (shifts : κ → Fin 2 →₀ ℕ) (a c p : ℕ)
    (columnExponent : (Fin n ⊕ κ) → Fin 2 →₀ ℕ) (b d u v : Fin n → ℕ) : Prop :=
  ∃ l : ℤ, l ≠ 0 ∧ (p : ℤ)^n.choose 2 ∣ l ∧ ∀ e : Equiv.Perm (Fin n ⊕ κ),
    ((clearedAmbientRows a c b d u v columnExponent).submatrix id (e ∘ Sum.inl)).det =
      (↑(Equiv.Perm.sign e) : ℤ) * l *
        ((ambientShiftRows F shifts columnExponent).submatrix id (e ∘ Sum.inr)).det

/-- A genuine full-rank tuple in one smooth residue class produces the
single nonzero multiplier divisible by the same class's modular power. -/
theorem smooth_original_ambient_minor_multiplier {n : ℕ} {κ : Type*}
    [finRight : Fintype κ] [ordRight : LinearOrder κ]
    (hn : 0 < n) (F : SourcePolynomial) (hprim : coarseIntegralPrimitive F)
    (shifts : κ → Fin 2 →₀ ℕ) (B a c p : ℕ) (hp : p.Prime)
    (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (columnExponent : (Fin n ⊕ κ) → Fin 2 →₀ ℕ)
    (hcolumn : Function.Injective columnExponent)
    (ha : ∀ j, columnExponent j 0 ≤ a) (hc : ∀ j, columnExponent j 1 ≤ c)
    (htranslate : ∀ t ∈ F.support, ∀ s, ∃ j, columnExponent j = shifts s + t)
    (b d u v : Fin n → ℕ) (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i)
    (hroot : ∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0)
    (hg : ∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p)
    (hres : ∀ i j, sourceReduction (b i) (d i) (u i) (v i) p =
      sourceReduction (b j) (d j) (u j) (v j) p)
    (hfull : ∃ cols : Fin n → Fin n ⊕ κ, Function.Injective cols ∧
      ((clearedAmbientRows a c b d u v columnExponent).submatrix id cols).det ≠ 0) :
    OriginalAmbientMultiplier F shifts a c p columnExponent b d u v := by
  refine original_ambient_shift_multiplier F hprim shifts B horder columnExponent htranslate
    (clearedAmbientRows a c b d u v columnExponent) ((p : ℤ)^n.choose 2)
    (original_cleared_rows_orthogonal F shifts a c columnExponent hcolumn ha hc htranslate
      b d u v hd hu hroot) ?_ hfull
  intro e
  exact smooth_rectangle_minor_divisible hn F p a c hp b d u v
    (fun i => columnExponent (e (Sum.inl i)) 0)
    (fun j => columnExponent (e (Sum.inl j)) 1)
    (fun i => ha _) (fun j => hc _) hd hu hroot hg hres

end
end E365M1
