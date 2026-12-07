import E365Global.OriginalComparison
import Mathlib.Algebra.Polynomial.Reverse

/-! Reflect the full rectangular factor for real evaluation. The original
integer coefficients and modular reduction stay attached to the original
ordered tuple. -/
namespace E365Global
open P0365Subquarter
noncomputable section

theorem shapeExponent_exists (r q : ℕ) (e : Fin 2 →₀ ℕ) (hr : e 0 ≤ r) (hq : e 1 ≤ q) :
    ∃ k : E365M1.ShapeIndex r q, E365M1.shapeExponent k = e := by
  let k : E365M1.ShapeIndex r q := (⟨e 0, by omega⟩, ⟨e 1, by omega⟩)
  refine ⟨k, ?_⟩
  ext i
  fin_cases i <;> simp [k, E365M1.shapeExponent]

theorem factor_rectangle_sum (F : SourcePolynomial) (r q : ℕ)
    (h : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) :
    (∑ k : E365M1.ShapeIndex r q, MvPolynomial.monomial (E365M1.shapeExponent k)
      (F.coeff (E365M1.shapeExponent k))) = F := by
  classical
  ext e
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases he : ∃ k : E365M1.ShapeIndex r q, E365M1.shapeExponent k = e
  · obtain ⟨k, rfl⟩ := he
    simp [(shapeExponent_injective r q).eq_iff]
  · have hz : F.coeff e = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      obtain ⟨hr,hq⟩ := h e hmem
      exact he (shapeExponent_exists r q e hr hq)
    have hne (k : E365M1.ShapeIndex r q) : E365M1.shapeExponent k ≠ e :=
      fun h' => he ⟨k,h'⟩
    simp [hz, hne, Ne.symm (hne _)]

theorem reflected_support (F : SourcePolynomial) (r q : ℕ) :
    ∀ e ∈ (reflectedFactor r q F).support, e 0 ≤ r ∧ e 1 ≤ q := by
  classical
  intro e he
  by_contra h
  have hn (k : E365M1.ShapeIndex r q) : e ≠ E365M1.shapeExponent k := by
    intro he'
    apply h
    have hr := k.1.isLt
    have hq := k.2.isLt
    rw [he']
    simp only [E365M1.shapeExponent, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero]
    omega
  apply MvPolynomial.mem_support_iff.mp he
  simp only [reflectedFactor, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  exact Finset.sum_eq_zero (fun k _ => if_neg (Ne.symm (hn k)))

private theorem reflection_invol (r q : ℕ) (k : E365M1.ShapeIndex r q) :
    coefficientReflection r q (coefficientReflection r q k) = k := by
  ext <;> simp [coefficientReflection]

private theorem reversed_rectangle_sum (F : SourcePolynomial) (r q : ℕ) :
    reflectedFactor r q F =
      ∑ k : E365M1.ShapeIndex r q, MvPolynomial.monomial
        (E365M1.shapeExponent (coefficientReflection r q k)) (F.coeff (E365M1.shapeExponent k)) := by
  unfold reflectedFactor
  let g : E365M1.ShapeIndex r q → SourcePolynomial := fun k =>
    MvPolynomial.monomial (E365M1.shapeExponent k)
      (F.coeff (E365M1.shapeExponent (coefficientReflection r q k)))
  change (∑ k, g k) = _
  rw [← Equiv.sum_comp (coefficientReflection r q) g]
  simp only [g, reflection_invol]

private theorem reflected_power (x : ℚ) (hx : x ≠ 0) (r i : ℕ) (hi : i ≤ r) :
    x^r * x⁻¹^(r-i) = x^i := by
  have he : x^r = x^i*x^(r-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [he, inv_pow]
  field_simp

/-- Homogeneous reciprocal evaluation at the original rational coordinates. -/
theorem reflected_factor_value (F : SourcePolynomial) (r q : ℕ)
    (h : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (s t : ℚ) (hs : s ≠ 0) (ht : t ≠ 0) :
    s^r*t^q*polynomialValue (reflectedFactor r q F) ![s⁻¹,t⁻¹] = polynomialValue F ![s,t] := by
  change s^r*t^q*MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![s⁻¹,t⁻¹]
    (reflectedFactor r q F) = MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![s,t] F
  rw [reversed_rectangle_sum]
  conv_rhs => rw [← factor_rectangle_sum F r q h]
  simp only [map_sum, MvPolynomial.eval₂Hom_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [(E365M1.shapeExponent (coefficientReflection r q k)).prod_fintype _ (fun _ => pow_zero _),
    (E365M1.shapeExponent k).prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
  have hra : k.1.val ≤ r := by have := k.1.isLt; omega
  have hqa : k.2.val ≤ q := by have := k.2.isLt; omega
  have hrev₁ : ((coefficientReflection r q k).1 : ℕ) = r-k.1.val := by
    change r+1-(k.1.val+1) = _
    omega
  have hrev₂ : ((coefficientReflection r q k).2 : ℕ) = q-k.2.val := by
    change q+1-(k.2.val+1) = _
    omega
  simp only [E365M1.shapeExponent, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hrev₁, hrev₂]
  calc
    _ = (Int.castRingHom ℚ) (F.coeff (Finsupp.single 0 k.1.val + Finsupp.single 1 k.2.val)) *
        ((s^r*s⁻¹^(r-k.1.val))*(t^q*t⁻¹^(q-k.2.val))) := by ring
    _ = _ := by rw [reflected_power s hs r _ hra, reflected_power t ht q _ hqa]

/-- Correct even when the direct cusp polynomial has dropped degree. -/
theorem reflected_cusp (F : SourcePolynomial) (r q : ℕ)
    (h : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) :
    cuspRestriction (reflectedFactor r q F) = (cuspRestriction F).reflect (2*r+3*q) := by
  rw [reversed_rectangle_sum]
  conv_rhs => rw [← factor_rectangle_sum F r q h]
  simp only [map_sum]
  ext i
  simp only [Polynomial.coeff_reflect, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k _
  let e := E365M1.shapeExponent k
  let f := E365M1.shapeExponent (coefficientReflection r q k)
  have hw : Polynomial.revAt (2*r+3*q) (2*e 0+3*e 1) = 2*f 0+3*f 1 := by
    have hr := k.1.isLt
    have hq := k.2.isLt
    have hrev₁ : ((coefficientReflection r q k).1 : ℕ) = r-k.1.val := by
      change r+1-(k.1.val+1) = _
      omega
    have hrev₂ : ((coefficientReflection r q k).2 : ℕ) = q-k.2.val := by
      change q+1-(k.2.val+1) = _
      omega
    simp only [e, f, E365M1.shapeExponent, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero, hrev₁, hrev₂]
    rw [Polynomial.revAt_le (by omega)]
    omega
  rw [restrict_monomial, restrict_monomial, ← Polynomial.coeff_reflect]
  change (Polynomial.monomial (2*f 0+3*f 1) (F.coeff e)).coeff i =
    ((Polynomial.monomial (2*e 0+3*e 1) (F.coeff e)).reflect (2*r+3*q)).coeff i
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.reflect_C_mul_X_pow, hw]

theorem reflected_source_zero (F : SourcePolynomial) (r q b d u v : ℕ)
    (h : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
    (hb : 0 < b) (hd : 0 < d) (hu : 0 < u) (hv : 0 < v)
    (hzero : polynomialValue F (sourcePoint b d u v) = 0) :
    polynomialValue (reflectedFactor r q F) (sourcePoint d b v u) = 0 := by
  let s : ℚ := (b : ℚ)/d
  let t : ℚ := (v : ℚ)/u
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have h1 : s⁻¹ = (d : ℚ)/b := by simp [s]
  have h2 : t⁻¹ = (u : ℚ)/v := by simp [t]
  have hv := reflected_factor_value F r q h s t hs.ne' ht.ne'
  rw [h1,h2] at hv
  change s^r*t^q*polynomialValue (reflectedFactor r q F) (sourcePoint d b v u) =
    polynomialValue F (sourcePoint b d u v) at hv
  rw [hzero] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

end
end E365Global
