import E365Global.OccupiedEvaluation
import E365Global.AugmentedExterior

/-! The diagonal weights on the coefficient rectangle are exactly the two
substitutions in the source polynomial used by the bordered determinant. -/
namespace E365Global

universe uRow uShift
open Polynomial P0365Subquarter
noncomputable section

def chartDilation (t n : ℝ) : Polynomial (Polynomial ℝ) →+* Polynomial (Polynomial ℝ) :=
  (compRingHom (C (C n)*X)).comp (mapRingHom (compRingHom (C t*X)))

theorem dilation_C (t n : ℝ) (p : Polynomial ℝ) :
    chartDilation t n (C p) = C (p.comp (C t*X)) := by simp [chartDilation]

theorem dilation_X (t n : ℝ) :
    chartDilation t n X = C (C n)*X := by simp [chartDilation]

theorem dilation_coeff (t n : ℝ) (P : Polynomial (Polynomial ℝ)) (i j : ℕ) :
    ((chartDilation t n P).coeff j).coeff i = t^i*n^j*(P.coeff j).coeff i := by
  change (((P.map (compRingHom (C t*X))).comp (C (C n)*X)).coeff j).coeff i = _
  rw [comp_C_mul_X_coeff, coeff_map, ← C_pow, coeff_mul_C]
  change ((P.coeff j).comp (C t*X)).coeff i * n^j = _
  rw [comp_C_mul_X_coeff]
  ring

theorem dilation_normalized (F : SourcePolynomial) (D : ℕ) (R t y h n : ℝ)
    (hR : 0 < R) (ht : 0 < t) :
    chartDilation t n (normalizedEquation F D R 1 y h) = normalizedEquation F D R t y (h*n) := by
  let w : Polynomial ℝ := C (R*y)+C ((Real.sqrt (R*1))^2)*X
  let w' : Polynomial ℝ := C (R*y)+C ((Real.sqrt (R*t))^2)*X
  have hw : w.comp (C t*X) = w' := by
    simp [w, w', Real.sq_sqrt hR.le, Real.sq_sqrt (mul_nonneg hR.le ht.le), mul_assoc]
  have he : (chartDilation t n).comp (scaledEquation (Real.sqrt (R*1)) (R*y) h) =
      scaledEquation (Real.sqrt (R*t)) (R*y) (h*n) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [scaledEquation, dilation_C]
    · intro i
      fin_cases i <;> simp only [RingHom.comp_apply, scaledEquation, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · change chartDilation t n (C (w^2)) = C (w'^2)
        rw [dilation_C, pow_comp, hw]
      · change chartDilation t n (C (w^3) + C (C h)*X) = C (w'^3) + C (C (h*n))*X
        rw [map_add, map_mul, dilation_C, dilation_C, dilation_X, pow_comp, hw, C_comp]
        simp [mul_assoc]
  have hf := DFunLike.congr_fun he F
  change chartDilation t n (scaledEquation (Real.sqrt (R*1)) (R*y) h F) = _ at hf
  simp only [normalizedEquation, map_mul, dilation_C, C_comp, hf]

def rectangleCoefficients {η : Type*} (a c : ℕ) (P : η → Polynomial (Polynomial ℝ)) :
    Matrix (Fin c × Fin a) η ℂ :=
  Matrix.of fun e j => Complex.ofRealHom (((P j).coeff e.1).coeff e.2)

private theorem modeFactor (X m : ℝ) (hX : 0 < X) (i j : ℕ) :
    (X^(-m))^i*(X⁻¹)^j = X^(-((i : ℝ)*m+j)) := by
  rw [← Real.rpow_neg_one X, ← Real.rpow_mul_natCast hX.le, ← Real.rpow_mul_natCast hX.le,
    ← Real.rpow_add hX]
  congr 1
  ring

theorem scaleModes_rectangle {η : Type uShift} (X m : ℝ) (hX : 0 < X) (a c : ℕ)
    (P : η → Polynomial (Polynomial ℝ)) :
    scaleModes X (fun e : Fin c × Fin a => (e.2.val : ℝ)*m+e.1.val) (rectangleCoefficients a c P) =
      rectangleCoefficients a c (fun j => chartDilation (X^(-m)) X⁻¹ (P j)) := by
  ext e j
  change Complex.ofRealHom (X^(-((e.2.val : ℝ)*m+e.1.val))) *
    Complex.ofRealHom (((P j).coeff e.1).coeff e.2) =
    Complex.ofRealHom (((chartDilation (X^(-m)) X⁻¹ (P j)).coeff e.1).coeff e.2)
  rw [dilation_coeff, modeFactor X m hX, map_mul]

/-- The actual vanishing hypothesis of the bordered upper bound, with the
unscaled shifts as input and one diagonal scaling by the weights im+j. -/
private theorem occupied_weighted_shift_block_proof {ι : Type uRow} {η : Type uShift} (F : SourcePolynomial) (D a c : ℕ)
    (b d u v : ι → ℕ) (X m R y : ℝ) (hX : 0 < X) (hR : 0 < R)
    (hF : ∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0)
    (G : η → Polynomial (Polynomial ℝ)) :
    let t := X^(-m)
    let h := R^3*X⁻¹
    let Q := fun j => chartDilation t X⁻¹ (G j) * normalizedEquation F D R t y h
    let xy := fun i => sourceChart (sourcePoint (b i) (d i) (u i) (v i)) R t y h
    let E : Matrix ι (Fin c × Fin a) ℂ := Matrix.of fun i e =>
      Complex.ofRealHom ((xy i 0)^(e.2 : ℕ)*(xy i 1)^(e.1 : ℕ))
    (∀ j, (Q j).natDegree < c) → (∀ j k, k < c → ((Q j).coeff k).natDegree < a) →
      E*scaleModes X (fun e : Fin c × Fin a => (e.2.val : ℝ)*m+e.1.val)
        (rectangleCoefficients a c (fun j => G j * normalizedEquation F D R 1 y (R^3))) = 0 := by
  intro t h Q xy E hc ha
  have ht : 0 < t := Real.rpow_pos_of_pos hX _
  have hh : h ≠ 0 := (mul_pos (pow_pos hR 3) (inv_pos.mpr hX)).ne'
  have hpoly (j : η) : chartDilation t X⁻¹ (G j * normalizedEquation F D R 1 y (R^3)) = Q j := by
    rw [map_mul, dilation_normalized F D R t y (R^3) X⁻¹ hR ht]
  have hm := (scaleModes_rectangle X m hX a c (fun j => G j * normalizedEquation F D R 1 y (R^3))).trans
    (congrArg (rectangleCoefficients a c) (funext hpoly))
  exact (congrArg (fun S => E*S) hm).trans (occupied_shift_block F D a c b d u v R t y h hR ht hh hF
    (fun j => chartDilation t X⁻¹ (G j)) hc ha)


/-- The full evaluation identity for arbitrary row and shift index types. -/
theorem occupied_weighted_shift_block : type_of% (@occupied_weighted_shift_block_proof.{uRow,uShift}) :=
  @occupied_weighted_shift_block_proof.{uRow,uShift}

/-- Both exponents are in the original tangent, normal order. -/
def chartMonomial (e : Fin 2 →₀ ℕ) : Polynomial (Polynomial ℝ) :=
  C ((X : Polynomial ℝ)^(e 0)) * X^(e 1)

def chartCoefficient (P : Polynomial (Polynomial ℝ)) (e : Fin 2 →₀ ℕ) : ℂ :=
  Complex.ofRealHom ((P.coeff (e 1)).coeff (e 0))

theorem chart_shift_coefficient (P : Polynomial (Polynomial ℝ)) (s e : Fin 2 →₀ ℕ) :
    chartCoefficient (chartMonomial s * P) e =
      if s ≤ e then chartCoefficient P (e-s) else 0 := by
  classical
  have hle : s ≤ e ↔ s 0 ≤ e 0 ∧ s 1 ≤ e 1 := by
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0,h1⟩ k
      fin_cases k <;> assumption
  simp only [chartCoefficient, chartMonomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul', hle,
    Finsupp.tsub_apply]
  by_cases h0 : s 0 ≤ e 0 <;> by_cases h1 : s 1 ≤ e 1 <;> simp [h0,h1,coeff_X_pow_mul']

private theorem chart_exp_injective (r q : ℕ) : Function.Injective (@E365M1.shapeExponent r q) := by
  intro a b h
  have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  exact Prod.ext (Fin.ext (by simpa [E365M1.shapeExponent] using h0))
    (Fin.ext (by simpa [E365M1.shapeExponent] using h1))

private theorem packed_chart_coefficient (P : Polynomial (Polynomial ℝ)) (r q : ℕ)
    (hn : P.natDegree ≤ q) (ht : ∀ j, (P.coeff j).natDegree ≤ r) (e : Fin 2 →₀ ℕ) :
    (E365M1.polynomialOfShape (fun k : E365M1.ShapeIndex r q =>
      chartCoefficient P (E365M1.shapeExponent k))).coeff e = chartCoefficient P e := by
  classical
  by_cases h : e 0 ≤ r ∧ e 1 ≤ q
  · let k : E365M1.ShapeIndex r q := (⟨e 0, by omega⟩, ⟨e 1, by omega⟩)
    have hk : E365M1.shapeExponent k = e := by
      ext i
      fin_cases i <;> simp [k, E365M1.shapeExponent]
    rw [← hk]
    simp [E365M1.polynomialOfShape, MvPolynomial.coeff_monomial,
      (chart_exp_injective r q).eq_iff]
  · have hem (k : E365M1.ShapeIndex r q) : E365M1.shapeExponent k ≠ e := by
      rintro rfl
      apply h
      simpa [E365M1.shapeExponent] using
        And.intro (Nat.le_of_lt_succ k.1.isLt) (Nat.le_of_lt_succ k.2.isLt)
    have hz : chartCoefficient P e = 0 := by
      by_cases hj : q < e 1
      · simp [chartCoefficient, coeff_eq_zero_of_natDegree_lt (hn.trans_lt hj)]
      · have hi : (P.coeff (e 1)).natDegree < e 0 := (ht _).trans_lt (by omega)
        simp [chartCoefficient, coeff_eq_zero_of_natDegree_lt hi]
    simp [E365M1.polynomialOfShape, MvPolynomial.coeff_monomial, hem, hz]

theorem dilation_chart_monomial (t n : ℝ) (s : Fin 2 →₀ ℕ) :
    chartDilation t n (chartMonomial s) =
      C (C (t^(s 0)*n^(s 1))) * chartMonomial s := by
  simp only [chartMonomial, map_mul, map_pow, dilation_C, X_comp, mul_pow, dilation_X]
  ring

/-- Select bounded coordinate rows in the actual scaled coefficient matrix.
The determinant pays for every shift individually. P may be the normalized
equation divided by its centered height. The outer constant is uniform in P. -/
theorem chart_shift_minor_lower (r q l : ℕ) (s : Fin l → Fin 2 →₀ ℕ) (B : ℕ)
    (hs : StrictMono (fun k => s k 0+B*s k 1)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (P : Polynomial (Polynomial ℝ)) (X m : ℝ) (_hX : 0 < X)
      (a c : ℕ) (_ha : ∀ k, s k 0+r < a) (_hc : ∀ k, s k 1+q < c),
      let Q := chartDilation (X^(-m)) X⁻¹ P
      let v := fun k : E365M1.ShapeIndex r q => chartCoefficient Q (E365M1.shapeExponent k)
      let w := fun e : Fin c × Fin a => (e.2.val : ℝ)*m+e.1.val
      let S := rectangleCoefficients a c (fun k => chartMonomial (s k)*P)
      Q.natDegree ≤ q → (∀ j, (Q.coeff j).natDegree ≤ r) → v ≠ 0 →
      ∃ L : Matrix (Fin l) (Fin c × Fin a) ℂ, (∀ i j, ‖L i j‖ ≤ 1) ∧
        c₀*‖v‖^l*X^(-(∑ k, ((s k 0 : ℝ)*m+s k 1))) ≤ ‖(L*scaleModes X w S).det‖ := by
  classical
  obtain ⟨c₀, hc₀, hsel⟩ := selected_shift_minor r q l s B hs
  refine ⟨c₀,hc₀,?_⟩
  intro P X m hX a c ha hc Q v w S hQn hQt hv
  let t := fun k : Fin l => X^(-((s k 0 : ℝ)*m+s k 1))
  obtain ⟨j,hj⟩ := hsel v hv t (fun k => Real.rpow_nonneg hX.le _)
  let e := fun k => s k + E365M1.shapeExponent j
  have h0 (k) : e k 0 = s k 0+j.1.val := by simp [e,E365M1.shapeExponent]
  have h1 (k) : e k 1 = s k 1+j.2.val := by simp [e,E365M1.shapeExponent]
  let pick (k : Fin l) : Fin c × Fin a :=
    (⟨e k 1, by rw [h1]; have := hc k; have := j.2.isLt; omega⟩,
     ⟨e k 0, by rw [h0]; have := ha k; have := j.1.isLt; omega⟩)
  let L : Matrix (Fin l) (Fin c × Fin a) ℂ := Matrix.of fun k z => if z = pick k then 1 else 0
  refine ⟨L, fun k z => by by_cases h : z = pick k <;> simp [L,h], ?_⟩
  have hentry (k i : Fin l) :
      (L*scaleModes X w S) k i =
      (t i : ℂ)*E365M1.shiftMinor (E365M1.polynomialOfShape v) s (E365M1.shapeExponent j) i k := by
    have hpick : (L*scaleModes X w S) k i = (scaleModes X w S) (pick k) i := by
      simp [L,Matrix.mul_apply,ite_mul]
    rw [hpick]
    change (scaleModes X _ (rectangleCoefficients a c (fun k => chartMonomial (s k)*P))) (pick k) i = _
    rw [scaleModes_rectangle X m hX]
    change chartCoefficient (chartDilation (X^(-m)) X⁻¹ (chartMonomial (s i)*P)) (e k) = _
    rw [map_mul, dilation_chart_monomial, modeFactor X m hX, mul_assoc]
    have hfac (p : Polynomial (Polynomial ℝ)) (u : ℝ) :
        chartCoefficient (C (C u)*p) (e k) = (u : ℂ)*chartCoefficient p (e k) := by
      simp [chartCoefficient, coeff_C_mul]
    rw [hfac,chart_shift_coefficient]
    change (t i : ℂ) * (if s i ≤ e k then chartCoefficient Q (e k-s i) else 0) =
      (t i : ℂ)*(MvPolynomial.monomial (s i) 1*E365M1.polynomialOfShape v).coeff (e k)
    rw [MvPolynomial.coeff_monomial_mul']
    by_cases he : s i ≤ e k <;> simp [he,v,packed_chart_coefficient Q r q hQn hQt]
  have hmatrix : L*scaleModes X w S =
      (Matrix.of fun i k => (t i : ℂ)*E365M1.shiftMinor (E365M1.polynomialOfShape v) s
        (E365M1.shapeExponent j) i k).transpose := by
    ext k i
    exact hentry k i
  have htprod : ∏ i, t i = X^(-(∑ k, ((s k 0 : ℝ)*m+s k 1))) := by
    simp only [t,← Real.rpow_sum_of_pos hX, Finset.sum_neg_distrib]
  rw [hmatrix, Matrix.det_transpose, ← htprod]
  exact hj

#print axioms chart_shift_minor_lower

end
end E365Global
