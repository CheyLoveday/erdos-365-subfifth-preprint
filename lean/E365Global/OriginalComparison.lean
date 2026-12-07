import E365Global.ScaledShiftBlock
import E365M1.ActualCenteredAmbientHeight

/-! The bordered upper bound on the same original entries used by the
second paper's centered, prime-divisible integer minors. -/
namespace E365Global

universe uShift uCol
open Polynomial P0365Subquarter
noncomputable section

/-- The original column in the unscaled tangent and normal variables. -/
def originalSection (y : ℝ) (i j : ℕ) : Polynomial (Polynomial ℝ) :=
  (C ((C y + X : Polynomial ℝ)^2))^i *
    (C ((C y + X : Polynomial ℝ)^3) + X)^j

private theorem section_value (y t z ξ ζ : ℝ) (i j : ℕ) :
    (chartDilation t z (originalSection y i j)).evalEval ξ ζ =
      ((y+t*ξ)^2)^i * ((y+t*ξ)^3+z*ζ)^j := by
  simp [originalSection, dilation_C, dilation_X, pow_comp, add_comp,
    evalEval_mul, evalEval_pow, evalEval_add, evalEval_C, evalEval_X, C_comp, X_comp]

def chartRows {ι : Type*} (a c : ℕ) (b d u v : ι → ℕ) (R t y h : ℝ) :
    Matrix ι (Fin c × Fin a) ℂ :=
  let xy := fun k => sourceChart (sourcePoint (b k) (d k) (u k) (v k)) R t y h
  Matrix.of fun k e => Complex.ofRealHom ((xy k 0)^(e.2 : ℕ)*(xy k 1)^(e.1 : ℕ))

/-- Equality of matrices before taking determinants, for every ordered
selection of columns. The radius here is the paper's square root of A. -/
theorem original_section_matrix {n : ℕ} (a c : ℕ) (b d u v I J : Fin n → ℕ)
    (X m R y : ℝ) (hX : 0 < X) (hR : 0 < R) :
    let t := X^(-m)
    let h := R^3*X⁻¹
    let P := fun j => originalSection y (I j) (J j)
    let Q := fun j => chartDilation t X⁻¹ (P j)
    (∀ j, (Q j).natDegree < c) → (∀ j k, k < c → ((Q j).coeff k).natDegree < a) →
      chartRows a c b d u v R t y h *
        scaleModes X (fun e : Fin c × Fin a => (e.2.val : ℝ)*m+e.1.val)
          (rectangleCoefficients a c P) = E365M1.scaledRectangleMatrix (R : ℂ) b d u v I J := by
  intro t h P Q hc ha
  rw [scaleModes_rectangle X m hX]
  ext k j
  let x := sourcePoint (b k) (d k) (u k) (v k)
  let xy := sourceChart x R t y h
  let w := Real.sqrt (x 0 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hX _
  have hx : 0 ≤ (x 0 : ℝ) := by
    have hq : (0 : ℚ) ≤ x 0 := by change 0 ≤ (b k : ℚ)/d k; positivity
    exact_mod_cast hq
  have hfirst : y+t*xy 0 = w/R := by
    change y+t*((w-R*y)/(R*t)) = w/R
    field_simp [hR.ne', ht.ne'] <;> ring
  have hsecond : (w/R)^3+X⁻¹*xy 1 = (x 1 : ℝ)/R^3 := by
    change (w/R)^3+X⁻¹*(((x 1 : ℝ)-w^3)/(R^3*X⁻¹)) = _
    field_simp [hR.ne', hX.ne'] <;> ring
  have hsquare : (w/R)^2 = (x 0 : ℝ)/R^2 := by rw [div_pow, Real.sq_sqrt hx]
  have val := eval_rectangle (Q j) (xy 0) (xy 1) a c (hc j) (ha j)
  change (∑ e : Fin c × Fin a, Complex.ofRealHom ((xy 0)^(e.2 : ℕ)*(xy 1)^(e.1 : ℕ)) *
    Complex.ofRealHom (((Q j).coeff e.1).coeff e.2)) = _
  calc
    _ = Complex.ofRealHom ((Q j).evalEval (xy 0) (xy 1)) := by
      rw [← val, map_sum]
      apply Finset.sum_congr rfl
      intro e _
      simp only [map_mul]
    _ = _ := by
      change Complex.ofRealHom ((chartDilation t X⁻¹ (originalSection y (I j) (J j))).evalEval
        (xy 0) (xy 1)) = _
      rw [section_value, hfirst, hsecond, hsquare]
      simp [x, sourcePoint, E365M1.scaledRectangleMatrix, Complex.ofRealHom]

/-- A lower bound for one selected scaled shift minor suffices for all
ordered evaluation minors. The section and the vanishing shifts are evaluated
at identical source rows. Degree and coefficient bounds are explicit inputs. -/
theorem original_ambient_bound_of_shift_minor {n : ℕ} {κ : Type uCol} {η : Type uShift}
    [finiteShift : Fintype η] [decEqShift : DecidableEq η] (a c D : ℕ) (F : SourcePolynomial)
    (b d u v : Fin n → ℕ) (column : (Fin n ⊕ κ) → Fin 2 →₀ ℕ)
    (X m R y A B W K : ℝ) (hX : 1 ≤ X) (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : 0 < K) (hF : ∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0)
    (G : η → Polynomial (Polynomial ℝ)) (L : Matrix η (Fin c × Fin a) ℂ) :
    let t := X^(-m)
    let h := R^3*X⁻¹
    let w := fun e : Fin c × Fin a => (e.2.val : ℝ)*m+e.1.val
    let E := chartRows a c b d u v R t y h
    let P := fun j => originalSection y (column j 0) (column j 1)
    let Q := fun j => chartDilation t X⁻¹ (P j)
    let U := fun j => chartDilation t X⁻¹ (G j) * normalizedEquation F D R t y h
    let S := rectangleCoefficients a c (fun j => G j * normalizedEquation F D R 1 y (R^3))
    (∀ j, (Q j).natDegree < c) → (∀ j k, k < c → ((Q j).coeff k).natDegree < a) →
    (∀ j, (U j).natDegree < c) → (∀ j k, k < c → ((U j).coeff k).natDegree < a) →
    (∀ i e, ‖E i e‖ ≤ B) → (∀ j e, ‖L j e‖ ≤ B) →
    (∀ e j, ‖rectangleCoefficients a c P e j‖ ≤ A) → (∀ e j, ‖S e j‖ ≤ A) →
    (∀ f : Fin n ⊕ η → Fin c × Fin a, Function.Injective f → W ≤ ∑ j, w (f j)) →
    K ≤ ‖(L * scaleModes X w S).det‖ →
    E365M1.OriginalAmbientAnalyticBound ((Real.sqrt R : ℝ) : ℂ) b d u v column
      (((Fintype.card (Fin c × Fin a) : ℝ)^(Fintype.card (Fin n ⊕ η)) *
        (Fintype.card (Fin n ⊕ η)).factorial * (A*B)^(Fintype.card (Fin n ⊕ η))) * X^(-W)/K) := by
  intro t h w E P Q U S hc ha hub hua hE hL hP hS hw hminor e
  let pick := fun j : Fin n => e (Sum.inl j)
  let C := rectangleCoefficients a c (fun j => P (pick j))
  have hx := zero_lt_one.trans_le hX
  have hz : E * scaleModes X w S = 0 := occupied_weighted_shift_block
    F D a c b d u v X m R y hx hR hF G hub hua
  have hmain := augmented_weighted_minor X A B W hX hA hB w E L C S hE hL
    (fun i j => hP i (pick j)) hS hz hw
  have he : E * scaleModes X w C = E365M1.scaledRectangleMatrix (R : ℂ) b d u v
      (fun j => column (pick j) 0) (fun j => column (pick j) 1) :=
    original_section_matrix a c b d u v _ _ X m R y hx hR
      (fun j => hc (pick j)) (fun j k => ha (pick j) k)
  have hsqrt : ((Real.sqrt R : ℝ) : ℂ)^2 = (R : ℂ) := by exact_mod_cast Real.sq_sqrt hR.le
  rw [hsqrt, ← he]
  exact (le_div_iff₀ hK).2 ((mul_le_mul_of_nonneg_left hminor (norm_nonneg _)).trans hmain)


/-- The selected shifted chart uses the integral cusp restriction of the same factor. -/
theorem nonzero_cusp_chart_vector (F : SourcePolynomial) (hP : cuspRestriction F ≠ 0)
    (r q : ℕ) (hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
    (X m R y H : ℝ) (hX : 0 < X) (hR : 0 < R) (hH : 0 < H) (hsmall : R*X^(-m) ≤ 1) :
    let D := 2*r+3*q
    let Δ := X^(-m)
    let P := C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)
    let Q := chartDilation Δ X⁻¹ P
    let V := fun k : E365M1.ShapeIndex D q => chartCoefficient Q (E365M1.shapeExponent k)
    V ≠ 0 ∧ (Real.sqrt Δ*shortestLength (Real.sqrt (R*Δ)) (R*y))^D ≤
      ((D+1 : ℕ) : ℝ)*(H*‖V‖)*(4*((D+1 : ℕ) : ℝ))^D := by
  intro D Δ P Q V
  have hΔ : 0 < Δ := Real.rpow_pos_of_pos hX _
  let f := normalizedEquation F D R Δ y (R^3*X⁻¹)
  have hQ : Q = C (C H⁻¹)*f := by
    simp [Q,P,f,dilation_C,dilation_normalized F D R Δ y (R^3) X⁻¹ hR hΔ]
  have hc (i : ℕ) (hi : i ≤ D) : |(f.coeff 0).coeff i| ≤ H*‖V‖ := by
    let k : E365M1.ShapeIndex D q := (⟨i, by omega⟩,0)
    have hk : V k = ((H⁻¹*(f.coeff 0).coeff i : ℝ) : ℂ) := by
      simp [V,k,chartCoefficient,E365M1.shapeExponent,hQ,coeff_C_mul]
    have hb := norm_le_pi_norm V k
    rw [hk,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hH)] at hb
    calc |(f.coeff 0).coeff i| = H*(H⁻¹*|(f.coeff 0).coeff i|) := by field_simp
         _ ≤ H*‖V‖ := mul_le_mul_of_nonneg_left hb hH.le
  have hbound := normalized_cusp_rigidity F hP r q hsupp
    R Δ y (R^3*X⁻¹) (H*‖V‖) hR hΔ hsmall hc
  refine ⟨?_, by simpa only [D, Nat.cast_add, Nat.cast_one] using hbound⟩
  intro hz
  have hmin : 0 < shortestLength (Real.sqrt (R*Δ)) (R*y) :=
    (Real.sqrt_pos.2 (mul_pos hR hΔ)).trans_le (scale_le_shortestLength _ _ (Real.sqrt_pos.2 (mul_pos hR hΔ))
      (by simpa using Real.sqrt_le_sqrt hsmall))
  have hpos := pow_pos (mul_pos (Real.sqrt_pos.2 hΔ) hmin) D
  rw [hz, norm_zero, mul_zero, mul_zero, zero_mul] at hbound
  exact hpos.not_ge hbound

/-- Apply L1 to the coefficient vector that occurs in the selected
minor. The input height is positive and appears exactly once. -/
theorem occupied_chart_vector (n b d u v : ℕ) (η : ℤ)
    (hs : E365M1.OrientedSource n b d u v η) (F : SourcePolynomial)
    (hirr : Irreducible (coarseRationalPolynomial F))
    (hF : polynomialValue F (sourcePoint b d u v) = 0)
    (r q : ℕ) (hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
    (X m R y H : ℝ) (hX : 0 < X) (hR : 0 < R) (hH : 0 < H) (hsmall : R*X^(-m) ≤ 1) :
    let D := 2*r+3*q
    let Δ := X^(-m)
    let P := C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)
    let Q := chartDilation Δ X⁻¹ P
    let V := fun k : E365M1.ShapeIndex D q => chartCoefficient Q (E365M1.shapeExponent k)
    V ≠ 0 ∧ (Real.sqrt Δ*shortestLength (Real.sqrt (R*Δ)) (R*y))^D ≤
      ((D+1 : ℕ) : ℝ)*(H*‖V‖)*(4*((D+1 : ℕ) : ℝ))^D :=
  nonzero_cusp_chart_vector F (occupied_cuspRestriction_ne_zero n b d u v η hs F hirr hF)
    r q hsupp X m R y H hX hR hH hsmall

#print axioms occupied_chart_vector

def coefficientReflection (r q : ℕ) : Equiv.Perm (E365M1.ShapeIndex r q) :=
  Equiv.prodCongr Fin.revPerm Fin.revPerm

/-- The reciprocal integral factor on its full supplied coefficient rectangle. -/
def reflectedFactor (r q : ℕ) (F : SourcePolynomial) : SourcePolynomial :=
  ∑ k : E365M1.ShapeIndex r q, MvPolynomial.monomial (E365M1.shapeExponent k)
    (F.coeff (E365M1.shapeExponent (coefficientReflection r q k)))

theorem shapeExponent_injective (r q : ℕ) :
    Function.Injective (@E365M1.shapeExponent r q) := by
  intro a b h
  have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  exact Prod.ext (Fin.ext (by simpa [E365M1.shapeExponent] using h0))
    (Fin.ext (by simpa [E365M1.shapeExponent] using h1))

private theorem reflected_factor_coeff (r q : ℕ) (F : SourcePolynomial) (k : E365M1.ShapeIndex r q) :
    (reflectedFactor r q F).coeff (E365M1.shapeExponent k) =
      F.coeff (E365M1.shapeExponent (coefficientReflection r q k)) := by
  classical
  simp [reflectedFactor, MvPolynomial.coeff_monomial, (shapeExponent_injective r q).eq_iff]

/-- Inverting the centering radius preserves the height on the full original
coefficient rectangle. No condition on the modular coordinates is involved. -/
theorem reflected_centered_height (F : SourcePolynomial) (r q : ℕ) (Z : ℂ) :
    ‖E365M1.centeredCoefficients (reflectedFactor r q F) Z⁻¹ r q (@E365M1.shapeExponent r q)‖ =
      ‖E365M1.centeredCoefficients F Z r q (@E365M1.shapeExponent r q)‖ := by
  let e := coefficientReflection r q
  have coord0 (k : E365M1.ShapeIndex r q) : E365M1.shapeExponent k 0 = k.1.val := by
    simp [E365M1.shapeExponent]
  have coord1 (k : E365M1.ShapeIndex r q) : E365M1.shapeExponent k 1 = k.2.val := by
    simp [E365M1.shapeExponent]
  have revsum {n : ℕ} (k : Fin (n+1)) : (k.rev.val : ℤ)+(k.val : ℤ) = n := by
    have h : k.rev.val+k.val=n := by
      change n+1-(k.val+1)+k.val=n
      have := k.isLt
      omega
    exact_mod_cast h
  have he : E365M1.centeredCoefficients (reflectedFactor r q F) Z⁻¹ r q (@E365M1.shapeExponent r q) =
      (E365M1.centeredCoefficients F Z r q (@E365M1.shapeExponent r q)) ∘ e := by
    funext k
    simp only [Function.comp_apply,E365M1.centeredCoefficients,reflected_factor_coeff]
    congr 1
    simp only [coord0, coord1, E365M1.centeredColumn]
    rw [inv_zpow, ← zpow_neg]
    congr 1
    change -(4*(k.1.val:ℤ)+6*(k.2.val:ℤ)-(2*(r:ℤ)+3*(q:ℤ))) =
      4*(k.1.rev.val:ℤ)+6*(k.2.rev.val:ℤ)-(2*(r:ℤ)+3*(q:ℤ))
    linarith [revsum k.1,revsum k.2]
  rw [he]
  exact e.surjective.pi_norm_comp _

#print axioms reflected_centered_height

end
end E365Global
