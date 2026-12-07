import E365Global.OriginalComparison

/-! The selected minor for the actual occupied equation. Both chart degrees
come from the input factor's support before any coefficient is selected. -/
namespace E365Global
open Polynomial P0365Subquarter
noncomputable section

private theorem image_degree (g : SourcePolynomial →+* Polynomial (Polynomial ℝ))
    (r q a b : ℕ) (F : SourcePolynomial) (hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
    (hc : ∀ k : ℤ, (g (MvPolynomial.C k)).natDegree ≤ 0)
    (hs : (g (MvPolynomial.X 0)).natDegree ≤ a) (ht : (g (MvPolynomial.X 1)).natDegree ≤ b) :
    (g F).natDegree ≤ r*a+q*b := by
  classical
  have he := congrArg g (MvPolynomial.as_sum F)
  rw [map_sum] at he
  rw [he]
  apply natDegree_sum_le_of_forall_le
  intro e hm
  rw [MvPolynomial.monomial_eq, e.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [map_mul, map_pow]
  obtain ⟨hi,hj⟩ := hsupp e hm
  simpa only [zero_add] using
    natDegree_mul_le_of_le (hc (F.coeff e))
      (natDegree_mul_le_of_le
        ((natDegree_pow_le_of_le _ hs).trans (Nat.mul_le_mul_right a hi))
        ((natDegree_pow_le_of_le _ ht).trans (Nat.mul_le_mul_right b hj)))

private theorem swap_coefficient (P : Polynomial (Polynomial ℝ)) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add,coeff_add,ha,hb]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hn : n = j <;> by_cases hm : m = i <;> simp [coeff_monomial,hn,hm]

theorem equation_degrees (F : SourcePolynomial) (r q : ℕ)
    (hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (s z h : ℝ) :
    (scaledEquation s z h F).natDegree ≤ q ∧
      ∀ j, ((scaledEquation s z h F).coeff j).natDegree ≤ 2*r+3*q := by
  let g := scaledEquation s z h
  let w : Polynomial ℝ := C z+C (s^2)*X
  have g0 : g (MvPolynomial.X 0) = C (w^2) := by simp [g,scaledEquation,w]
  have g1 : g (MvPolynomial.X 1) = C (w^3)+C (C h)*X := by simp [g,scaledEquation,w]
  have gC (a : ℤ) : g (MvPolynomial.C a) = C (C (a : ℝ)) := by simp [g,scaledEquation]
  have hn := image_degree g r q 0 1 F hsupp (fun k => by simp [gC]) (by simp [g0])
    (by rw [g1]; exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  refine ⟨by simpa using hn, ?_⟩
  have hw : w.natDegree ≤ 1 := natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp))
  let swap := (Bivariate.swap (R := ℝ)).toAlgHom.toRingHom
  have hw' : (w.map C).natDegree ≤ 1 := natDegree_map_le.trans hw
  have tang0 : (swap (g (MvPolynomial.X 0))).natDegree ≤ 2 := by
    change (Bivariate.swap (g (MvPolynomial.X 0))).natDegree ≤ 2
    rw [g0,map_pow C, map_pow, Bivariate.swap_C]
    simpa using natDegree_pow_le_of_le 2 hw'
  have tang1 : (swap (g (MvPolynomial.X 1))).natDegree ≤ 3 := by
    change (Bivariate.swap (g (MvPolynomial.X 1))).natDegree ≤ 3
    rw [g1,map_add,map_pow C,map_pow,Bivariate.swap_C,map_mul,Bivariate.swap_C_C,Bivariate.swap_Y]
    exact natDegree_add_le_of_degree_le (by simpa using natDegree_pow_le_of_le 3 hw')
      ((natDegree_C_mul_le _ _).trans (by simp))
  have ht := image_degree (swap.comp g) r q 2 3 F hsupp
    (fun k => by change (Bivariate.swap (g (MvPolynomial.C k))).natDegree ≤ 0; simp [gC,Bivariate.swap_C_C])
    tang0 tang1
  intro j
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← swap_coefficient]
  have hl : (Bivariate.swap (g F)).natDegree < i := ht.trans_lt (by omega)
  rw [show (Bivariate.swap (scaledEquation s z h F)).coeff i = 0 from coeff_eq_zero_of_natDegree_lt hl]
  simp

/-- Exact rectangular support of the scaled, height-normalized factor. -/
theorem occupied_chart_degrees (F : SourcePolynomial) (r q : ℕ)
    (hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (X m R y H : ℝ)
    (hX : 0 < X) (hR : 0 < R) :
    let D := 2*r+3*q
    let P := C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)
    let Q := chartDilation (X^(-m)) X⁻¹ P
    Q.natDegree ≤ q ∧ ∀ j, (Q.coeff j).natDegree ≤ D := by
  intro D P Q
  let t := X^(-m)
  let f := scaledEquation (Real.sqrt (R*t)) (R*y) (R^3*X⁻¹) F
  have hQ : Q = C (C H⁻¹)*(C (C (((Real.sqrt R)^D)⁻¹))*f) := by
    change chartDilation t X⁻¹ (C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)) = _
    rw [map_mul,dilation_C,C_comp,dilation_normalized F D R t y (R^3) X⁻¹ hR (Real.rpow_pos_of_pos hX _)]
    rfl
  obtain ⟨hn,ht⟩ := equation_degrees F r q hsupp (Real.sqrt (R*t)) (R*y) (R^3*X⁻¹)
  rw [hQ]
  refine ⟨(natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans hn), ?_⟩
  intro j
  rw [coeff_C_mul,coeff_C_mul]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans (ht j))

private theorem move_height (c H V T : ℝ) (l : ℕ) :
    c*(H*V)^l*T = H^l*(c*V^l*T) := by rw [mul_pow]; ring

/-- The common divisor H is the factor height. Multiplication by H to the
number of shifts pays for normalization on the very minor selected here. -/
theorem nonzero_cusp_shift_minor (r q l : ℕ) (sh : Fin l → Fin 2 →₀ ℕ) (B : ℕ)
    (horder : StrictMono (fun k => sh k 0+B*sh k 1)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (F : SourcePolynomial) (_hP : cuspRestriction F ≠ 0)
      (_hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
      (X m R y H : ℝ) (_hX : 0 < X) (_hR : 0 < R) (_hH : 0 < H) (_hsmall : R*X^(-m) ≤ 1)
      (a c : ℕ) (_ha : ∀ k, sh k 0+(2*r+3*q) < a) (_hc : ∀ k, sh k 1+q < c),
      let D := 2*r+3*q
      let t := X^(-m)
      let P := C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)
      let w := fun e : Fin c × Fin a => (e.2.val : ℝ)*m+e.1.val
      let S := rectangleCoefficients a c (fun k => chartMonomial (sh k)*P)
      let cD := ((D+1 : ℕ) : ℝ)*(4*((D+1 : ℕ) : ℝ))^D
      ∃ L : Matrix (Fin l) (Fin c × Fin a) ℂ, (∀ i j, ‖L i j‖ ≤ 1) ∧
        c₀*(((Real.sqrt t*shortestLength (Real.sqrt (R*t)) (R*y))^D/cD)^l)*
          X^(-(∑ k, ((sh k 0 : ℝ)*m+sh k 1))) ≤ H^l*‖(L*scaleModes X w S).det‖ := by
  obtain ⟨c₀,hc₀,minor⟩ := chart_shift_minor_lower (2*r+3*q) q l sh B horder
  refine ⟨c₀,hc₀,?_⟩
  intro F hP hsupp X m R y H hX hR hH hsmall a c ha hc D t P w S cD
  let V := fun k : E365M1.ShapeIndex D q =>
    chartCoefficient (chartDilation t X⁻¹ P) (E365M1.shapeExponent k)
  obtain ⟨hn,ht⟩ := occupied_chart_degrees F r q hsupp X m R y H hX hR
  obtain ⟨hv,hK⟩ := nonzero_cusp_chart_vector F hP r q hsupp X m R y H hX hR hH hsmall
  obtain ⟨L,hL,hdet⟩ := minor P X m hX a c ha hc hn ht hv
  refine ⟨L,hL,?_⟩
  have hp : 0 < cD := by dsimp [cD]; positivity
  have hd : (Real.sqrt t*shortestLength (Real.sqrt (R*t)) (R*y))^D/cD ≤ H*‖V‖ := by
    apply (div_le_iff₀ hp).2
    simpa only [V,P,D,t,cD,mul_assoc,mul_left_comm,mul_comm] using hK
  let T := X^(-(∑ k, ((sh k 0 : ℝ)*m+sh k 1)))
  have hT : 0 ≤ T := (Real.rpow_pos_of_pos hX _).le
  have hspos : 0 < Real.sqrt (R*t) := Real.sqrt_pos.2 (mul_pos hR (Real.rpow_pos_of_pos hX _))
  have hlength : 0 ≤ shortestLength (Real.sqrt (R*t)) (R*y) :=
    hspos.le.trans (scale_le_shortestLength _ _ hspos (by simpa using Real.sqrt_le_sqrt hsmall))
  have hbase := div_nonneg (pow_nonneg (mul_nonneg (Real.sqrt_nonneg t) hlength) D) hp.le
  have hleft := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hbase hd l) hc₀.le) hT
  exact hleft.trans ((move_height c₀ H ‖V‖ T l).le.trans
    (mul_le_mul_of_nonneg_left hdet (pow_nonneg hH.le l)))

/-- The common divisor H is the factor height. Multiplication by H to the
number of shifts pays for normalization on the very minor selected here. -/
theorem occupied_factor_shift_minor (r q l : ℕ) (sh : Fin l → Fin 2 →₀ ℕ) (B : ℕ)
    (horder : StrictMono (fun k => sh k 0+B*sh k 1)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n b d u v : ℕ) (η : ℤ) (_hs : E365M1.OrientedSource n b d u v η)
      (F : SourcePolynomial) (_hirr : Irreducible (coarseRationalPolynomial F))
      (_hF : polynomialValue F (sourcePoint b d u v) = 0) (_hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
      (X m R y H : ℝ) (_hX : 0 < X) (_hR : 0 < R) (_hH : 0 < H) (_hsmall : R*X^(-m) ≤ 1)
      (a c : ℕ) (_ha : ∀ k, sh k 0+(2*r+3*q) < a) (_hc : ∀ k, sh k 1+q < c),
      let D := 2*r+3*q
      let t := X^(-m)
      let P := C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)
      let w := fun e : Fin c × Fin a => (e.2.val : ℝ)*m+e.1.val
      let S := rectangleCoefficients a c (fun k => chartMonomial (sh k)*P)
      let cD := ((D+1 : ℕ) : ℝ)*(4*((D+1 : ℕ) : ℝ))^D
      ∃ L : Matrix (Fin l) (Fin c × Fin a) ℂ, (∀ i j, ‖L i j‖ ≤ 1) ∧
        c₀*(((Real.sqrt t*shortestLength (Real.sqrt (R*t)) (R*y))^D/cD)^l)*
          X^(-(∑ k, ((sh k 0 : ℝ)*m+sh k 1))) ≤ H^l*‖(L*scaleModes X w S).det‖ := by
  obtain ⟨c, hc, h⟩ := nonzero_cusp_shift_minor r q l sh B horder
  refine ⟨c, hc, ?_⟩
  intro n b d u v η hs F hirr hF hsupp X m R y H hX hR hH hsmall a c' ha hc'
  exact h F (occupied_cuspRestriction_ne_zero n b d u v η hs F hirr hF)
    hsupp X m R y H hX hR hH hsmall a c' ha hc'

/-- Positivity for the paper's specific choice of the normalization H. -/
theorem occupied_centered_height_pos (F : SourcePolynomial) (hF : F ≠ 0) (r q : ℕ)
    (hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (Z : ℂ) (hZ : Z ≠ 0) :
    0 < ‖E365M1.centeredCoefficients F Z r q (@E365M1.shapeExponent r q)‖ := by
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨hi,hj⟩ := hsupp e he
  let k : E365M1.ShapeIndex r q := (⟨e 0, by omega⟩,⟨e 1,by omega⟩)
  have hk : E365M1.shapeExponent k = e := by
    ext t
    fin_cases t <;> simp [E365M1.shapeExponent,k]
  apply norm_pos_iff.mpr
  intro hz
  have hentry := congrFun hz k
  have hc : (F.coeff e : ℂ) ≠ 0 := by exact_mod_cast MvPolynomial.mem_support_iff.mp he
  have hw : E365M1.centeredColumn Z r q (e 0) (e 1) ≠ 0 := zpow_ne_zero _ hZ
  exact (mul_ne_zero hc hw) (by simpa only [E365M1.centeredCoefficients,hk,Pi.zero_apply] using hentry)

#print axioms occupied_chart_degrees
#print axioms occupied_factor_shift_minor
#print axioms occupied_centered_height_pos

end
end E365Global
