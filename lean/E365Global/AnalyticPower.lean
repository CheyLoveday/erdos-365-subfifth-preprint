import E365Global.UniformShift
import E365Global.CoeffBounds
import E365Global.SupportBounds
import E365Global.ChartBounds
import E365Global.LatticePower

/-! The archimedean bound for the ordered rows on one assigned integral
factor. Its constant is uniform over the entire middle profile. -/
namespace E365Global

open P0365Subquarter Polynomial
universe uCol
noncomputable section

private theorem chart_shift_coeffBound {a c : ℕ} {P : Polynomial (Polynomial ℝ)}
    {B : ℝ} (hB : 0 ≤ B) (hP : CoeffBound a c P B) (s : Fin 2 →₀ ℕ) :
    CoeffBound a c (chartMonomial s*P) B := by
  intro j hj i hi
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
  have he0 : e 0 = i := by simp [e]
  have he1 : e 1 = j := by simp [e]
  have h := chart_shift_coefficient P s e
  have heq : ‖chartCoefficient (chartMonomial s*P) e‖ ≤ B := by
    rw [h]
    split_ifs
    · simp only [chartCoefficient,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs]
      apply hP
      · simpa only [Finsupp.tsub_apply,he1] using (tsub_le_self : j-s 1 ≤ j).trans hj
      · simpa only [Finsupp.tsub_apply,he0] using (tsub_le_self : i-s 0 ≤ i).trans hi
    · simpa using hB
  simpa only [chartCoefficient,Complex.ofRealHom_eq_coe,Complex.norm_real, Real.norm_eq_abs,
    he0,he1] using heq

def ambientArchExponent (n r q : ℕ) (m : ℝ) : ℝ :=
  -(n : ℝ)*(Real.sqrt (2*m*shifts r q)-1-m) + m*( (2*r+3*q)*shifts r q : ℕ)/2

theorem factor_ambient_analytic_power {n : ℕ} {κ : Type uCol}
    (r q : ℕ) (hp : (r,q) ∈ shapes) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (ψ X R y : ℝ) (F : SourcePolynomial) (b d u v : Fin n → ℕ)
      (col : (Fin n ⊕ κ) → Fin 2 →₀ ℕ),
      let m := mesh ψ
      let t := X^(-m)
      let Z : ℂ := Real.sqrt R
      let H := ‖E365M1.centeredCoefficients F Z r q (@E365M1.shapeExponent r q)‖
      let len := shortestLength (Real.sqrt (R*t)) (R*y)
      let D := 2*r+3*q
      51/200 ≤ ψ → ψ ≤ 463/1000 → 1 ≤ X → 0 < R → R*t ≤ 1 → |y| ≤ 2 →
      cuspRestriction F ≠ 0 →
      (∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) →
      (∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
      (∀ i, |sourceChart (sourcePoint (b i) (d i) (u i) (v i)) R t y (R^3*X⁻¹) 0| ≤ 8) →
      (∀ i, |sourceChart (sourcePoint (b i) (d i) (u i) (v i)) R t y (R^3*X⁻¹) 1| ≤ 64) →
      (∀ j, col j 0 ≤ (rectangle r q).1 ∧ col j 1 ≤ (rectangle r q).2) →
      E365M1.OriginalAmbientAnalyticBound Z b d u v col
        (C₀*H^shifts r q*(X^(ambientArchExponent n r q m)*len^(-(D*shifts r q : ℕ) : ℝ))) := by
  classical
  let a := 7349
  let c := 1282
  let D := 2*r+3*q
  let l := shifts r q
  let A := sectionCoeffBound a c (rectangle r q).1 (rectangle r q).2 +
    (r+1:ℝ)*(q+1)*sectionCoeffBound a c r q
  let B := (8:ℝ)^a*64^c
  let J : ℕ := Fintype.card (Fin n ⊕ Fin l)
  let Q := (Fintype.card (ChartMode a c) : ℝ)^J*J.factorial*(A*B)^J
  let cD := ((D+1 : ℕ) : ℝ)*(4*((D+1 : ℕ) : ℝ))^D
  have hA : 0 < A := by
    dsimp [A]
    have h₁ := sectionCoeffBound_pos a c (rectangle r q).1 (rectangle r q).2
    have h₂ := sectionCoeffBound_pos a c r q
    positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hB₁ : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hcD : 0 < cD := by dsimp [cD]; positivity
  have hrect : 2*(rectangle r q).1+3*(rectangle r q).2 < a ∧ (rectangle r q).2 < c := by
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h <;> cases h <;> norm_num [a,c,rectangle]
  obtain ⟨c₀,hc₀,minor⟩ := uniform_cusp_shift_minor r q l a c a
  refine ⟨Q*cD^l/c₀,by positivity,?_⟩
  intro ψ X R y F b d u v col m t Z H len D' hlo hhi hX hR hsmall hy hP hs hzero hb hd hcol
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have ht : 0 < t := Real.rpow_pos_of_pos hXp _
  have hs' : 0 < Real.sqrt (R*t) := Real.sqrt_pos.2 (mul_pos hR ht)
  have hlen : 0 < len := hs'.trans_le (scale_le_shortestLength _ _ hs' (by simpa using Real.sqrt_le_sqrt hsmall))
  have hF : F ≠ 0 := by intro h; exact hP (by simp [h])
  have hZ : Z ≠ 0 := by dsimp [Z]; exact_mod_cast (Real.sqrt_pos.2 hR).ne'
  have hH : 0 < H := occupied_centered_height_pos F hF r q hs Z hZ
  obtain ⟨sh,horder,hshift,hweight⟩ := choosable_shift_modes ψ hlo hhi r q hp
  let G (j : Fin l) := chartMonomial (chartModeExponent (sh j))*C (C H⁻¹)
  let P := C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)
  let W₀ : ℝ := (n : ℝ)*(Real.sqrt (2*m*l)-1-m)
  let Ws := ∑ j, modeWeight m (chartModePair (sh j))
  let K := c₀*(((Real.sqrt t*len)^D/cD)^l)*X^(-Ws)/H^l
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (mul_pos (mul_pos hc₀
      (pow_pos (div_pos (pow_pos (mul_pos (Real.sqrt_pos.2 ht) hlen) _) hcD) _))
      (Real.rpow_pos_of_pos hXp _)) (pow_pos hH _)
  obtain ⟨L,hL,hminor⟩ := minor sh horder F hP hs X m R y H hXp hR hH hsmall
    (fun j => (hshift j).1) (fun j => (hshift j).2)
  have hG (j : Fin l) :
      G j*normalizedEquation F D R 1 y (R^3) = chartMonomial (chartModeExponent (sh j))*P := by
    simp only [G,P,mul_assoc]
  have hscaled (j : Fin l) :
      chartDilation t X⁻¹ (G j)*normalizedEquation F D R t y (R^3*X⁻¹) =
        chartDilation t X⁻¹ (chartMonomial (chartModeExponent (sh j))*P) := by
    symm
    rw [← hG]
    calc
      _ = chartDilation t X⁻¹ (G j) * chartDilation t X⁻¹ (normalizedEquation F D R 1 y (R^3)) :=
        map_mul (chartDilation t X⁻¹) _ _
      _ = _ := by rw [dilation_normalized F D R t y (R^3) X⁻¹ hR ht]
  have hsBound := normalized_factor_coefficients F r q a c hs R y hR hy hF
  have hsBound' : CoeffBound a c P A := by
    intro j hj i hi
    have h := hsBound j hj i hi
    exact h.trans (le_add_of_nonneg_left (sectionCoeffBound_pos a c _ _).le)
  have hlower :
      K ≤ ‖(L*scaleModes X (fun e : ChartMode a c => (e.2.val : ℝ)*m+e.1.val)
        (rectangleCoefficients a c (fun j => G j*normalizedEquation F D R 1 y (R^3)))).det‖ := by
    change c₀*(((Real.sqrt t*len)^D/cD)^l)*X^(-Ws)/H^l ≤ _
    apply (div_le_iff₀ (pow_pos hH l)).2
    rw [show (fun j => G j*normalizedEquation F D R 1 y (R^3)) =
      (fun j => chartMonomial (chartModeExponent (sh j))*P) from funext hG, mul_comm _ (H^l)]
    exact hminor
  have hupper := original_ambient_bound_of_shift_minor a c D F b d u v col X m R y A B
    (Ws+W₀) K hX hR hA.le hB.le hK hzero G L
  simp only at hupper
  have hbound := hupper
    (fun j => (scaled_original_section_degrees y t X⁻¹ ht.le (col j 0) (col j 1)).1.trans_lt
      ((hcol j).2.trans_lt hrect.2))
    (fun j k _ => (scaled_original_section_degrees y t X⁻¹ ht.le (col j 0) (col j 1)).2 k |>.trans_lt
      ((Nat.add_le_add (Nat.mul_le_mul_left 2 (hcol j).1) (Nat.mul_le_mul_left 3 (hcol j).2)).trans_lt hrect.1))
    (fun j => by
      rw [hscaled]
      exact (scaled_shifted_factor_degrees F r q hs X m R y H hXp hR (chartModeExponent (sh j))).1.trans_lt
        (by simpa only [chartModeExponent_second] using (hshift j).2))
    (fun j k _ => by
      rw [hscaled]
      exact (scaled_shifted_factor_degrees F r q hs X m R y H hXp hR (chartModeExponent (sh j))).2 k |>.trans_lt
        (by simpa only [chartModeExponent_first] using (hshift j).1))
    (chart_row_entry_bound a c b d u v R t y (R^3*X⁻¹) hb hd)
    (fun j e => (hL j e).trans hB₁)
    (fun e j => by
      simp only [rectangleCoefficients,Matrix.of_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs]
      exact ((original_section_coeff_bound a c _ _ _ _ y hy e.2.isLt.le e.1.isLt.le).trans
        (section_coeff_monotone a c _ _ _ _ (hcol j).1 (hcol j).2)).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (sectionCoeffBound_pos a c r q).le)))
    (fun e j => by
      simp only [rectangleCoefficients,Matrix.of_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,
        Real.norm_eq_abs,hG]
      exact chart_shift_coeffBound hA.le hsBound' _ _ e.1.isLt.le _ e.2.isLt.le)
    (fun f hf => hweight n f hf) hlower
  have hratio := scaled_minor_ratio D l X m len H Q c₀ cD Ws W₀ hXp hlen hH hc₀ hcD
  change E365M1.OriginalAmbientAnalyticBound Z b d u v col (Q*X^(-(Ws+W₀))/K) at hbound
  rw [hratio] at hbound
  simpa only [ambientArchExponent,l,D,W₀,neg_mul] using hbound

end
end E365Global
