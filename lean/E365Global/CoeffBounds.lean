import E365Global.ReciprocalFactor
import E365Global.OccupiedMinor

/-! Uniform bounds on unscaled bivariate coefficients. The finite
convolutions cover the whole coefficient rectangle. -/
namespace E365Global

open Polynomial P0365Subquarter
noncomputable section

def CoeffBound (a c : ℕ) (P : Polynomial (Polynomial ℝ)) (B : ℝ) : Prop :=
  ∀ j ≤ c, ∀ i ≤ a, |(P.coeff j).coeff i| ≤ B

private def convFactor (a c : ℕ) : ℝ := (a+1:ℝ)*(c+1)

private theorem one_le_convFactor (a c : ℕ) : 1 ≤ convFactor a c := by
  unfold convFactor
  nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) c)]

private theorem coeffBound_one (a c : ℕ) : CoeffBound a c 1 1 := by
  intro j _ i _
  by_cases hj : j=0 <;> by_cases hi : i=0 <;> simp [coeff_one, hj, hi]

private theorem coeffBound_add {a c : ℕ} {P Q : Polynomial (Polynomial ℝ)} {B K : ℝ}
    (hP : CoeffBound a c P B) (hQ : CoeffBound a c Q K) : CoeffBound a c (P+Q) (B+K) := by
  intro j hj i hi
  simpa only [coeff_add] using (abs_add_le _ _).trans (add_le_add (hP j hj i hi) (hQ j hj i hi))

private theorem coeffBound_mul {a c : ℕ} {P Q : Polynomial (Polynomial ℝ)} {B K : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hP : CoeffBound a c P B) (hQ : CoeffBound a c Q K) :
    CoeffBound a c (P*Q) (convFactor a c*(B*K)) := by
  intro j hj i hi
  rw [coeff_mul, finsetSum_coeff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hrow (z : ℕ × ℕ) (hz : z ∈ Finset.antidiagonal j) :
      |((P.coeff z.1)*(Q.coeff z.2)).coeff i| ≤ (a+1:ℝ)*(B*K) := by
    have hzs := Finset.mem_antidiagonal.mp hz
    have hz₁ : z.1 ≤ c := by omega
    have hz₂ : z.2 ≤ c := by omega
    rw [coeff_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _t ∈ Finset.antidiagonal i, B*K := by
        apply Finset.sum_le_sum
        intro t ht
        have hts := Finset.mem_antidiagonal.mp ht
        have ht₁ : t.1 ≤ a := by omega
        have ht₂ : t.2 ≤ a := by omega
        rw [abs_mul]
        exact mul_le_mul (hP _ hz₁ _ ht₁) (hQ _ hz₂ _ ht₂) (abs_nonneg _) hB
      _ = (i+1:ℝ)*(B*K) := by simp [Finset.Nat.card_antidiagonal]
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hi) le_rfl) (mul_nonneg hB hK)
  calc
    _ ≤ ∑ _z ∈ Finset.antidiagonal j, (a+1:ℝ)*(B*K) := Finset.sum_le_sum hrow
    _ = (j+1:ℝ)*((a+1:ℝ)*(B*K)) := by simp [Finset.Nat.card_antidiagonal]
    _ ≤ _ := by
      unfold convFactor
      rw [mul_left_comm (j+1:ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hj) le_rfl) (by positivity))
        (by positivity)

private theorem coeffBound_pow {a c : ℕ} {P : Polynomial (Polynomial ℝ)} {K : ℝ}
    (hK : 0 ≤ K) (hP : CoeffBound a c P K) (n : ℕ) :
    CoeffBound a c (P^n) ((convFactor a c*K)^n) := by
  have hL : 0 ≤ convFactor a c := zero_le_one.trans (one_le_convFactor a c)
  induction n with
  | zero => simpa using coeffBound_one a c
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h := coeffBound_mul (pow_nonneg (mul_nonneg hL hK) n) hK ih hP
    convert h using 1 <;> ring

private theorem coeffBound_scalar {a c : ℕ} {P : Polynomial (Polynomial ℝ)} {B K t : ℝ}
    (hP : CoeffBound a c P B) (hB : 0 ≤ B) (ht : |t| ≤ K) :
    CoeffBound a c (C (C t)*P) (K*B) := by
  intro j hj i hi
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul ht (hP j hj i hi) (abs_nonneg _) (le_trans (abs_nonneg _) ht)

private theorem coeffBound_substitution (a c : ℕ) (y : ℝ) (hy : |y| ≤ 2) :
    CoeffBound a c (C ((C y+X : Polynomial ℝ)^2)) ((convFactor a c*3)^2) ∧
      CoeffBound a c (C ((C y+X : Polynomial ℝ)^3)+X) ((convFactor a c*3)^3+1) := by
  have hlin : CoeffBound a c (C (C y+X : Polynomial ℝ)) 3 := by
    intro j _ i _
    by_cases hj : j=0
    · subst j
      rw [coeff_C_zero,coeff_add,coeff_C,coeff_X]
      split_ifs <;> simp_all <;> linarith
    · simp [coeff_C, hj]
  have hx : CoeffBound a c (X : Polynomial (Polynomial ℝ)) 1 := by
    intro j _ i _
    by_cases hj : 1=j <;> by_cases hi : i=0 <;> simp [coeff_X, coeff_one, hj, hi]
  refine ⟨?_, coeffBound_add ?_ hx⟩
  · rw [map_pow]
    exact coeffBound_pow (by norm_num) hlin 2
  · rw [map_pow]
    exact coeffBound_pow (by norm_num) hlin 3

def sectionCoeffBound (a c I J : ℕ) : ℝ :=
  let L := convFactor a c
  L*(L*(L*3)^2)^I*(L*((L*3)^3+1))^J

theorem sectionCoeffBound_pos (a c I J : ℕ) : 0 < sectionCoeffBound a c I J := by
  unfold sectionCoeffBound
  have : 0 < convFactor a c := zero_lt_one.trans_le (one_le_convFactor a c)
  positivity

theorem original_section_coeff_bound (a c I J i j : ℕ) (y : ℝ)
    (hy : |y| ≤ 2) (hi : i ≤ a) (hj : j ≤ c) :
    |((originalSection y I J).coeff j).coeff i| ≤ sectionCoeffBound a c I J := by
  have hL : 0 ≤ convFactor a c := zero_le_one.trans (one_le_convFactor a c)
  obtain ⟨hS,hT⟩ := coeffBound_substitution a c y hy
  have hP := coeffBound_pow (by positivity) hS I
  have hQ := coeffBound_pow (by positivity) hT J
  have h := coeffBound_mul (by positivity) (by positivity) hP hQ j hj i hi
  unfold originalSection sectionCoeffBound
  convert h using 1 <;> ring

theorem section_coeff_monotone (a c I J r q : ℕ) (hI : I ≤ r) (hJ : J ≤ q) :
    sectionCoeffBound a c I J ≤ sectionCoeffBound a c r q := by
  let L := convFactor a c
  have hL : 1 ≤ L := one_le_convFactor a c
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have h₃ : 1 ≤ L*3 := by linarith
  have hs : 1 ≤ L*(L*3)^2 := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ h₃)
  have ht : 1 ≤ L*((L*3)^3+1) := one_le_mul_of_one_le_of_one_le hL
    (le_add_of_nonneg_left (pow_nonneg (mul_nonneg hL₀ (by norm_num)) _))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs hI) hL₀)
    (pow_le_pow_right₀ ht hJ) (by positivity) (by positivity)

private theorem scaled_unscaled_monomial {r q : ℕ} (k : E365M1.ShapeIndex r q)
    (b : ℤ) (R y : ℝ) (hR : 0 < R) :
    scaledEquation (Real.sqrt (R*1)) (R*y) (R^3)
      (MvPolynomial.monomial (E365M1.shapeExponent k) b) =
        C (C ((b : ℝ)*R^(2*k.1.val+3*k.2.val)))*originalSection y k.1.val k.2.val := by
  let t : Polynomial ℝ := C y + X
  have hW : (C (R*y)+C ((Real.sqrt (R*1))^2)*X : Polynomial ℝ) = C R*t := by
    rw [mul_one,Real.sq_sqrt hR.le]
    simp [t,mul_add,← map_mul]
  simp only [scaledEquation, MvPolynomial.eval₂Hom_monomial]
  rw [(E365M1.shapeExponent k).prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,hW,
    RingHom.comp_apply,E365M1.shapeExponent,Finsupp.add_apply,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),zero_add,add_zero]
  have hS : C (((C R)*t)^2) = C (C (R^2))*C (t^2) := by simp [mul_pow, map_mul, map_pow]
  have hT : C (((C R)*t)^3)+C (C (R^3))*X = C (C (R^3))*(C (t^3)+X) := by simp [mul_pow, map_mul, map_pow, mul_add]
  rw [hS,hT,mul_pow,mul_pow]
  have hC (z : ℝ) (k : ℕ) : (C (C z) : Polynomial (Polynomial ℝ))^k = C (C (z^k)) := by
    simp only [map_pow]
  rw [hC,hC,show R^(2*k.1.val+3*k.2.val) = (R^2)^k.1.val*(R^3)^k.2.val by
    rw [pow_add,pow_mul,pow_mul]]
  simp only [originalSection,t,map_mul]
  rw [show (Int.castRingHom ℝ) b = (b : ℝ) by rfl]
  ring

private theorem centered_coefficient_norm {r q : ℕ} (F : SourcePolynomial)
    (k : E365M1.ShapeIndex r q) (R : ℝ) (hR : 0 < R) :
    |(F.coeff (E365M1.shapeExponent k) : ℝ)*R^(2*k.1.val+3*k.2.val)*
      ((Real.sqrt R)^(2*r+3*q))⁻¹| ≤
       ‖E365M1.centeredCoefficients F ((Real.sqrt R : ℝ) : ℂ) r q (@E365M1.shapeExponent r q)‖ := by
  let Z : ℂ := Real.sqrt R
  have hZ : Z ≠ 0 := by dsimp [Z]; exact_mod_cast (Real.sqrt_pos.2 hR).ne'
  have hZ2 : Z^2 = (R : ℂ) := by dsimp [Z]; exact_mod_cast Real.sq_sqrt hR.le
  have hexp : Z^((4*(k.1.val:ℤ)+6*(k.2.val:ℤ))-(2*(r:ℤ)+3*(q:ℤ))) =
      (R : ℂ)^(2*k.1.val+3*k.2.val)*(Z^(2*r+3*q))⁻¹ := by
    rw [zpow_sub₀ hZ, div_eq_mul_inv, ← hZ2, ← pow_mul]
    congr 1
    · rw [← zpow_natCast]
      congr 1
      push_cast
      ring
  have hv := norm_le_pi_norm (E365M1.centeredCoefficients F Z r q (@E365M1.shapeExponent r q)) k
  simp only [E365M1.centeredCoefficients,E365M1.centeredColumn,E365M1.shapeExponent,
    Finsupp.add_apply,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),zero_add,add_zero,hexp] at hv
  have hval : (F.coeff (E365M1.shapeExponent k) : ℂ) *
      ((R : ℂ)^(2*k.1.val+3*k.2.val)*(Z^(2*r+3*q))⁻¹) =
      Complex.ofReal ((F.coeff (E365M1.shapeExponent k) : ℝ)*R^(2*k.1.val+3*k.2.val)*
        ((Real.sqrt R)^(2*r+3*q))⁻¹) := by
    push_cast [Z]
    ring
  change ‖(F.coeff (E365M1.shapeExponent k) : ℂ)*_‖ ≤ _ at hv
  rw [hval, Complex.norm_real, Real.norm_eq_abs] at hv
  exact hv

/-- Normalize by the very same centered height used in the original modular
estimate. The bound is independent of R, the coefficients and the seed. -/
theorem normalized_factor_coefficients (F : SourcePolynomial) (r q a c : ℕ)
    (hs : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (R y : ℝ) (hR : 0 < R) (hy : |y| ≤ 2)
    (hF : F ≠ 0) :
    let H := ‖E365M1.centeredCoefficients F ((Real.sqrt R : ℝ) : ℂ) r q (@E365M1.shapeExponent r q)‖
    CoeffBound a c (C (C H⁻¹)*normalizedEquation F (2*r+3*q) R 1 y (R^3))
      ((r+1:ℝ)*(q+1)*sectionCoeffBound a c r q) := by
  intro H j hj i hi
  let Z : ℂ := Real.sqrt R
  have hZ : Z ≠ 0 := by dsimp [Z]; exact_mod_cast (Real.sqrt_pos.2 hR).ne'
  have hH : 0 < H := occupied_centered_height_pos F hF r q hs Z hZ
  unfold normalizedEquation
  conv_lhs => rw [← factor_rectangle_sum F r q hs]
  simp only [map_sum,Finset.mul_sum,finsetSum_coeff]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let B := sectionCoeffBound a c r q
  calc
    _ ≤ ∑ _k : E365M1.ShapeIndex r q, B := by
      apply Finset.sum_le_sum
      intro k _
      rw [scaled_unscaled_monomial k _ R y hR]
      simp only [coeff_C_mul]
      have hb := (original_section_coeff_bound a c k.1.val k.2.val i j y hy hi hj).trans
        (section_coeff_monotone a c k.1.val k.2.val r q
          (Nat.le_of_lt_succ k.1.isLt) (Nat.le_of_lt_succ k.2.isLt))
      have hC := centered_coefficient_norm F k R hR
      have hm : |H⁻¹*((Real.sqrt R)^(2*r+3*q))⁻¹*
          ((F.coeff (E365M1.shapeExponent k) : ℝ)*R^(2*k.1.val+3*k.2.val))| ≤ 1 := by
        rw [show H⁻¹*((Real.sqrt R)^(2*r+3*q))⁻¹*
          ((F.coeff (E365M1.shapeExponent k) : ℝ)*R^(2*k.1.val+3*k.2.val)) =
          ((F.coeff (E365M1.shapeExponent k) : ℝ)*R^(2*k.1.val+3*k.2.val)*
            ((Real.sqrt R)^(2*r+3*q))⁻¹)/H by ring]
        rw [abs_div, abs_of_pos hH]
        exact (div_le_iff₀ hH).2 (by simpa only [one_mul,H] using hC)
      rw [← mul_assoc, ← mul_assoc, abs_mul]
      simpa only [one_mul,B] using mul_le_mul hm hb (abs_nonneg _) zero_le_one
    _ = _ := by
      simp [B,E365M1.ShapeIndex, Fintype.card_prod,Nat.cast_mul,Nat.cast_add]

end
end E365Global
