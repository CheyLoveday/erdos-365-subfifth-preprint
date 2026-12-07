import E365Global.CuspRestriction
import E365Global.ReducedBasis
import Mathlib.Algebra.Polynomial.Roots

/-! Rigidity from an actual nonzero integer value of a degree-d binary form.
The homogeneous degree is specified independently of the affine degree. -/
namespace E365Global
open Polynomial
noncomputable section

def binaryValue {k : Type*} [CommRing k] (d : ℕ) (P : Polynomial k) (x y : k) : k :=
  ∑ i ∈ Finset.range (d+1), P.coeff i * x^i * y^(d-i)

private theorem binaryValue_eq {k : Type*} [Field k] (d : ℕ) (P : Polynomial k)
    (hP : P.natDegree ≤ d) (x y : k) (hy : y ≠ 0) :
    binaryValue d P x y = P.eval (x/y)*y^d := by
  rw [binaryValue, eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i+(d-i) = d := by have := Finset.mem_range.mp hi; omega
  have hy' : y^d = y^i*y^(d-i) := by rw [← pow_add, h]
  rw [div_pow, hy']
  field_simp <;> ring

private theorem binaryValue_scale (d : ℕ) (P : Polynomial ℝ) (x y t : ℝ) :
    binaryValue d P (x*t) (y*t) = binaryValue d P x y*t^d := by
  rw [binaryValue, binaryValue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i+(d-i) = d := by have := Finset.mem_range.mp hi; omega
  have ht : t^d = t^i*t^(d-i) := by rw [← pow_add, h]
  rw [mul_pow, mul_pow, ht]
  ring

private theorem binaryValue_bound (d : ℕ) (P : Polynomial ℝ) (x y K T : ℝ)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hx : |x| ≤ T) (hy : |y| ≤ T)
    (hc : ∀ i ≤ d, |P.coeff i| ≤ K) :
    |binaryValue d P x y| ≤ (d+1 : ℝ)*K*T^d := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (d+1), K*T^d := by
      apply Finset.sum_le_sum
      intro i hi
      have hid := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have e : i+(d-i) = d := by omega
      calc
        |P.coeff i*x^i*y^(d-i)| = |P.coeff i| * |x|^i * |y|^(d-i) := by simp only [abs_mul, abs_pow]
        _ ≤ K*T^i*T^(d-i) := mul_le_mul
          (mul_le_mul (hc i hid) (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) hK)
          (pow_le_pow_left₀ (abs_nonneg y) hy _) (by positivity) (by positivity)
        _ = K*T^d := by rw [mul_assoc, ← pow_add, e]
    _ = _ := by simp <;> ring

private theorem integer_value (d : ℕ) (P : Polynomial ℤ) (m n : ℤ) :
    binaryValue d (P.map (Int.castRingHom ℝ)) m n = (binaryValue d P m n : ℤ) := by
  simp [binaryValue, Polynomial.coeff_map]

/-- At least one of 2d+2 successive basis combinations has a nonzero
denominator and nonzero integral homogeneous value. A ratio at infinity
may occur even when the affine restriction has degree smaller than d. -/
private theorem nonzero_sample (d : ℕ) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ d) (p q a b : ℤ) (hdet : p*b-a*q = 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 2*(d : ℤ)+1 ∧ b+k*q ≠ 0 ∧
      binaryValue d P (a+k*p) (b+k*q) ≠ 0 := by
  classical
  let k (i : Fin (d+1)) : ℤ := if b+2*(i.val : ℤ)*q = 0 then 2*i.val+1 else 2*i.val
  have hk (i : Fin (d+1)) : 2*(i.val : ℤ) ≤ k i ∧ k i ≤ 2*i.val+1 := by
    dsimp [k]; split_ifs <;> omega
  have hn (i : Fin (d+1)) : b+k i*q ≠ 0 := by
    dsimp only [k]
    split_ifs with h
    · intro hz
      have hq : q = 0 := by linarith
      simp [hq] at h
      simp [hq, h] at hdet
    · exact h
  let f (i : Fin (d+1)) : ℝ := ((a+k i*p : ℤ) : ℝ)/((b+k i*q : ℤ) : ℝ)
  have hinj : Function.Injective f := by
    intro i j he
    have hni : ((b+k i*q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn i
    have hnj : ((b+k j*q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn j
    have hrel := (div_eq_div_iff hni hnj).1 he
    have hprod : (a+k i*p)*(b+k j*q) = (a+k j*p)*(b+k i*q) := by exact_mod_cast hrel
    have heq : k i = k j := by
      have hh : (k i-k j)*(p*b-a*q) = 0 := by linear_combination hprod
      rw [hdet, mul_one] at hh
      omega
    have hi := hk i
    have hj := hk j
    apply Fin.ext
    omega
  let Q := P.map (Int.castRingHom ℝ)
  have hQ : Q ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 hP
  have hex : ∃ i, Q.eval (f i) ≠ 0 := by
    by_contra! he
    exact hQ (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj he
      (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hdeg)))
  obtain ⟨i, hi⟩ := hex
  have hki := hk i
  have hid := i.isLt
  refine ⟨k i, by omega, by omega, hn i, ?_⟩
  intro hz
  have hn' : ((b+k i*q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn i
  have hzero := integer_value d P (a+k i*p) (b+k i*q)
  rw [hz, Int.cast_zero, binaryValue_eq d _ (Polynomial.natDegree_map_le.trans hdeg) _ _ hn'] at hzero
  exact (mul_ne_zero hi (pow_ne_zero _ hn')) hzero

def scaledCusp (P : Polynomial ℤ) (s z : ℝ) : Polynomial ℝ :=
  (P.map (Int.castRingHom ℝ)).comp (C z+C (s^2)*X)

private theorem combined_coord (a b k t : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (ha : |a| * t ≤ 2) (hb : |b| * t ≤ 2) : |a+k*b| * t ≤ 2*(1+k) := by
  calc
    _ ≤ (|a| + |k*b|)*t := mul_le_mul_of_nonneg_right (abs_add_le _ _) ht
    _ = |a| * t + k*(|b| * t) := by rw [abs_mul, abs_of_nonneg hk]; ring
    _ ≤ 2*(1+k) := by linarith [mul_le_mul_of_nonneg_left hb hk]

/-- L1 before multiplication by R^(-d/2). The left side uses any bound K
on the coefficients of P(z+s²ξ), so a coefficient bound for the whole scaled
bivariate polynomial can be used after specializing the other variable to zero. -/
theorem integralCusp_rigidity (d : ℕ) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ d) (s z K : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hc : ∀ i ≤ d, |(scaledCusp P s z).coeff i| ≤ K) :
    (s*shortestLength s z)^d ≤ (d+1 : ℝ)*K*(4*(d+1 : ℝ))^d := by
  let L := shortestLength s z
  let Q := scaledCusp P s z
  have hL : 0 < L := hs.trans_le (scale_le_shortestLength s z hs hs₁)
  obtain ⟨p, q, a, b, hdet, hp, ha⟩ := inverseLattice_basis s z hs
  obtain ⟨k, hk, hkmax, hn, hv⟩ := nonzero_sample d P hP hdeg p q a b hdet
  let m := a+k*p
  let n := b+k*q
  let x : ℝ := ((m : ℝ)-z*n)/s^2
  let T : ℝ := 4*(d+1 : ℝ)
  have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkmax' : (k : ℝ) ≤ 2*(d : ℝ)+1 := by exact_mod_cast hkmax
  have hT : 2*(1+(k : ℝ)) ≤ T := by dsimp [T]; linarith
  have hc₁ := inverseLength_components s z p q
  have hc₂ := inverseLength_components s z a b
  have hX : |x*(s*L)| ≤ T := by
    have he : x*(s*L) = ((((a : ℝ)-z*b)/s)+(k : ℝ)*(((p : ℝ)-z*q)/s))*L := by
      dsimp [x, m, n]; push_cast; field_simp <;> ring
    rw [he, abs_mul, abs_of_pos hL]
    exact (combined_coord _ _ _ L hL.le hk'
      ((mul_le_mul_of_nonneg_right hc₂.1 hL.le).trans ha)
      ((mul_le_mul_of_nonneg_right hc₁.1 hL.le).trans hp)).trans hT
  have hY : |(n : ℝ)*(s*L)| ≤ T := by
    have he : (n : ℝ)*(s*L) = (((b : ℝ)*s)+(k : ℝ)*((q : ℝ)*s))*L := by
      dsimp [n]; push_cast; ring
    rw [he, abs_mul, abs_of_pos hL]
    exact (combined_coord _ _ _ L hL.le hk'
      ((mul_le_mul_of_nonneg_right hc₂.2 hL.le).trans ha)
      ((mul_le_mul_of_nonneg_right hc₁.2 hL.le).trans hp)).trans hT
  have hK : 0 ≤ K := (abs_nonneg _).trans (hc 0 (Nat.zero_le _))
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hlin : (C z+C (s^2)*X : Polynomial ℝ).natDegree ≤ 1 := by
    rw [natDegree_C_add]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hQdeg : Q.natDegree ≤ d := Polynomial.natDegree_comp_le.trans
    (by simpa using Nat.mul_le_mul (Polynomial.natDegree_map_le.trans hdeg) hlin)
  have hval : binaryValue d Q x n = (binaryValue d P m n : ℤ) := by
    rw [← integer_value, binaryValue_eq d Q hQdeg _ _ hnr,
      binaryValue_eq d _ (Polynomial.natDegree_map_le.trans hdeg) _ _ hnr]
    have hz : z+s^2*(x/n) = (m : ℝ)/n := by dsimp [x]; field_simp <;> ring
    simp only [Q, scaledCusp, eval_comp, eval_add, eval_C, eval_mul, eval_X, hz]
  have hone : (1 : ℝ) ≤ |binaryValue d Q x n| := by
    rw [hval]
    exact_mod_cast Int.one_le_abs hv
  have hscale : 0 < s*L := mul_pos hs hL
  calc
    (s*L)^d ≤ |binaryValue d Q x n| * (s*L)^d := le_mul_of_one_le_left (pow_nonneg hscale.le d) hone
    _ = |binaryValue d Q (x*(s*L)) ((n : ℝ)*(s*L))| := by
      rw [binaryValue_scale, abs_mul, abs_of_nonneg (pow_nonneg hscale.le d)]
    _ ≤ _ := binaryValue_bound d Q _ _ K T hK (by dsimp [T]; positivity) hX hY hc

/-- The actual change of variables before dividing by (√R)^d. The
outer indeterminate is the normal direction, the inner one the tangent. -/
def scaledEquation (s z h : ℝ) : P0365Subquarter.SourcePolynomial →+* Polynomial (Polynomial ℝ) :=
  let w : Polynomial ℝ := C z + C (s^2)*X
  MvPolynomial.eval₂Hom (C.comp (C.comp (Int.castRingHom ℝ)))
    ![C (w^2), C (w^3) + C (C h)*X]

theorem scaledEquation_restriction (F : P0365Subquarter.SourcePolynomial) (s z h : ℝ) :
    ((scaledEquation s z h) F).coeff 0 = scaledCusp (cuspRestriction F) s z := by
  let left := (evalRingHom (0 : Polynomial ℝ)).comp (scaledEquation s z h)
  let right := (compRingHom (C z+C (s^2)*X)).comp
    ((mapRingHom (Int.castRingHom ℝ)).comp (cuspRestriction (k := ℤ)))
  have e : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [left, right, scaledEquation, cuspRestriction]
    · intro i
      fin_cases i <;> simp [left, right, scaledEquation, cuspRestriction]
  rw [coeff_zero_eq_eval_zero]
  exact DFunLike.congr_fun e F

def normalizedEquation (F : P0365Subquarter.SourcePolynomial) (D : ℕ) (R Δ y h : ℝ) :
    Polynomial (Polynomial ℝ) :=
  C (C (((Real.sqrt R)^D)⁻¹)) * scaledEquation (Real.sqrt (R*Δ)) (R*y) h F

/-- L1 for an integral equation with nonzero cusp restriction. In the application h=R³/X.
K bounds the coefficients of the section of the very same normalized
polynomial at normal coordinate zero, which suffices for its full norm. -/
theorem normalized_cusp_rigidity (F : P0365Subquarter.SourcePolynomial)
    (hP : cuspRestriction F ≠ 0)
    (r q : ℕ) (hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
    (R Δ y h K : ℝ) (hR : 0 < R) (hΔ : 0 < Δ) (hsmall : R*Δ ≤ 1)
    (hc : ∀ i ≤ 2*r+3*q, |((normalizedEquation F (2*r+3*q) R Δ y h).coeff 0).coeff i| ≤ K) :
    (Real.sqrt Δ * shortestLength (Real.sqrt (R*Δ)) (R*y))^(2*r+3*q) ≤
      ((2*r+3*q : ℕ)+1 : ℝ)*K*(4*((2*r+3*q : ℕ)+1 : ℝ))^(2*r+3*q) := by
  let D := 2*r+3*q
  let s := Real.sqrt (R*Δ)
  have hs' : 0 < s := Real.sqrt_pos.2 (mul_pos hR hΔ)
  have hs₁ : s ≤ 1 := (sq_le_sq₀ hs'.le zero_le_one).1 (by
    change Real.sqrt (R*Δ)^2 ≤ _
    rw [Real.sq_sqrt (mul_nonneg hR.le hΔ.le)]; linarith)
  have ht : 0 < (Real.sqrt R)^D := pow_pos (Real.sqrt_pos.2 hR) _
  have hbound (i : ℕ) (hi : i ≤ D) :
      |(scaledCusp (cuspRestriction F) s (R*y)).coeff i| ≤ K*(Real.sqrt R)^D := by
    have hci := hc i hi
    change |((normalizedEquation F D R Δ y h).coeff 0).coeff i| ≤ K at hci
    simp only [normalizedEquation, coeff_C_mul, scaledEquation_restriction, abs_mul, abs_inv,
      abs_of_pos ht] at hci
    exact (div_le_iff₀ ht).mp (by simpa only [div_eq_inv_mul] using hci)
  have hrig := integralCusp_rigidity D _ hP
    (cuspRestriction_degree F r q hsupp) s (R*y) _ hs' hs₁ hbound
  let L := shortestLength s (R*y)
  apply (mul_le_mul_iff_of_pos_right ht).mp
  calc
    (Real.sqrt Δ*L)^D*(Real.sqrt R)^D = (s*L)^D := by rw [← mul_pow]; dsimp [s]; rw [Real.sqrt_mul hR.le]; ring
    _ ≤ _ := hrig
    _ = _ := by ring

/-- L1 for an occupied integral factor on the original source. -/
theorem occupied_cusp_rigidity (n b d u v : ℕ) (η : ℤ)
    (hs : E365M1.OrientedSource n b d u v η) (F : P0365Subquarter.SourcePolynomial)
    (hirr : Irreducible (P0365Subquarter.coarseRationalPolynomial F))
    (hF : P0365Subquarter.polynomialValue F (P0365Subquarter.sourcePoint b d u v) = 0)
    (r q : ℕ) (hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
    (R Δ y h K : ℝ) (hR : 0 < R) (hΔ : 0 < Δ) (hsmall : R*Δ ≤ 1)
    (hc : ∀ i ≤ 2*r+3*q, |((normalizedEquation F (2*r+3*q) R Δ y h).coeff 0).coeff i| ≤ K) :
    (Real.sqrt Δ * shortestLength (Real.sqrt (R*Δ)) (R*y))^(2*r+3*q) ≤
      ((2*r+3*q : ℕ)+1 : ℝ)*K*(4*((2*r+3*q : ℕ)+1 : ℝ))^(2*r+3*q) :=
  normalized_cusp_rigidity F (occupied_cuspRestriction_ne_zero n b d u v η hs F hirr hF)
    r q hsupp R Δ y h K hR hΔ hsmall hc

end
end E365Global
