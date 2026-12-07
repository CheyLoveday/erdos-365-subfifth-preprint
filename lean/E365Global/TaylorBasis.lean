import E365Global.ProperRectangle
import E365Global.TaylorBasisCertificate

/-! Exact independent Taylor weights for the (5,4) and (6,3) rectangles
on the middle profile. Each integer basis change is verified by an
identity on selected rows and support comparisons at both mesh endpoints. -/
namespace E365Global

open P0365Subquarter Polynomial
noncomputable section
set_option autoImplicit false

private theorem integer_jet_transport (y : ℝ) (i j p q : ℕ) :
    y^(p+3*q)*(((originalSection y i j).coeff q).coeff p) =
      (integerJetEntry i j p q : ℝ)*y^(2*i+3*j) := by
  let w : Polynomial ℝ := X + C y
  have hsection : originalSection y i j = C (w^(2*i))*(X+C (w^3))^j := by
    have hh : C y + X = w := add_comm _ _
    rw [originalSection,hh,← C_pow,← pow_mul,add_comm (C (w^3)) X]
  have hcoeff : (originalSection y i j).coeff q =
      C (j.choose q : ℝ)*w^(2*i+3*(j-q)) := by
    rw [hsection, coeff_C_mul, coeff_X_add_C_pow, pow_add]
    change w^(2*i)*((w^3)^(j-q)*(j.choose q : Polynomial ℝ)) = _
    simp only [map_natCast,pow_mul]
    rw [show (j.choose q : Polynomial ℝ) = C (j.choose q : ℝ) by simp]
    ring
  rw [hcoeff, coeff_C_mul]
  change y^(p+3*q)*((j.choose q : ℝ)*(((X+C y)^(2*i+3*(j-q))).coeff p)) = _
  rw [coeff_X_add_C_pow]
  simp only [integerJetEntry, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  by_cases hq : q ≤ j
  · by_cases hp : p ≤ 2*i+3*(j-q)
    · have he : (p+3*q)+(2*i+3*(j-q)-p) = 2*i+3*j := by omega
      rw [← he,pow_add y (p+3*q)]
      ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hp)]
      simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hq)]
    simp

private theorem selected_integer_minor_nonzero (a c : ℕ) (y : ℝ) (hy : y ≠ 0)
    (r : Fin ((a+1)*(c+1)) → Fin (c+1) × Fin (2*a+3*c+1))
    (h : ((rectangleJetMatrix a c y (rectIndex₀ c) (rectIndex₁ c)).submatrix r id).det ≠ 0) :
    ((integerJetMatrix a c).submatrix r id).det ≠ 0 := by
  let A : Matrix (Fin ((a+1)*(c+1))) (Fin ((a+1)*(c+1))) ℂ :=
    (rectangleJetMatrix a c y (rectIndex₀ c) (rectIndex₁ c)).submatrix r id
  let J := (integerJetMatrix a c).submatrix r id
  let u (i : Fin ((a+1)*(c+1))) : ℂ := (y : ℂ)^((r i).2.val+3*(r i).1.val)
  let v (j : Fin ((a+1)*(c+1))) : ℂ := (y : ℂ)^(2*rectIndex₀ c j+3*rectIndex₁ c j)
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hn : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ hy')
  have hmat : (Matrix.of fun i j => u i*A i j) =
      (Matrix.of fun i j => v j*((Int.castRingHom ℂ).mapMatrix J) i j) := by
    ext i j
    have hh := integer_jet_transport y (rectIndex₀ c j) (rectIndex₁ c j) (r i).2.val (r i).1.val
    change u i * ((((originalSection y (rectIndex₀ c j) (rectIndex₁ c j)).coeff (r i).1.val).coeff (r i).2.val : ℝ) : ℂ) =
      v j * (integerJetEntry (rectIndex₀ c j) (rectIndex₁ c j) (r i).2.val (r i).1.val : ℂ)
    rw [mul_comm (v j)]
    dsimp [u,v]
    exact_mod_cast hh
  have he := congrArg Matrix.det hmat
  rw [Matrix.det_mul_column, Matrix.det_mul_row, ← RingHom.map_det] at he
  intro hz
  change J.det = 0 at hz
  rw [hz, map_zero,mul_zero] at he
  exact (mul_ne_zero hn h) he

private theorem weight_le_between {a c : ℕ} (e f : Fin c × Fin a) (m : ℝ)
    (hm : 1/7 ≤ m) (hm' : m ≤ 3/16)
    (hlo : meshLower e ≤ meshLower f) (hhi : meshUpper e ≤ meshUpper f) :
    (e.2.val : ℝ)*m+e.1.val ≤ (f.2.val : ℝ)*m+f.1.val := by
  unfold meshLower at hlo
  unfold meshUpper at hhi
  have hL : (e.2.val : ℝ)+7*(e.1.val : ℝ) ≤ f.2.val+7*(f.1.val : ℝ) := by
    exact_mod_cast hlo
  have hU : 3*(e.2.val : ℝ)+16*(e.1.val : ℝ) ≤ 3*(f.2.val : ℝ)+16*(f.1.val : ℝ) := by
    exact_mod_cast hhi
  have ha := mul_nonneg (show 0 ≤ 3-16*m by linarith) (sub_nonneg.mpr hL)
  have hb := mul_nonneg (show 0 ≤ 7*m-1 by linarith) (sub_nonneg.mpr hU)
  nlinarith only [ha,hb]

private theorem weight_of_integer_basis {n a c : ℕ}
    (J : Matrix (Fin c × Fin a) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ)
    (basis : Fin n → Fin c × Fin a) (d : Fin n → ℤ)
    (hd : ∀ i, d i ≠ 0) (hdiagonal : J.submatrix basis id * T = Matrix.diagonal d)
    (hsupp : ∀ e i, (J*T) e i ≠ 0 → meshLower (basis i) ≤ meshLower e ∧ meshUpper (basis i) ≤ meshUpper e)
    (r : Fin n → Fin c × Fin a) (hr : (J.submatrix r id).det ≠ 0)
    (m : ℝ) (hm : 1/7 ≤ m) (hm' : m ≤ 3/16) :
    (∑ i, (((basis i).2.val : ℝ)*m+(basis i).1.val)) ≤ ∑ i, (((r i).2.val : ℝ)*m+(r i).1.val) := by
  classical
  have hT : T.det ≠ 0 := by
    have h := congrArg Matrix.det hdiagonal
    rw [Matrix.det_mul, Matrix.det_diagonal] at h
    intro hz
    rw [hz,mul_zero] at h
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i)) h.symm
  have hsub : (J*T).submatrix r id = J.submatrix r id*T := by
    ext i j
    rfl
  have hnotzero : ((J*T).submatrix r id).det ≠ 0 := by
    rw [hsub,Matrix.det_mul]
    exact mul_ne_zero hr hT
  rw [Matrix.det_apply'] at hnotzero
  obtain ⟨σ,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnotzero
  have hs (i : Fin n) : (J*T) (r (σ i)) i ≠ 0 := by
    intro hz
    apply hn
    have hprod : (∏ j : Fin n, ((J*T).submatrix r id) (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [hprod,mul_zero]
  calc
    _ ≤ ∑ i, (((r (σ i)).2.val : ℝ)*m+(r (σ i)).1.val) :=
      Finset.sum_le_sum (fun i _ => weight_le_between (basis i) (r (σ i)) m hm hm'
        (hsupp _ _ (hs i)).1 (hsupp _ _ (hs i)).2)
    _ = _ := Equiv.sum_comp σ (fun i => ((r i).2.val : ℝ)*m+(r i).1.val)

private theorem basis_facts {n a c : ℕ}
    (J : Matrix (Fin c × Fin a) (Fin n) ℤ) (T : Matrix (Fin n) (Fin n) ℤ)
    (basis : Fin n → Fin c × Fin a) (d : Fin n → ℤ)
    (hdiag : diagonalCheck J T basis d) (hsupp : supportCheck J T basis)
    (hd : ∀ i, d i ≠ 0)
    (r : Fin n → Fin c × Fin a) (hr : (J.submatrix r id).det ≠ 0)
    (m : ℝ) (hm : 1/7 ≤ m) (hm' : m ≤ 3/16) :
    (∑ i, (((basis i).2.val : ℝ)*m+(basis i).1.val)) ≤ ∑ i, (((r i).2.val : ℝ)*m+(r i).1.val) := by
  apply weight_of_integer_basis J T basis d hd (funext fun i => funext fun j => hdiag i j)
    _ r hr m hm hm'
  intro e i h
  constructor
  · exact le_of_not_gt (fun hlt => h (hsupp e i (Or.inl hlt)))
  · exact le_of_not_gt (fun hlt => h (hsupp e i (Or.inr hlt)))

private theorem weight_affine {n a c : ℕ} (basis : Fin n → Fin c × Fin a) (m : ℝ) :
    (∑ i, (((basis i).2.val : ℝ)*m+(basis i).1.val)) =
      ((∑ i, (basis i).2.val : ℕ) : ℝ)*m+((∑ i, (basis i).1.val : ℕ) : ℝ) := by
  simp only [Finset.sum_add_distrib,Finset.sum_mul,Nat.cast_sum]

/-- The full (5,4) Taylor determinant uses weight at least 171m+18. -/
theorem independent_rectangle_54 (y m : ℝ) (hy : y ≠ 0) (hm : 1/7 ≤ m) (hm' : m ≤ 3/16)
    (r : Fin 30 → Fin 5 × Fin 23)
    (hr : ((rectangleJetMatrix 5 4 y (rectIndex₀ 4) (rectIndex₁ 4)).submatrix r id).det ≠ 0) :
    171*m+18 ≤ ∑ i : Fin 30, (((r i).2.val : ℝ)*m+(r i).1.val) := by
  have h := basis_facts (integerJetMatrix 5 4) transform54 basis54 scale54
    basis54_diagonal basis54_support (by decide) r (selected_integer_minor_nonzero 5 4 y hy r hr) m hm hm'
  rw [weight_affine, show (∑ i, (basis54 i).2.val) = 171 by decide,
    show (∑ i, (basis54 i).1.val) = 18 by decide] at h
  exact_mod_cast h

/-- The full (6,3) Taylor determinant uses weight at least 159m+15. -/
theorem independent_rectangle_63 (y m : ℝ) (hy : y ≠ 0) (hm : 1/7 ≤ m) (hm' : m ≤ 3/16)
    (r : Fin 28 → Fin 4 × Fin 22)
    (hr : ((rectangleJetMatrix 6 3 y (rectIndex₀ 3) (rectIndex₁ 3)).submatrix r id).det ≠ 0) :
    159*m+15 ≤ ∑ i : Fin 28, (((r i).2.val : ℝ)*m+(r i).1.val) := by
  have h := basis_facts (integerJetMatrix 6 3) transform63 basis63 scale63
    basis63_diagonal basis63_support (by decide) r (selected_integer_minor_nonzero 6 3 y hy r hr) m hm hm'
  rw [weight_affine, show (∑ i, (basis63 i).2.val) = 159 by decide,
    show (∑ i, (basis63 i).1.val) = 15 by decide] at h
  exact_mod_cast h

theorem independent_profile_budget_54 (ψ : ℝ) :
    clearingExponent 30 5 4 ψ - (171*profileM0 ψ+18) ≤
      (435 : ℝ)*(exponent-profileM0 ψ) := by
  unfold clearingExponent exponent profileM0
  nlinarith only [sq_nonneg (ψ-(94/297 : ℝ))]

theorem independent_profile_budget_63 (ψ : ℝ) :
    clearingExponent 28 6 3 ψ - (159*profileM0 ψ+15) ≤
      (378 : ℝ)*(exponent-profileM0 ψ) := by
  unfold clearingExponent exponent profileM0
  nlinarith only [sq_nonneg (ψ-(713/1971 : ℝ))]

end
end E365Global
