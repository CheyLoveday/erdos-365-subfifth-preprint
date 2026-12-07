import E365M1.SameSmoothClassHeight

/-! Transfer reciprocal real estimates to the original integer tuple without
changing the denominators in the smooth-prime hypothesis. -/
namespace E365Global

universe uCol
noncomputable section

private theorem reflected_power (s : ℂ) (hs : s ≠ 0) (a i : ℕ) (hi : i ≤ a) :
    s^i = s^a * (s⁻¹)^(a-i) := by
  have h : s^a = s^i*s^(a-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [h, inv_pow]
  field_simp

def rectangleRowFactor (R : ℂ) (b d u v a c : ℕ) : ℂ :=
  ((b : ℂ)/d/R^2)^a * ((v : ℂ)/u/R^3)^c

/-- Complement both exponents in the same ambient rectangle. The right
side uses reciprocal ratios only for this Archimedean evaluation. -/
theorem reciprocal_rectangle_det {n : ℕ} (R : ℂ) (hR : R ≠ 0) (a c : ℕ)
    (b d u v I J : Fin n → ℕ) (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 < d i)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hI : ∀ j, I j ≤ a) (hJ : ∀ j, J j ≤ c) :
    (E365M1.scaledRectangleMatrix R b d u v I J).det =
      (∏ i, rectangleRowFactor R (b i) (d i) (u i) (v i) a c) *
        (E365M1.scaledRectangleMatrix R⁻¹ d b v u (fun j => a-I j) (fun j => c-J j)).det := by
  classical
  let A := E365M1.scaledRectangleMatrix R⁻¹ d b v u (fun j => a-I j) (fun j => c-J j)
  have he : E365M1.scaledRectangleMatrix R b d u v I J =
      Matrix.of fun i j => rectangleRowFactor R (b i) (d i) (u i) (v i) a c * A i j := by
    ext i j
    have b0 : (b i : ℂ) ≠ 0 := by exact_mod_cast (hb i).ne'
    have d0 : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
    have u0 : (u i : ℂ) ≠ 0 := by exact_mod_cast (hu i).ne'
    have v0 : (v i : ℂ) ≠ 0 := by exact_mod_cast (hv i).ne'
    let s : ℂ := (b i : ℂ)/d i/R^2
    let t : ℂ := (v i : ℂ)/u i/R^3
    have hs : s ≠ 0 := div_ne_zero (div_ne_zero b0 d0) (pow_ne_zero _ hR)
    have ht : t ≠ 0 := div_ne_zero (div_ne_zero v0 u0) (pow_ne_zero _ hR)
    have heS : (d i : ℂ)/b i/R⁻¹^2 = s⁻¹ := by dsimp [s]; field_simp
    have heT : (u i : ℂ)/v i/R⁻¹^3 = t⁻¹ := by dsimp [t]; field_simp
    change s^(I j)*t^(J j) = (s^a*t^c) *
      (((d i : ℂ)/b i/R⁻¹^2)^(a-I j) * ((u i : ℂ)/v i/R⁻¹^3)^(c-J j))
    rw [heS, heT]
    calc
      _ = (s^a*(s⁻¹)^(a-I j))*(t^c*(t⁻¹)^(c-J j)) :=
        congrArg₂ (· * ·) (reflected_power s hs a _ (hI j)) (reflected_power t ht c _ (hJ j))
      _ = _ := by ring
  rw [he, Matrix.det_mul_column]

theorem original_ambient_bound_of_reciprocal {n : ℕ} {κ : Type uCol} (Z : ℂ) (hZ : Z ≠ 0)
    (a c : ℕ) (b d u v : Fin n → ℕ) (col : (Fin n ⊕ κ) → Fin 2 →₀ ℕ)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (ha : ∀ j, col j 0 ≤ a) (hc : ∀ j, col j 1 ≤ c) (T : ℝ)
    (hbound : ∀ e : Equiv.Perm.{uCol+1} (Fin n ⊕ κ),
      ‖(E365M1.scaledRectangleMatrix (Z^2)⁻¹ d b v u
        (fun j => a-col (e (Sum.inl j)) 0) (fun j => c-col (e (Sum.inl j)) 1)).det‖ ≤ T) :
    E365M1.OriginalAmbientAnalyticBound Z b d u v col
      (‖∏ i, rectangleRowFactor (Z^2) (b i) (d i) (u i) (v i) a c‖*T) := by
  intro e
  rw [reciprocal_rectangle_det (Z^2) (pow_ne_zero _ hZ) a c b d u v _ _ hb hd hu hv
    (fun j => ha (e (Sum.inl j))) (fun j => hc (e (Sum.inl j))), norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound e) (norm_nonneg _)

/-- Uniform cost of reflecting a row, in every genuine box, at the
original radius R with R²=B/E. This does not require a good reciprocal prime. -/
theorem reflected_row_cost (X B E R : ℝ) (hE : 0 < E) (hR : 0 < R) (hR2 : R^2 = B/E)
    (n b d u v a c : ℕ) (hs : P0365Subquarter.PairSource n b d u v)
    (hbox : P0365Subquarter.actualRealBox X B E n b d) :
    ‖rectangleRowFactor (R : ℂ) b d u v a c‖ ≤ (2 : ℝ)^a * 4^c := by
  obtain ⟨hb, hd, hu, _, _, _, hn, hg⟩ := hs
  obtain ⟨_, _, _, hbB, hEd, _⟩ := hbox
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  let S := (b : ℝ)/d/R^2
  let T := (v : ℝ)/u/R^3
  have hs0 : 0 ≤ S := by dsimp [S]; positivity
  have ht0 : 0 ≤ T := by dsimp [T]; positivity
  have hs2 : S ≤ 2 := by
    apply (div_le_iff₀ (pow_pos hR 2)).2
    apply (div_le_iff₀ hd').2
    have hBE : R^2*E = B := (eq_div_iff hE.ne').mp hR2
    nlinarith [mul_le_mul_of_nonneg_left hEd (sq_nonneg R)]
  have hone : 1 ≤ b^3*u^2 := Nat.succ_le_of_lt (Nat.mul_pos (pow_pos hb _) (pow_pos hu _))
  have hg' : (d : ℝ)^3*(v : ℝ)^2 ≤ 2*(b : ℝ)^3*(u : ℝ)^2 := by
    exact_mod_cast (show d^3*v^2 ≤ 2*b^3*u^2 by
      calc
        _ = b^3*u^2+1 := hg
        _ ≤ b^3*u^2+(b^3*u^2) := by omega
        _ = _ := by ring)
  have hratio : ((v : ℝ)/u)^2 ≤ 2*((b : ℝ)/d)^3 := by
    rw [div_pow, div_pow, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hu' 2) (pow_pos hd' 3)]
    nlinarith only [hg']
  have ht2 : T^2 ≤ 2*S^3 := calc
    T^2 = ((v : ℝ)/u)^2/R^6 := by simp [T, div_pow, ← pow_mul]
    _ ≤ (2*((b : ℝ)/d)^3)/R^6 := div_le_div_of_nonneg_right hratio (pow_nonneg hR.le _)
    _ = 2*S^3 := by simp [S, div_pow, ← pow_mul, mul_div_assoc]
  have ht4 : T ≤ 4 := by nlinarith [pow_le_pow_left₀ hs0 hs2 3]
  have castS : (b : ℂ)/d/(R : ℂ)^2 = Complex.ofReal S := by push_cast [S] <;> rfl
  have castT : (v : ℂ)/u/(R : ℂ)^3 = Complex.ofReal T := by push_cast [T] <;> rfl
  simp only [rectangleRowFactor, castS, castT, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs0, Real.norm_of_nonneg ht0]
  exact mul_le_mul (pow_le_pow_left₀ hs0 hs2 a) (pow_le_pow_left₀ ht0 ht4 c)
    (pow_nonneg ht0 _) (by positivity)

#print axioms reflected_row_cost

end
end E365Global
