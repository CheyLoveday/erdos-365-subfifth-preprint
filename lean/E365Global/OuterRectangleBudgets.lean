import E365Global.ProperRectangle

/-! On each exterior profile the mesh is no larger than its value at the
boundary. A finite deficit sum at that boundary gives a linear lower
bound for the distinct-mode weight throughout the profile. -/
namespace E365Global

open P0365Subquarter
noncomputable section
set_option autoImplicit false

private theorem distinct_weight_at_price {n : ℕ} {κ : Type*} [Fintype κ]
    (w : κ → ℝ) (L : ℝ) (r : Fin n → κ) (hr : Function.Injective r) :
    (n : ℝ)*L - (∑ k, max 0 (L-w k)) ≤ ∑ i, w (r i) := by
  classical
  let positivePart (k : κ) := max 0 (L-w k)
  have hsub : (∑ i, positivePart (r i)) ≤ ∑ k, positivePart k := by
    rw [← Finset.sum_image (f := positivePart) (s := Finset.univ) hr.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => le_max_left _ _)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (le_max_right 0 (L-w (r i))))
  rw [Finset.sum_sub_distrib] at hb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  linarith

private theorem scaled_mode_budget {n a c : ℕ} (m m₀ W₀ : ℝ)
    (hm : 0 ≤ m) (hm' : m ≤ m₀) (hm₀ : 0 < m₀)
    (hW₀ : ∀ r : Fin n → Fin c × Fin a, Function.Injective r →
      W₀ ≤ ∑ i, (((r i).2.val : ℝ)*m₀+(r i).1.val)) :
    ∀ r : Fin n → Fin c × Fin a, Function.Injective r →
      m/m₀*W₀ ≤ ∑ i, (((r i).2.val : ℝ)*m+(r i).1.val) := by
  intro r hr
  have hx : 0 ≤ m/m₀ := div_nonneg hm hm₀.le
  have hx' : m/m₀ ≤ 1 := (div_le_iff₀ hm₀).2 (by simpa using hm')
  have heq : m/m₀*m₀ = m := div_mul_cancel₀ _ hm₀.ne'
  calc
    _ ≤ (m/m₀)*(∑ i, (((r i).2.val : ℝ)*m₀+(r i).1.val)) :=
      mul_le_mul_of_nonneg_left (hW₀ r hr) hx
    _ = ∑ i, (m/m₀)*(((r i).2.val : ℝ)*m₀+(r i).1.val) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_add, mul_left_comm, heq]
      exact add_le_add le_rfl (mul_le_of_le_one_left (show 0 ≤ ((r i).1.val : ℝ) by positivity) hx')

private theorem coefficientRows_injective {n a c : ℕ}
    (A : Matrix (Fin c × Fin a) (Fin n) ℂ) (r : Fin n → Fin c × Fin a)
    (h : (A.submatrix r id).det ≠ 0) : Function.Injective r := by
  intro i j hrij
  by_contra hij
  apply h
  apply Matrix.det_zero_of_row_eq hij
  funext k
  simp only [Matrix.submatrix_apply, hrij]

/-- The auxiliary (5,1) rectangle works on the entire lower profile. -/
theorem small_profile_rectangle_budget (ψ : ℝ) (hψ : 0 ≤ ψ) (hlo : ψ ≤ 51/200)
    (y : ℝ) (I J : Fin 12 → ℕ) :
    ∃ W : ℝ,
      (∀ r : Fin 12 → Fin 2 × Fin 14, ((rectangleJetMatrix 5 1 y I J).submatrix r id).det ≠ 0 →
        W ≤ ∑ i : Fin 12, (((r i).2.val : ℝ)*profileM0 ψ+(r i).1.val)) ∧
      clearingExponent 12 5 1 ψ - W ≤ (66 : ℝ)*(exponent-profileM0 ψ) := by
  let m := profileM0 ψ
  have hm : 0 ≤ m := (profile_bounds ψ hψ (by linarith)).1
  have hm' : m ≤ 113373/640000 := by
    have hh := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ (2/3 : ℝ)-51/200-ψ by linarith)
    unfold m profileM0
    nlinarith only [hh]
  let W := m/(113373/640000)*(6341547/640000)
  have hendpoint : ∀ r : Fin 12 → Fin 2 × Fin 14, Function.Injective r →
      (6341547/640000 : ℝ) ≤ ∑ i, (((r i).2.val : ℝ)*(113373/640000)+(r i).1.val) := by
    intro r hr
    have h := distinct_weight_at_price (fun e : Fin 2 × Fin 14 =>
      (e.2.val : ℝ)*(113373/640000)+e.1.val) (113373/80000) r hr
    have ht : (∑ e : Fin 2 × Fin 14,
        max 0 ((113373/80000 : ℝ)-((e.2.val : ℝ)*(113373/640000)+e.1.val))) = 4542261/640000 := by
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, max_def]
    rw [ht] at h
    convert h using 1 <;> norm_num
  refine ⟨W,fun r hr => scaled_mode_budget m (113373/640000) (6341547/640000)
    hm hm' (by positivity) hendpoint r (coefficientRows_injective _ _ hr),?_⟩
  change clearingExponent 12 5 1 ψ - W ≤ 66*(exponent-m)
  dsimp [W]
  unfold clearingExponent exponent
  norm_num
  linarith only [hlo,hm']

/-- The auxiliary (1,4) rectangle works on the entire upper profile. -/
theorem large_profile_rectangle_budget (ψ : ℝ) (hhi : 463/1000 ≤ ψ) (hψ : ψ ≤ 2/3)
    (y : ℝ) (I J : Fin 10 → ℕ) :
    ∃ W : ℝ,
      (∀ r : Fin 10 → Fin 5 × Fin 15, ((rectangleJetMatrix 1 4 y I J).submatrix r id).det ≠ 0 →
        W ≤ ∑ i : Fin 10, (((r i).2.val : ℝ)*profileM0 ψ+(r i).1.val)) ∧
      clearingExponent 10 1 4 ψ - W ≤ (45 : ℝ)*(exponent-profileM0 ψ) := by
  let m := profileM0 ψ
  have hm : 0 ≤ m := (profile_bounds ψ (by linarith) hψ).1
  have hm' : m ≤ 2546037/16000000 := by
    have hh := mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ ψ+463/1000-(2/3 : ℝ) by linarith)
    unfold m profileM0
    nlinarith only [hh]
  let W := m/(2546037/16000000)*(105835073/16000000)
  have hendpoint : ∀ r : Fin 10 → Fin 5 × Fin 15, Function.Injective r →
      (105835073/16000000 : ℝ) ≤ ∑ i, (((r i).2.val : ℝ)*(2546037/16000000)+(r i).1.val) := by
    intro r hr
    have h := distinct_weight_at_price (fun e : Fin 5 × Fin 15 =>
      (e.2.val : ℝ)*(2546037/16000000)+e.1.val) (18546037/16000000) r hr
    have ht : (∑ e : Fin 5 × Fin 15,
        max 0 ((18546037/16000000 : ℝ)-((e.2.val : ℝ)*(2546037/16000000)+e.1.val))) = 79625297/16000000 := by
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, max_def]
    rw [ht] at h
    convert h using 1 <;> norm_num
  refine ⟨W,fun r hr => scaled_mode_budget m (2546037/16000000) (105835073/16000000)
    hm hm' (by positivity) hendpoint r (coefficientRows_injective _ _ hr),?_⟩
  change clearingExponent 10 1 4 ψ - W ≤ 45*(exponent-m)
  dsimp [W]
  unfold clearingExponent exponent
  norm_num
  linarith only [hhi,hm']

end
end E365Global
