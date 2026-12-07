import E365Global.Targets
import E365Global.IndependentAlternant
import E365Global.RankAtPrimeScale
import E365Global.ChartBounds
import E365Global.CoeffBounds
import E365Global.SupportBounds

/-! The proper rectangle has its own full-height minor, without a shift
quotient. The modular comparison uses the original integer rectangle. -/
namespace E365Global
open P0365Subquarter
noncomputable section
set_option autoImplicit false

def rectangleJetMatrix {n : ℕ} (a c : ℕ) (y : ℝ) (I J : Fin n → ℕ) :
    Matrix (Fin (c+1) × Fin (2*a+3*c+1)) (Fin n) ℂ :=
  rectangleCoefficients (2*a+3*c+1) (c+1) (fun j => originalSection y (I j) (J j))

/-- The analytic determinant estimate keeps the independence condition on
the actual Taylor coefficient columns. -/
theorem proper_rectangle_analytic {n : ℕ} (a c : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X R y m W : ℝ) (b d u v I J : Fin n → ℕ),
      let t := X^(-m)
      let h := R^3*X⁻¹
      let A := rectangleJetMatrix a c y I J
      1 ≤ X → 0 < R → |y| ≤ 2 → (∀ j, I j ≤ a) → (∀ j, J j ≤ c) →
      (∀ i, |sourceChart (sourcePoint (b i) (d i) (u i) (v i)) R t y h 0| ≤ 8) →
      (∀ i, |sourceChart (sourcePoint (b i) (d i) (u i) (v i)) R t y h 1| ≤ 64) →
      (∀ r : Fin n → Fin (c+1) × Fin (2*a+3*c+1),
        (A.submatrix r id).det ≠ 0 → W ≤ ∑ i : Fin n, (((r i).2.val : ℝ)*m+(r i).1.val)) →
      ‖(E365M1.scaledRectangleMatrix (R : ℂ) b d u v I J).det‖ ≤ K*X^(-W) := by
  let A₀ := sectionCoeffBound (2*a+3*c+1) (c+1) a c
  let B₀ := (8 : ℝ)^(2*a+3*c+1)*64^(c+1)
  let K := (Fintype.card (Fin (c+1) × Fin (2*a+3*c+1)) : ℝ)^n *
    (n.factorial : ℝ)^2*(A₀*B₀)^n
  have hA₀ : 0 < A₀ := sectionCoeffBound_pos _ _ _ _
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro X R y m W b d u v I J t h A hX hR hy hI hJ hb hd hw
  let V := chartRows (2*a+3*c+1) (c+1) b d u v R t y h
  let weight (e : Fin (c+1) × Fin (2*a+3*c+1)) := (e.2.val : ℝ)*m+e.1.val
  let V' := Matrix.of (fun i e => V i e * ((X^(-weight e) : ℝ) : ℂ))
  have hXp := zero_lt_one.trans_le hX
  have heq : V'*A = E365M1.scaledRectangleMatrix (R : ℂ) b d u v I J := by
    have hM : V'*A = V*scaleModes X weight A := by
      ext i j
      simp [Matrix.mul_apply, V', scaleModes, mul_assoc]
    rw [hM]
    apply original_section_matrix _ _ b d u v I J X m R y hXp hR
    · intro j
      have hs := (scaled_original_section_degrees y t X⁻¹ (Real.rpow_nonneg hXp.le _) (I j) (J j)).1
      change (chartDilation t X⁻¹ (originalSection y (I j) (J j))).natDegree < c+1
      exact hs.trans_lt (Nat.lt_succ_of_le (hJ j))
    · intro j k _
      have hs := (scaled_original_section_degrees y t X⁻¹ (Real.rpow_nonneg hXp.le _) (I j) (J j)).2 k
      have hI' := hI j
      have hJ' := hJ j
      change ((chartDilation t X⁻¹ (originalSection y (I j) (J j))).coeff k).natDegree < 2*a+3*c+1
      exact hs.trans_lt (by omega)
  rw [← heq]
  have hV (i : Fin n) (e : Fin (c+1) × Fin (2*a+3*c+1)) : ‖V' i e‖ ≤ B₀*X^(-weight e) := by
    change ‖V i e * ((X^(-weight e) : ℝ) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hXp.le _)]
    exact mul_le_mul_of_nonneg_right
      (chart_row_entry_bound (2*a+3*c+1) (c+1) b d u v R t y h hb hd i e) (Real.rpow_nonneg hXp.le _)
  have hC (e : Fin (c+1) × Fin (2*a+3*c+1)) (j : Fin n) : ‖A e j‖ ≤ A₀ := by
    change ‖Complex.ofRealHom (((originalSection y (I j) (J j)).coeff e.1).coeff e.2)‖ ≤ _
    simp only [Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
    exact (original_section_coeff_bound _ _ (I j) (J j) e.2 e.1 y hy e.2.isLt.le e.1.isLt.le).trans
      (section_coeff_monotone _ _ (I j) (J j) a c (hI j) (hJ j))
  simpa only [K, Fintype.card_fin] using
    independent_weighted_determinant V' A X A₀ B₀ W hX hA₀.le hB₀.le weight hV hC hw

/-- Every original smooth tuple above the complementary prime scale has
zero full-rectangle determinant once the independent Taylor budget holds.
The column balance is the exact sum identity for a full rectangle. -/
theorem proper_rectangle_rank_loss {n : ℕ} (hn : 2 ≤ n) (a c : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ (X B E ψ δ W : ℝ) (j p : ℕ) (F : SourcePolynomial)
      (k b d u v I J : Fin n → ℕ),
      let m := profileM0 ψ
      let M := roundedHeight X ψ δ
      let A := rectangleJetMatrix a c (angularSeed M j false) I J
      X₀ ≤ X → 0 < B → 0 < E → B*E = X^ψ → 0 ≤ ψ → ψ ≤ 2/3 → 0 ≤ δ →
      j ∈ Finset.range (3*M+1) → p.Prime →
      (∀ i, I i ≤ a) → (∀ i, J i ≤ c) →
      (∑ i, 2*(2*I i+3*J i)) = (2*a+3*c)*n →
      (∀ i, PairSource (k i) (b i) (d i) (u i) (v i)) →
      (∀ i, actualRealBox X B E (k i) (b i) (d i)) →
      (∀ i, actualDirectInterval ((B/E)*E365M1.gridLeft M j) M (b i) (d i)) →
      (∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
      (∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p) →
      (∀ i i', sourceReduction (b i) (d i) (u i) (v i) p = sourceReduction (b i') (d i') (u i') (v i') p) →
      (∀ r : Fin n → Fin (c+1) × Fin (2*a+3*c+1),
        (A.submatrix r id).det ≠ 0 → W ≤ ∑ i : Fin n, (((r i).2.val : ℝ)*m+(r i).1.val)) →
      clearingExponent n a c ψ - W ≤ (n.choose 2 : ℝ)*(exponent-m) →
      X^(exponent-m+γ) ≤ p →
      (Matrix.of fun i i' => E365M1.rectangleRow a c (b i) (d i) (u i) (v i) (I i') (J i')).det = 0 := by
  obtain ⟨K,hK,hA⟩ := proper_rectangle_analytic (n := n) a c
  let C := ((2 : ℝ)^(a+c))^n*K
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨X₀,hX₀,hthreshold⟩ := prime_power_above_scaled_threshold C γ hC hγ
  refine ⟨X₀,hX₀,?_⟩
  intro X B E ψ δ W j p F k b d u v I J m M A hX hB hE hBE hψ hψ' hδ hj hp hI hJ
    hbalance hs hb hinterval hval hgood hlabel hw hbudget hprime
  let R := Real.sqrt (B/E)
  let t := X^(-m)
  let h := R^3*X⁻¹
  let y := angularSeed M j false
  let Z : ℂ := Real.sqrt R
  have hX1 := hX₀.trans hX
  have hXp := zero_lt_one.trans_le hX1
  have hR : 0 < R := Real.sqrt_pos.2 (div_pos hB hE)
  have hR2 : R^2 = B/E := Real.sq_sqrt (div_nonneg hB.le hE.le)
  have ht : 0 < t := Real.rpow_pos_of_pos hXp _
  obtain ⟨hM₁,hMlo,_⟩ := rounded_height_bounds X ψ δ hX1 hψ hψ' hδ
  have hM : 0 < M := by exact_mod_cast (show (0 : ℝ) < M by linarith)
  have hmesh : 1 ≤ (M : ℝ)*t := by
    have hmin : X^m ≤ (M : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hX1 (by
        change m ≤ (1+δ)*m
        have hm : 0 ≤ m := (profile_bounds ψ hψ hψ').1
        nlinarith only [mul_nonneg hδ hm])).trans hMlo
    have hm := mul_le_mul_of_nonneg_right hmin ht.le
    simpa only [t, ← Real.rpow_add hXp, add_neg_cancel, Real.rpow_zero] using hm
  have hchart (i : Fin n) := original_grid_chart_bounds X B E R t M j (k i) (b i) (d i) (u i) (v i)
    hXp hB hE hR hR2 ht hM hmesh hj (hs i) (hb i) (hinterval i) false
  have hy : |y| ≤ 2 := (hchart ⟨0,by omega⟩).1
  have hdet := hA X R y m W b d u v I J hX1 hR hy hI hJ
    (fun i => (hchart i).2.1) (fun i => (hchart i).2.2) hw
  have hclear := original_tuple_clearing a c k b d u v X B E ψ R hXp hB hE hR hBE hR2 hs hb
  have hz2 : Z^2 = (R : ℂ) := by dsimp [Z]; exact_mod_cast Real.sq_sqrt hR.le
  have hcprod : (∏ i, (R : ℂ)^(2*I i+3*J i)) = (Z^(2*a+3*c))^n := by
    rw [← hz2]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, hbalance]
  have hN : 0 < n.choose 2 := Nat.choose_pos hn
  have hN' : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmρ : 0 ≤ exponent-m := by
    have hm := (profile_bounds ψ hψ hψ').2.1
    unfold exponent
    linarith
  have hsmall := hthreshold (n.choose 2) X ((n.choose 2 : ℝ)*(exponent-m)) 1 0 (p : ℝ) hN hX zero_lt_one (by
    rw [neg_zero, zero_div, Real.one_rpow, mul_one, mul_div_cancel_left₀ _ hN',
      max_eq_right hmρ, max_eq_right (Real.one_le_rpow hX1 hmρ), ← Real.rpow_add hXp, add_comm γ]
    exact hprime)
  apply E365M1.smooth_scaled_rectangle_minor_vanishes (by omega) F p a c hp (R : ℂ)
    (by exact_mod_cast hR.ne') b d u v I J hI hJ (fun i => (hs i).2.1) (fun i => (hs i).2.2.1)
    hval hgood hlabel
  rw [← norm_mul, hcprod]
  calc
    _ ≤ (((2 : ℝ)^(a+c))^n*X^(clearingExponent n a c ψ))*(K*X^(-W)) :=
      mul_le_mul hclear hdet (norm_nonneg _) (by positivity)
    _ = C*X^(clearingExponent n a c ψ-W) := by
      rw [sub_eq_add_neg, Real.rpow_add hXp]
      dsimp [C]
      ring
    _ ≤ C*X^((n.choose 2 : ℝ)*(exponent-m)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hbudget) hC.le
    _ < _ := by simpa only [neg_zero, Real.one_rpow, mul_one] using hsmall

end
end E365Global
