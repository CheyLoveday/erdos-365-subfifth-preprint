import E365Global.ClassCount
import E365Global.IntervalInventory
import E365Global.ProperRectangle

/-! A vanishing proper rectangle gives a single relation on every source
in a smooth class. Its resultant counts starts on the original assigned
factor, even when that factor splits over an algebraic closure. -/
namespace E365Global

open P0365Subquarter MvPolynomial
noncomputable section
set_option autoImplicit false

private theorem proper_class_count {n : ℕ} (hn : 0 < n) (a c D : ℕ)
    (I J : Fin n → ℕ) (hI : ∀ j, I j ≤ a) (hJ : ∀ j, J j ≤ c)
    (hinj : Function.Injective (fun j => (I j,J j)))
    (F : SourcePolynomial) (hir : Irreducible (coarseRationalPolynomial F)) (hD : F.totalDegree ≤ D)
    (hpos : 0 < (coarseRationalPolynomial F).degreeOf 0)
    (hout : a < (coarseRationalPolynomial F).degreeOf 0 ∨ c < (coarseRationalPolynomial F).degreeOf 1)
    (S : Finset ℕ) (b d u v : ℕ → ℕ)
    (hs : ∀ x ∈ S, PairSource x (b x) (d x) (u x) (v x))
    (hf : ∀ x ∈ S, polynomialValue F (sourcePoint (b x) (d x) (u x) (v x)) = 0)
    (hzero : ∀ k : Fin n → S, (Matrix.of fun i j =>
      E365M1.rectangleRow a c (b (k i)) (d (k i)) (u (k i)) (v (k i)) (I j) (J j)).det = 0) :
    S.card ≤ ((D+a)*(D+c))*D := by
  classical
  let V (i : S) (j : Fin n) : ℤ := E365M1.rectangleRow a c (b i) (d i) (u i) (v i) (I j) (J j)
  let rowSum (i : S) : ℝ := ∑ j : Fin n, |(V i j : ℝ)|
  let L : ℝ := 1 + ∑ i : S, rowSum i
  have hrowNonneg (i : S) : 0 ≤ rowSum i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsumnonneg : 0 ≤ ∑ i : S, rowSum i := Finset.sum_nonneg (fun i _ => hrowNonneg i)
  have hL : 1 ≤ L := le_add_of_nonneg_right hsumnonneg
  have hV (i : S) (j : Fin n) : |(V i j : ℝ)| ≤ L := calc
    _ ≤ rowSum i := Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ s : S, rowSum s := Finset.single_le_sum (f := rowSum)
      (fun k _ => hrowNonneg k) (Finset.mem_univ i)
    _ ≤ L := le_add_of_nonneg_left zero_le_one
  obtain ⟨g,hg,_,heq⟩ := generic_bounded_integer_relation n hn S V L hL hV hzero
  let col (j : Fin n) : Fin 2 →₀ ℕ := Finsupp.single 0 (I j)+Finsupp.single 1 (J j)
  have hcol0 (j : Fin n) : col j 0 = I j := by simp [col]
  have hcol1 (j : Fin n) : col j 1 = J j := by simp [col]
  have hc_inj : Function.Injective col := by
    intro j k hh
    apply hinj
    apply Prod.ext
    · simpa only [hcol0] using DFunLike.congr_fun hh 0
    · simpa only [hcol1] using DFunLike.congr_fun hh 1
  let G := ∑ j, monomial (col j) (g j : ℚ)
  have hcoeff (j : Fin n) : G.coeff (col j) = (g j : ℚ) := by
    simp only [G,coeff_sum,coeff_monomial,hc_inj.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hG : G ≠ 0 := by
    intro hz
    apply hg
    funext j
    have hj := hcoeff j
    rw [hz] at hj
    have h0 : (0 : ℚ) = (g j : ℚ) := by simpa using hj
    exact_mod_cast h0.symm
  have hsupport : G.support ⊆ Finset.univ.image col := by
    intro e he
    by_contra h
    apply (mem_support_iff.mp he)
    unfold G
    simp only [coeff_sum,coeff_monomial]
    exact Finset.sum_eq_zero (fun j _ => if_neg (fun hj =>
      h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)))
  have ha : G.degreeOf 0 ≤ a := degreeOf_le_iff.mpr (by
    intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hsupport he)
    exact (hcol0 j).trans_le (hI j))
  have hc : G.degreeOf 1 ≤ c := degreeOf_le_iff.mpr (by
    intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hsupport he)
    exact (hcol1 j).trans_le (hJ j))
  have hdiv : ¬ coarseRationalPolynomial F ∣ G := by
    rintro ⟨H,he⟩
    have hH : H ≠ 0 := fun h => hG (by rw [he,h,mul_zero])
    rcases hout with hbad | hbad
    · rw [he,degreeOf_mul_eq hir.ne_zero hH] at ha
      omega
    · rw [he,degreeOf_mul_eq hir.ne_zero hH] at hc
      omega
  apply original_sources_on_proper_relation F G a c D hir hD hpos ha hc hdiv S b d u v hs hf
  intro x hx
  apply eval_zero_of_cleared_relation a c (b x) (d x) (u x) (v x)
    (hs x hx).2.1 (hs x hx).2.2.1 col hc_inj
    (fun j => (hcol0 j).trans_le (hI j)) (fun j => (hcol1 j).trans_le (hJ j)) G hsupport
  simp only [hcol0,hcol1,hcoeff]
  exact_mod_cast heq ⟨x,hx⟩

/-- Count all starts on an assigned factor outside the auxiliary rectangle,
at the same prime scale as the full original-row determinant proof. -/
theorem charge_proper_rectangle {n : ℕ} (hn : 2 ≤ n) (a c D : ℕ) (H C γ : ℝ)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hγ : 0 < γ)
    (I J : Fin n → ℕ) (hI : ∀ j, I j ≤ a) (hJ : ∀ j, J j ≤ c)
    (hinj : Function.Injective (fun j => (I j,J j)))
    (hbalance : (∑ j, 2*(2*I j+3*J j)) = (2*a+3*c)*n) :
    ∃ A X₀ : ℝ, 0 < A ∧ 1 ≤ X₀ ∧
      ∀ (X B E ψ δ W : ℝ) (j : ℕ) (F : SourcePolynomial) (S : Finset ℕ) (b d u v : ℕ → ℕ),
        let M := roundedHeight X ψ δ
        let Jm := rectangleJetMatrix a c (angularSeed M j false) I J
        X₀ ≤ X → 0 < B → 0 < E → B*E = X^ψ → 0 ≤ ψ → ψ ≤ 2/3 → 0 ≤ δ →
        j ∈ Finset.range (3*M+1) → F.totalDegree ≤ D → Irreducible (coarseRationalPolynomial F) →
        (∀ e, |(F.coeff e : ℝ)| ≤ C*X^H) →
        0 < (coarseRationalPolynomial F).degreeOf 0 →
        (a < (coarseRationalPolynomial F).degreeOf 0 ∨ c < (coarseRationalPolynomial F).degreeOf 1) →
        (∀ r : Fin n → Fin (c+1) × Fin (2*a+3*c+1), (Jm.submatrix r id).det ≠ 0 →
          W ≤ ∑ i : Fin n, (((r i).2.val : ℝ)*profileM0 ψ+(r i).1.val)) →
        clearingExponent n a c ψ - W ≤ (n.choose 2 : ℝ)*(exponent-profileM0 ψ) →
        (∀ i ∈ S, PairSource i (b i) (d i) (u i) (v i)) →
        (∀ i ∈ S, actualRealBox X B E i (b i) (d i)) →
        (∀ i ∈ S, actualDirectInterval ((B/E)*E365M1.gridLeft M j) M (b i) (d i)) →
        (∀ i ∈ S, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
        (S.card : ℝ) ≤ A*X^(exponent-profileM0 ψ+γ) := by
  classical
  obtain ⟨Xr,hXr,rankLoss⟩ := proper_rectangle_rank_loss hn a c γ hγ
  obtain ⟨A,Xc,hA,hXc,count⟩ := count_factor_of_smooth_class D ((D+a)*(D+c)*D) H C γ hH hC hγ
  refine ⟨A,max Xr Xc,hA,hXr.trans (le_max_left _ _),?_⟩
  intro X B E ψ δ W j F S b d u v M Jm hX hB hE hBE hlo hhi hδ hj hD hir hcoeff hpos hout
    hweights hbudget hs hb hi hval
  have hXr' := (le_max_left Xr Xc).trans hX
  have hXc' := (le_max_right Xr Xc).trans hX
  have hm : profileM0 ψ ≤ 3/16 := (profile_bounds ψ hlo hhi).2.1
  apply count X (X^(exponent-profileM0 ψ+γ)) hXc' (Real.rpow_le_rpow_of_exponent_le (hXr.trans hXr')
    (by unfold exponent; linarith)) F hD hir hcoeff S b d u v hs (fun i hi => (hb i hi).2.1) hval
  intro p hp hscale z
  let T := S.filter (fun i => goodSourcePrime F (b i) (d i) (u i) (v i) p ∧
    sourceReduction (b i) (d i) (u i) (v i) p = z)
  have hT (i : T) := Finset.mem_filter.mp i.property
  apply proper_class_count (by omega : 0 < n) a c D I J hI hJ hinj F hir hD hpos hout T b d u v
    (fun i hi => hs i (hT ⟨i,hi⟩).1) (fun i hi => hval i (hT ⟨i,hi⟩).1)
  intro k
  exact rankLoss X B E ψ δ W j p F (fun i => (k i).val)
    (fun i => b (k i)) (fun i => d (k i)) (fun i => u (k i)) (fun i => v (k i)) I J
    hXr' hB hE hBE hlo hhi hδ hj hp hI hJ hbalance (fun i => hs _ (hT (k i)).1)
    (fun i => hb _ (hT (k i)).1) (fun i => hi _ (hT (k i)).1)
    (fun i => hval _ (hT (k i)).1) (fun i => (hT (k i)).2.1)
    (fun i i' => (hT (k i)).2.2.trans (hT (k i')).2.2.symm) hweights hbudget hscale

end
end E365Global
