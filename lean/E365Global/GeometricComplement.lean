import E365Global.CompactAssembly
import E365Global.ProperRectangleCount
import E365Global.TaylorBasis
import E365Global.OuterRectangleBudgets

/-! The four proper rectangles pay every complementary occurrence except
graphs of degree at most five. All comparisons use the original interval. -/
namespace E365Global

open P0365Subquarter
noncomputable section
set_option autoImplicit false

/-- The degree-five version of the published signed-level graph count.
This concerns whole occurrences, so its bound has no prime-panel factor. -/
def SmallGraphOccurrenceCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (N : ℕ) (C : ℝ), 0 < C → ∃ X₀ K : ℝ, 32 ≤ X₀ ∧ 0 < K ∧
    ∀ X : ℝ, X₀ ≤ X → ∀ F : SourcePolynomial, Irreducible (coarseRationalPolynomial F) →
      coarseIntegralPrimitive F → (∀ e, |(F.coeff e : ℝ)| ≤ C*X^N) →
      (factorBidegree F).1 ≤ 5 → (factorBidegree F).2 ≤ 5 →
      ((factorBidegree F).1 = 1 ∨ (factorBidegree F).2 = 1) →
      ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
        (∀ i ∈ S, PairSource i (b i) (d i) (u i) (v i)) →
        (∀ i ∈ S, (i : ℝ) ≤ 2*X) →
        (∀ i ∈ S, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
        (S.card : ℝ) ≤ K*X^ε

private theorem label_first (a c : ℕ) (i : Fin ((a+1)*(c+1))) : rectIndex₀ c i ≤ a := by
  have h := (Nat.div_lt_iff_lt_mul (Nat.succ_pos c)).2 i.isLt
  exact Nat.le_of_lt_succ h

private theorem label_second (a c : ℕ) (i : Fin ((a+1)*(c+1))) : rectIndex₁ c i ≤ c :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos c))

private theorem label_inj (a c : ℕ) :
    Function.Injective (fun i : Fin ((a+1)*(c+1)) => (rectIndex₀ c i,rectIndex₁ c i)) := by
  intro i j he
  apply Fin.ext
  have h₀ := congrArg Prod.fst he
  have h₁ := congrArg Prod.snd he
  change i.val/(c+1) = j.val/(c+1) at h₀
  change i.val%(c+1) = j.val%(c+1) at h₁
  rw [← Nat.mod_add_div i.val (c+1), ← Nat.mod_add_div j.val (c+1), h₀,h₁]

/-- Once the signed-level graph bound is supplied, the quantified remainder
on the original compact cover follows from the four determinant comparisons. -/
theorem non_ruling_complement_of_small_graphs (hGraph : SmallGraphOccurrenceCount) :
    CompactNonRulingComplement := by
  intro ε hε
  let γ := ε/4
  let δ := min 1 γ
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hδ : 0 < δ := lt_min zero_lt_one hγ
  have hδγ : δ ≤ γ := min_le_right _ _
  refine ⟨δ,hδ,min_le_left _ _,by dsimp [γ] at hδγ; linarith,?_⟩
  intro D N C hC
  have hN : (0 : ℝ) ≤ N := by positivity
  obtain ⟨Al,Xl,hAl,hXl,low⟩ := charge_proper_rectangle (n := 12) (by decide) 5 1 D N C γ
    hN hC.le hγ (rectIndex₀ 1) (rectIndex₁ 1) (label_first 5 1) (label_second 5 1) (label_inj 5 1) (by decide)
  obtain ⟨Ah,Xh,hAh,hXh,high⟩ := charge_proper_rectangle (n := 10) (by decide) 1 4 D N C γ
    hN hC.le hγ (rectIndex₀ 4) (rectIndex₁ 4) (label_first 1 4) (label_second 1 4) (label_inj 1 4) (by decide)
  obtain ⟨A₅,X₅,hA₅,hX₅,largeFirst⟩ := charge_proper_rectangle (n := 30) (by decide) 5 4 D N C γ
    hN hC.le hγ (rectIndex₀ 4) (rectIndex₁ 4) (label_first 5 4) (label_second 5 4) (label_inj 5 4) (by decide)
  obtain ⟨A₆,X₆,hA₆,hX₆,largeSecond⟩ := charge_proper_rectangle (n := 28) (by decide) 6 3 D N C γ
    hN hC.le hγ (rectIndex₀ 3) (rectIndex₁ 3) (label_first 6 3) (label_second 6 3) (label_inj 6 3) (by decide)
  obtain ⟨Xg,Ag,hXg,hAg,graph⟩ := hGraph (ε/2) (by positivity) N C hC
  let X₀ := max (max Xl Xh) (max (max X₅ X₆) Xg)
  let A := Al+Ah+A₅+A₆+Ag
  refine ⟨X₀,2*A,hXg.trans (le_max_right _ _ |>.trans (le_max_right _ _)),by dsimp [A]; positivity,?_⟩
  intro X B E ψ hX hB hE hBE hψ hQ j F S b d u v M hj hD hir hprim hcoeff hpos hnMiddle hs hb hprod hi hz
  have hXg' : Xg ≤ X := (le_max_right _ _ |>.trans (le_max_right _ _)).trans hX
  have hXl' : Xl ≤ X := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hX
  have hXh' : Xh ≤ X := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hX
  have hX₅' : X₅ ≤ X := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX
  have hX₆' : X₆ ≤ X := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hrho : 0 < productCutoff := by norm_num [productCutoff]
  have hψ0 : 0 ≤ ψ := by linarith
  have hψ2 : ψ ≤ 2/3 := by linarith
  let m := profileM0 ψ
  have hmmax : m ≤ 3/16 := (profile_bounds ψ hψ0 hψ2).2.1
  obtain ⟨hMone,_,hMhi⟩ := rounded_height_bounds X ψ δ hX1 hψ0 hψ2 hδ.le
  have hM : 0 < (M : ℝ) := by linarith
  have hδm : δ*m ≤ γ := by
    have hmul := mul_le_mul_of_nonneg_left (show m ≤ 1 by linarith) hδ.le
    nlinarith only [hmul,hδγ]
  have pay (K β : ℝ) (hK : 0 ≤ K) (hKA : K ≤ A)
      (hβ : β+(1+δ)*m ≤ exponent+ε) (hbound : (S.card : ℝ) ≤ K*X^β) :
      (S.card : ℝ) ≤ 2*A*(X^(exponent+ε)/(M : ℝ)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hM).2
    calc
      _ ≤ (K*X^β)*(2*X^((1+δ)*m)) := mul_le_mul hbound hMhi hM.le (by positivity)
      _ = (2*K)*X^(β+(1+δ)*m) := by rw [Real.rpow_add hX0]; ring
      _ ≤ (2*K)*X^(exponent+ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 hβ) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpayDet : exponent-m+γ+(1+δ)*m ≤ exponent+ε := by
    dsimp [γ] at hδm ⊢
    nlinarith only [hδm,hε]
  have hpayGraph : ε/2+(1+δ)*m ≤ exponent+ε := by
    dsimp [γ] at hδm
    unfold exponent
    nlinarith only [hδm,hmmax,hε]
  let y := angularSeed M j false
  have hy : y ≠ 0 := by
    have hpos : 0 < E365M1.gridLeft M j := by unfold E365M1.gridLeft; positivity
    exact (Real.sqrt_pos.2 hpos).ne'
  have payGraph (h0 : (factorBidegree F).1 ≤ 5) (h1 : (factorBidegree F).2 ≤ 5)
      (h : (factorBidegree F).1 = 1 ∨ (factorBidegree F).2 = 1) :=
    pay Ag (ε/2) hAg.le (by dsimp [A]; linarith) hpayGraph
      (graph X hXg' F hir hprim hcoeff h0 h1 h S b d u v hs (fun n hn => (hb n hn).2.1) hz)
  by_cases hlo : ψ < 51/200
  · by_cases hout : 5 < (factorBidegree F).1 ∨ 1 < (factorBidegree F).2
    · obtain ⟨W,hweights,hbudget⟩ := small_profile_rectangle_budget ψ hψ0 hlo.le y (rectIndex₀ 1) (rectIndex₁ 1)
      exact pay Al _ hAl.le (by dsimp [A]; linarith) hpayDet
        (low X B E ψ δ W j F S b d u v hXl' hB hE hBE hψ0 hψ2 hδ.le hj hD hir
          (fun e => by simpa only [Real.rpow_natCast] using hcoeff e) (hpos 0) hout hweights
          (by exact hbudget) hs hb hi hz)
    · push_neg at hout
      exact payGraph hout.1 (hout.2.trans (by decide)) (Or.inr (by have h := hpos 1; change 0 < (factorBidegree F).2 at h; omega))
  by_cases hhi : 463/1000 < ψ
  · by_cases hout : 1 < (factorBidegree F).1 ∨ 4 < (factorBidegree F).2
    · obtain ⟨W,hweights,hbudget⟩ := large_profile_rectangle_budget ψ hhi.le hψ2 y (rectIndex₀ 4) (rectIndex₁ 4)
      exact pay Ah _ hAh.le (by dsimp [A]; linarith) hpayDet
        (high X B E ψ δ W j F S b d u v hXh' hB hE hBE hψ0 hψ2 hδ.le hj hD hir
          (fun e => by simpa only [Real.rpow_natCast] using hcoeff e) (hpos 0) hout hweights
          (by exact hbudget) hs hb hi hz)
    · push_neg at hout
      exact payGraph (hout.1.trans (by decide)) (hout.2.trans (by decide))
        (Or.inl (by have h := hpos 0; change 0 < (factorBidegree F).1 at h; omega))
  have hm_mid : 1/7 ≤ m := by
    have hmm := (mesh_bounds ψ (le_of_not_gt hlo) (le_of_not_gt hhi)).1
    have he : m = mesh ψ := by unfold m profileM0 mesh; ring
    rw [he]
    linarith
  by_cases ha : 5 < (factorBidegree F).1
  · exact pay A₅ _ hA₅.le (by dsimp [A]; linarith) hpayDet
      (largeFirst X B E ψ δ (171*m+18) j F S b d u v hX₅' hB hE hBE hψ0 hψ2 hδ.le hj hD hir
        (fun e => by simpa only [Real.rpow_natCast] using hcoeff e) (hpos 0) (Or.inl ha)
        (independent_rectangle_54 y m hy hm_mid hmmax) (independent_profile_budget_54 ψ) hs hb hi hz)
  by_cases hc : 3 < (factorBidegree F).2
  · exact pay A₆ _ hA₆.le (by dsimp [A]; linarith) hpayDet
      (largeSecond X B E ψ δ (159*m+15) j F S b d u v hX₆' hB hE hBE hψ0 hψ2 hδ.le hj hD hir
        (fun e => by simpa only [Real.rpow_natCast] using hcoeff e) (hpos 0) (Or.inr hc)
        (independent_rectangle_63 y m hy hm_mid hmmax) (independent_profile_budget_63 ψ) hs hb hi hz)
  apply payGraph (le_of_not_gt ha) (by omega)
  by_contra h
  apply hnMiddle
  refine ⟨le_of_not_gt hlo,le_of_not_gt hhi,?_⟩
  have h0 : 0 < (factorBidegree F).1 := hpos 0
  have h1 : 0 < (factorBidegree F).2 := hpos 1
  generalize hshape : factorBidegree F = degree at h0 h1 ha hc h ⊢
  rcases degree with ⟨r,q⟩
  simp only [Prod.fst,Prod.snd] at h0 h1 ha hc h
  simp [shapes]
  omega

/-- The all-shell count consumes the degree-five signed graph estimate and
Stewart's degree-seventeen primitive signed-level premise. -/
theorem real_count_of_small_graphs (hThue : E365M1.StewartThroughSeventeen)
    (hGraph : SmallGraphOccurrenceCount) : RealCount :=
  real_count_of_non_ruling_complement hThue (non_ruling_complement_of_small_graphs hGraph)

/-- The numerical corollary for the count with a real cutoff. -/
theorem real_count_1994_of_small_graphs (hThue : E365M1.StewartThroughSeventeen)
    (hGraph : SmallGraphOccurrenceCount) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → (PairCount (Nat.floor X) : ℝ) ≤ C*X^(997/5000 : ℝ) := by
  have he : 0 < (997/5000 : ℝ)-exponent := by norm_num [exponent]
  obtain ⟨C,hC,hcount⟩ := real_count_of_small_graphs hThue hGraph _ he
  refine ⟨C,hC,fun X hX => ?_⟩
  have h := hcount X hX
  have hexp : exponent+((997/5000 : ℝ)-exponent) = 997/5000 := by ring
  simpa only [hexp] using h

end
end E365Global
