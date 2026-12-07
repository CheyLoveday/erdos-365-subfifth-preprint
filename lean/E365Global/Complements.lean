import E365Global.Aggregation
import PaperProofs.ResidualProfiles
import PaperProofs.SmallKernelScale
import PaperProofs.SmallMultipliers

/-!
M1.02: the original Pell and Thue complement counts apply at the M1 cutoff.
The residual profile proof is adapted from the frozen Subquarter proof with
the M1 cutoff in place of the published exponent.
-/

namespace E365Global
open P0365Subquarter
noncomputable section

def productCutoff : ℝ := 792193 / 3973536

theorem residual_compact_profile :
    ∃ X₀ : ℝ, 32 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ B E : ℝ, 0 < B → 0 < E →
      ∀ n b d u v : ℕ, PairSource n b d u v → actualRealBox X B E n b d →
        X^productCutoff < (b*d : ℝ) → X^productCutoff < (u*v : ℝ) →
        ∃ ψ : ℝ, B*E = X^ψ ∧ productCutoff/2 ≤ ψ ∧
          ψ ≤ (2/3)*(1-productCutoff/2) ∧ productCutoff/2 ≤ 1-(3/2)*ψ ∧
          (9/32)*productCutoff^2 ≤ profileM0 ψ := by
  have ht : 0<productCutoff := by norm_num [productCutoff]
  let A : ℝ := 2*Real.log 4/productCutoff
  refine ⟨max 32 (Real.exp A),le_max_left _ _,?_⟩
  intro X hX B E hB hE n b d u v hs hbox hbd hq
  have hX₃₂ : 32≤X := (le_max_left _ _).trans hX
  have hX₁ : 1≤X := by linarith
  have hXp : 0<X := by linarith
  have hlog : 0<Real.log X := Real.log_pos (by linarith)
  have hA : A≤Real.log X := by
    have hh := Real.log_le_log (Real.exp_pos A) ((le_max_right _ _).trans hX)
    simpa only [Real.log_exp] using hh
  have h₄ : Real.log 4≤(productCutoff/2)*Real.log X := by
    have hh := (div_le_iff₀ ht).mp hA
    nlinarith only [hh]
  have h₆ : Real.log 6≤productCutoff*Real.log X := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<6) (by norm_num : (6:ℝ)≤4^2)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  let P : ℝ := B*E
  let Q : ℝ := (u*v:ℝ)
  have hP : 0<P := mul_pos hB hE
  have hu : (0:ℝ)<u := by exact_mod_cast hs.2.2.1
  have hv : (0:ℝ)<v := by exact_mod_cast hs.2.2.2.1
  have hQ : 0<Q := mul_pos hu hv
  have hb : (0:ℝ)<b := by exact_mod_cast hs.1
  have hd : (0:ℝ)<d := by exact_mod_cast hs.2.1
  obtain ⟨hbd',hqP⟩ := actual_box_product_bounds X B E hX₁ hB hE n b d u v hs hbox
  have hbdlog := Real.log_lt_log (Real.rpow_pos_of_pos hXp productCutoff) hbd
  rw [Real.log_rpow hXp] at hbdlog
  have hbdlog' := Real.log_le_log (mul_pos hb hd) hbd'
  change Real.log (b*d:ℝ)≤Real.log (4*P) at hbdlog'
  rw [Real.log_mul (by norm_num : (4:ℝ)≠0) hP.ne'] at hbdlog'
  have hqlog := Real.log_lt_log (Real.rpow_pos_of_pos hXp productCutoff) hq
  rw [Real.log_rpow hXp] at hqlog
  change productCutoff*Real.log X<Real.log Q at hqlog
  have hprodlog := Real.log_le_log (by positivity : 0<Q^2*P^3) hqP
  have hlogQP : Real.log (Q^2*P^3)=2*Real.log Q+3*Real.log P := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    norm_num
  have hlogX : Real.log (6*X^2)=Real.log 6+2*Real.log X := by
    rw [Real.log_mul (by norm_num : (6:ℝ)≠0) (by positivity),Real.log_pow]
    norm_num
  rw [hlogQP,hlogX] at hprodlog
  let ψ : ℝ := Real.log P/Real.log X
  have hψlo : productCutoff/2≤ψ := by
    apply (le_div_iff₀ hlog).mpr
    linarith
  have hψhi : ψ≤(2/3)*(1-productCutoff/2) := by
    apply (div_le_iff₀ hlog).mpr
    nlinarith only [hqlog,hprodlog,h₆]
  have hqlo : productCutoff/2≤1-(3/2)*ψ := by linarith
  have hm := mul_le_mul hψlo hqlo (by positivity : (0:ℝ)≤productCutoff/2)
    (le_trans (by positivity : (0:ℝ)≤productCutoff/2) hψlo)
  refine ⟨ψ,?_,hψlo,hψhi,hqlo,?_⟩
  · rw [Real.rpow_def_of_pos hXp]
    have he : Real.log X*ψ=Real.log P := by
      dsimp [ψ]
      field_simp
    rw [he,Real.exp_log hP]
  · dsimp [profileM0]
    nlinarith only [hm]


/-- The surviving actual starts all satisfy both strict product guards.
The profile parameters come from their dyadic box, with one uniform bound. -/
def CompactResidualBoxCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ K : ℝ, 32 ≤ X₀ ∧ 0 < K ∧
    ∀ X B E ψ : ℝ, X₀ ≤ X → 0 < B → 0 < E → B*E = X^ψ →
      productCutoff/2 ≤ ψ → productCutoff/2 ≤ 1-(3/2)*ψ →
      ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
        (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
        (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
        (∀ n ∈ S, X^productCutoff < (b n*d n : ℝ) ∧ X^productCutoff < (u n*v n : ℝ)) →
        (S.card : ℝ) ≤ K*X^(exponent+ε)

theorem boxCount_iff_compactResidual (hThue : StewartPrimitiveThue) :
    BoxCount ↔ CompactResidualBoxCount := by
  constructor
  · intro h ε hε
    obtain ⟨X₀, K, hX₀, hK, h⟩ := h ε hε
    exact ⟨X₀, K, hX₀, hK, fun X B E _ hX hB hE _ _ _ S b d u v hs hb _ =>
      h X B E hX hB hE S b d u v hs hb⟩
  · intro hres ε hε
    obtain ⟨Xr, Kr, hXr, hKr, hres⟩ := hres ε hε
    obtain ⟨Xp, hXp, hprofile⟩ := E365Global.residual_compact_profile
    obtain ⟨Kk, hKk, hkernel⟩ := original_small_kernel_subpower ε hε
    obtain ⟨Ku, hKu, hmult⟩ := original_small_multiplier_subpower hThue ε hε
    refine ⟨max Xr Xp, Kk+Ku+Kr, hXr.trans (le_max_left _ _), by positivity, ?_⟩
    intro X B E hX hB hE S b d u v hs hbox
    have hXr' : Xr ≤ X := (le_max_left _ _).trans hX
    have hXp' : Xp ≤ X := (le_max_right _ _).trans hX
    have hX32 : 32 ≤ X := hXr.trans hXr'
    have hX1 : 1 ≤ X := by linarith
    have hX0 : 0 < X := by linarith
    let Y := X^productCutoff
    have hY : 0 ≤ Y := Real.rpow_nonneg hX0.le _
    have hYX : Y ≤ 4*X := calc
      _ ≤ X^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [productCutoff])
      _ = X := Real.rpow_one _
      _ ≤ 4*X := by linarith
    have hyθ : Y*X^ε ≤ X^(exponent+ε) := by
      dsimp [Y]
      rw [← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num [productCutoff, exponent])
    let Sk := S.filter (fun n => (b n*d n : ℝ) ≤ Y)
    let Su := S.filter (fun n => (u n*v n : ℝ) ≤ Y)
    let Sr := S.filter (fun n => Y < (b n*d n : ℝ) ∧ Y < (u n*v n : ℝ))
    have hk : (Sk.card : ℝ) ≤ Kk*X^(exponent+ε) := by
      have hc := hkernel X Y hX32 hY Sk (by
        intro n hn
        obtain ⟨hn, hbd⟩ := Finset.mem_filter.mp hn
        exact ⟨(hbox n hn).2.1, b n, d n, u n, v n, hs n hn, hbd⟩)
      calc
        _ ≤ Kk*Y*X^ε := hc
        _ = Kk*(Y*X^ε) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hyθ hKk.le
    have hu : (Su.card : ℝ) ≤ Ku*X^(exponent+ε) := by
      have hc := hmult X Y hX32 hY hYX Su (by
        intro n hn
        obtain ⟨hn, huv⟩ := Finset.mem_filter.mp hn
        exact ⟨b n, d n, u n, v n, hs n hn, huv⟩)
      calc
        _ ≤ Ku*Y*X^ε := hc
        _ = Ku*(Y*X^ε) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hyθ hKu.le
    have hr : (Sr.card : ℝ) ≤ Kr*X^(exponent+ε) := by
      rcases Sr.eq_empty_or_nonempty with h | ⟨n, hn⟩
      · simp only [h, Finset.card_empty, Nat.cast_zero]
        positivity
      · obtain ⟨hnS, hbd, huv⟩ := Finset.mem_filter.mp hn
        obtain ⟨ψ, hBE, hψ, _, hQ, _⟩ :=
          hprofile X hXp' B E hB hE n (b n) (d n) (u n) (v n) (hs n hnS) (hbox n hnS)
            hbd huv
        exact hres X B E ψ hXr' hB hE hBE hψ hQ Sr b d u v
          (fun n hn => hs n (Finset.mem_filter.mp hn).1)
          (fun n hn => hbox n (Finset.mem_filter.mp hn).1)
          (fun _ hn => (Finset.mem_filter.mp hn).2)
    have hcover : S ⊆ (Sk ∪ Su) ∪ Sr := by
      intro n hn
      by_cases hbd : (b n*d n : ℝ) ≤ Y
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hbd⟩))
      by_cases huv : (u n*v n : ℝ) ≤ Y
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, huv⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, lt_of_not_ge hbd, lt_of_not_ge huv⟩)
    have hcard : S.card ≤ Sk.card + Su.card + Sr.card := calc
      _ ≤ ((Sk ∪ Su) ∪ Sr).card := Finset.card_le_card hcover
      _ ≤ (Sk ∪ Su).card + Sr.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hcardR : (S.card : ℝ) ≤ (Sk.card : ℝ) + Su.card + Sr.card := by exact_mod_cast hcard
    calc
      _ ≤ (Sk.card : ℝ) + Su.card + Sr.card := hcardR
      _ ≤ Kk*X^(exponent+ε) + Ku*X^(exponent+ε) + Kr*X^(exponent+ε) :=
        add_le_add (add_le_add hk hu) hr
      _ = _ := by ring

theorem realCount_of_compactResidual (hThue : StewartPrimitiveThue)
    (h : CompactResidualBoxCount) : RealCount :=
  realCount_of_boxCount ((boxCount_iff_compactResidual hThue).mpr h)

end
end E365Global
