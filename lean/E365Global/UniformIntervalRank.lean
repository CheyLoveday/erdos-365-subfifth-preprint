import E365Global.AnalyticPower
import E365Global.RankAtPrimeScale
import E365Global.RankLayout
import E365Global.ReciprocalRectangle
import E365Global.BoxInventory

/-! Uniform rank loss for original smooth residue classes in all eight
middle-profile shapes. Reciprocal charts are used for real evaluation only. -/
namespace E365Global

open P0365Subquarter
noncomputable section

def integralTangentShift (r q : ℕ) := (rectangle r q).1-r

def integralNormalShift (r q : ℕ) := (rectangle r q).2-q

theorem rank_shape_data (r q : ℕ) (hp : (r,q) ∈ shapes) :
    let A := (rectangle r q).1
    let C := (rectangle r q).2
    let a := integralTangentShift r q
    let c := integralNormalShift r q
    let n := rank r q
    2 ≤ n ∧ a+r = A ∧ c+q = C ∧
      (c+1)*(a+1) = shifts r q ∧ n+(c+1)*(a+1) = (a+r+1)*(c+q+1) := by
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h <;> cases h <;>
    norm_num [rank,shifts,rectangle,integralTangentShift,integralNormalShift]

theorem computed_interval_prime_scale (r q : ℕ) (hp : (r,q) ∈ shapes) (X ψ γ len : ℝ) :
    primeScaleForPower ((rank r q).choose 2) X γ
      (clearingExponent (rank r q) (rectangle r q).1 (rectangle r q).2 ψ +
        ambientArchExponent (rank r q) r q (mesh ψ)) len (↑((2*r+3*q)*shifts r q) : ℝ) =
    intervalPrimeScale X ψ γ (r,q) len := by
  have hN : (((rank r q).choose 2 : ℕ) : ℝ) = rankPairs r q := by
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h <;> cases h <;>
      norm_num [rankPairs,rank,shifts,rectangle,Nat.choose_two_right]
  have hα : (↑((2*r+3*q)*shifts r q) : ℝ)/rankPairs r q = (moment r q : ℝ) := by
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h <;> cases h <;>
      norm_num [rankPairs,rank,shifts,rectangle,moment,Rat.cast_div]
  have hE : clearingExponent (rank r q) (rectangle r q).1 (rectangle r q).2 ψ +
        ambientArchExponent (rank r q) r q (mesh ψ) =
      ambientNumerator r q ψ (Real.sqrt (2*mesh ψ*shifts r q)) := by
    unfold clearingExponent ambientArchExponent ambientNumerator
    push_cast
    ring
  have hbudget : ambientBudget r q ψ - mesh ψ =
      max 0 (ambientNumerator r q ψ (Real.sqrt (2*mesh ψ*shifts r q)) / rankPairs r q) := by
    unfold ambientBudget
    ring
  simp only [primeScaleForPower, intervalPrimeScale, Prod.fst,Prod.snd, hN, hE, neg_div, hα,hbudget]

private def reflectedColumn (A C : ℕ) (e : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (A-e 0) + Finsupp.single 1 (C-e 1)

private theorem reflectedColumn_zero (A C : ℕ) (e : Fin 2 →₀ ℕ) :
    reflectedColumn A C e 0 = A-e 0 := by simp [reflectedColumn]

private theorem reflectedColumn_one (A C : ℕ) (e : Fin 2 →₀ ℕ) :
    reflectedColumn A C e 1 = C-e 1 := by simp [reflectedColumn]

private theorem box_oriented_radius (B E R : ℝ) (hB : 0 < B) (hE : 0 < E)
    (hR : 0 < R) (hR2 : R^2 = B/E) :
    orient (decide (B<E)) R R⁻¹ = boxRootRatio B E := by
  by_cases h : B<E
  · have hratio : B/E ≤ E/B := (div_le_div_iff₀ hE hB).2 (mul_self_le_mul_self hB.le h.le)
    simp only [h, decide_true,orient,ite_true,boxRootRatio,max_eq_right hratio]
    apply (sq_eq_sq₀ (inv_pos.mpr hR).le (Real.sqrt_nonneg _)).1
    rw [inv_pow,hR2,Real.sq_sqrt (by positivity)]
    simp
  · have h' : E ≤ B := le_of_not_gt h
    have hratio : E/B ≤ B/E := (div_le_div_iff₀ hB hE).2 (mul_self_le_mul_self hE.le h')
    simp only [h,decide_false,orient,Bool.false_eq_true,ite_false,boxRootRatio,max_eq_left hratio]
    rw [← hR2,Real.sqrt_sq hR.le]

/-- In a fixed original interval every ordered tuple in the original smooth
class loses rank at every good prime above the interval's lattice scale. -/
theorem uniform_interval_rank_loss (r q : ℕ) (hp : (r,q) ∈ shapes) (γ : ℝ) (hγ : 0 < γ) :
    let n := rank r q
    let a := integralTangentShift r q
    let c := integralNormalShift r q
    ∃ (layout : AmbientRankLayout n a c r q) (X₀ : ℝ), 1 ≤ X₀ ∧
      ∀ (F : SourcePolynomial) (p j : ℕ) (k b d u v : Fin n → ℕ) (X B E ψ δ : ℝ),
        let M := roundedHeight X ψ δ
        let R := boxRootRatio B E
        let len := shortestLength (Real.sqrt (R*X^(-mesh ψ)))
          (R*angularSeed M j (decide (B<E)))
        X₀ ≤ X → 0 < B → 0 < E → B*E = X^ψ → 0 ≤ δ →
        51/200 ≤ ψ → ψ ≤ 463/1000 → j ∈ Finset.range (3*M+1) →
        Irreducible (coarseRationalPolynomial F) → coarseIntegralPrimitive F → p.Prime →
        (∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) →
        (∀ i, PairSource (k i) (b i) (d i) (u i) (v i)) →
        (∀ i, actualRealBox X B E (k i) (b i) (d i)) →
        (∀ i, actualDirectInterval ((B/E)*E365M1.gridLeft M j) M (b i) (d i)) →
        (∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
        (∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p) →
        (∀ i i', sourceReduction (b i) (d i) (u i) (v i) p =
          sourceReduction (b i') (d i') (u i') (v i') p) →
        intervalPrimeScale X ψ γ (r,q) len ≤ p →
        ∀ cols : Fin n → Fin n ⊕ IntegralShiftIndex a c, Function.Injective cols →
          ((E365M1.clearedAmbientRows (a+r) (c+q) b d u v layout.col).submatrix id cols).det = 0 := by
  classical
  intro n a c
  let A := (rectangle r q).1
  let C := (rectangle r q).2
  have ⟨hn,ha,hc,hcard,hlayout⟩ := rank_shape_data r q hp
  have ha' : a+r = A := ha
  have hc' : c+q = C := hc
  have hcard' : (c+1)*(a+1) = shifts r q := hcard
  obtain ⟨layout⟩ := ambient_rank_layout n a c r q hlayout
  obtain ⟨K,hK,analytic⟩ := factor_ambient_analytic_power (n := n) (κ := IntegralShiftIndex a c) r q hp
  let revCost := (((2:ℝ)^A*4^C))^n
  have hcost₁ : 1 ≤ revCost := by
    unfold revCost
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
  have hcost : 0 < revCost := zero_lt_one.trans_le hcost₁
  obtain ⟨Xrank,hXrank,rankLoss⟩ := original_rank_loss_at_power_scale hn (a+1) a c r q
    layout.shift layout.horder layout.shiftLayout layout.col layout.columnLayout layout.select layout.translated
    (revCost*K) γ (mul_pos hcost hK) hγ
  let X₀ := max Xrank ((2 : ℝ)^(100 : ℕ))
  refine ⟨layout,X₀,hXrank.trans (le_max_left _ _),?_⟩
  intro F p j k b d u v X B E ψ δ M R len hX hB hE hBE hδ hlo hhi hj hir hprim hp' hsupp
    hs hb hwindow hzero hgood hsame hprime
  let i₀ : Fin n := ⟨0, by omega⟩
  have hbase : Xrank ≤ X := (le_max_left _ _).trans hX
  have hlarge : (2 : ℝ)^(100 : ℕ) ≤ X := (le_max_right _ _).trans hX
  have hX₁ : 1 ≤ X := hXrank.trans hbase
  have hXp : 0 < X := zero_lt_one.trans_le hX₁
  have hre : profileM0 ψ = mesh ψ := by unfold profileM0 mesh; ring
  have ⟨hR,hsmall,hM,hmesh⟩ := occupied_box_lattice_parameters X B E ψ δ hlarge hB hE hBE
    hlo hhi hδ (k i₀) (b i₀) (d i₀) (u i₀) (v i₀) (hs i₀) (hb i₀)
  rw [hre] at hsmall hmesh
  let t := X^(-mesh ψ)
  let y := angularSeed M j (decide (B<E))
  let R₀ := Real.sqrt (B/E)
  let Z₀ : ℂ := Real.sqrt R₀
  have hR₀ : 0 < R₀ := Real.sqrt_pos.2 (by positivity)
  have hR₀₂ : R₀^2 = B/E := Real.sq_sqrt (by positivity)
  have hZ₀ : Z₀ ≠ 0 := by dsimp [Z₀]; exact_mod_cast (Real.sqrt_pos.2 hR₀).ne'
  have hZ₀₂ : Z₀^2 = (R₀ : ℂ) := by dsimp [Z₀]; exact_mod_cast Real.sq_sqrt hR₀.le
  have ht : 0 < t := Real.rpow_pos_of_pos hXp _
  have hs' : 0 < Real.sqrt (R*t) := Real.sqrt_pos.2 (mul_pos (zero_lt_one.trans_le hR) ht)
  have hlen : 0 < len := hs'.trans_le (scale_le_shortestLength _ _ hs' (by simpa using Real.sqrt_le_sqrt hsmall))
  have hF : F ≠ 0 := by
    intro h
    exact hir.ne_zero (by simp [coarseRationalPolynomial,h])
  let H := ‖E365M1.centeredCoefficients F Z₀ r q (@E365M1.shapeExponent r q)‖
  have hH : 0 < H := occupied_centered_height_pos F hF r q hsupp Z₀ hZ₀
  let E₀ := ambientArchExponent n r q (mesh ψ)
  let loss : ℝ := (↑((2*r+3*q)*shifts r q) : ℝ)
  let P := X^E₀*len^(-loss)
  have hP : 0 < P := mul_pos (Real.rpow_pos_of_pos hXp _) (Real.rpow_pos_of_pos hlen _)
  have hcp : cuspRestriction F ≠ 0 := occupied_cuspRestriction_ne_zero _ _ _ _ _ 1
    (Or.inl ⟨rfl,hs i₀⟩) F hir (hzero i₀)
  have hcols (i : Fin n ⊕ IntegralShiftIndex a c) : layout.col i 0 ≤ A ∧ layout.col i 1 ≤ C := by
    rw [layout.columnLayout.first,layout.columnLayout.second]
    rw [← ha',← hc']
    exact ⟨Nat.le_of_lt_succ (layout.columnLayout.toEquiv i).1.isLt,
      Nat.le_of_lt_succ (layout.columnLayout.toEquiv i).2.isLt⟩
  have hw (i : Fin n) := original_grid_chart_bounds X B E R₀ t M j (k i) (b i) (d i) (u i) (v i)
    hXp hB hE hR₀ hR₀₂ ht hM hmesh hj (hs i) (hb i) (hwindow i) (decide (B<E))
  have hRorient := box_oriented_radius B E R₀ hB hE hR₀ hR₀₂
  have hpower : E365M1.OriginalAmbientAnalyticBound Z₀ b d u v layout.col (revCost*K*H^shifts r q*P) := by
    by_cases h : B<E
    · have hRinv : R₀⁻¹ = R := by simpa only [h,decide_true,orient,ite_true] using hRorient
      have hy : |y| ≤ 2 := (hw i₀).1
      let col' := reflectedColumn A C ∘ layout.col
      have hsupp' := reflected_support F r q
      have hcp' : cuspRestriction (reflectedFactor r q F) ≠ 0 := by
        intro he
        rw [reflected_cusp F r q hsupp] at he
        exact hcp (Polynomial.reflect_eq_zero_iff.mp he)
      have hz (i : Fin n) : polynomialValue (reflectedFactor r q F) (sourcePoint (d i) (b i) (v i) (u i)) = 0 :=
        reflected_source_zero F r q _ _ _ _ hsupp
          (hs i).1 (hs i).2.1 (hs i).2.2.1 (hs i).2.2.2.1 (hzero i)
      have hnorm := analytic ψ X R y (reflectedFactor r q F) d b v u col'
        hlo hhi hX₁ (zero_lt_one.trans_le hR) hsmall hy hcp' hsupp' hz
        (fun i => by simpa only [y,t,h,decide_true,orient,ite_true,hRinv] using (hw i).2.1)
        (fun i => by simpa only [y,t,h,decide_true,orient,ite_true,hRinv] using (hw i).2.2)
        (fun i => by simp only [col',Function.comp_apply,reflectedColumn_zero,reflectedColumn_one]; exact ⟨Nat.sub_le _ _,Nat.sub_le _ _⟩)
      have hZinv : ((Real.sqrt R : ℝ) : ℂ) = Z₀⁻¹ := by
        rw [← hRinv,Real.sqrt_inv]
        simp [Z₀]
      rw [hZinv,reflected_centered_height F r q Z₀] at hnorm
      have hT : E365M1.OriginalAmbientAnalyticBound Z₀ b d u v layout.col
          (‖∏ i, rectangleRowFactor (Z₀^2) (b i) (d i) (u i) (v i) A C‖*(K*H^shifts r q*P)) := by
        apply original_ambient_bound_of_reciprocal Z₀ hZ₀ A C b d u v layout.col
          (fun i => (hs i).1) (fun i => (hs i).2.1) (fun i => (hs i).2.2.1) (fun i => (hs i).2.2.2.1)
          (fun i => (hcols i).1) (fun i => (hcols i).2)
        intro π
        have hh := hnorm π
        simpa only [col',Function.comp_apply,reflectedColumn_zero,reflectedColumn_one,inv_pow,H,P,t,len,R,E₀,loss] using hh
      have hprod : ‖∏ i, rectangleRowFactor (Z₀^2) (b i) (d i) (u i) (v i) A C‖ ≤ revCost := by
        rw [hZ₀₂,norm_prod]
        apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
          reflected_row_cost X B E R₀ hE hR₀ hR₀₂ (k i) (b i) (d i) (u i) (v i) A C (hs i) (hb i))).trans
        simp [revCost]
      intro π
      have he : revCost*(K*H^shifts r q*P) = revCost*K*H^shifts r q*P := by ring
      rw [← he]
      exact (hT π).trans (mul_le_mul_of_nonneg_right hprod (by positivity))
    · have hRdir : R₀ = R := by
        simpa only [h,decide_false,orient,Bool.false_eq_true,ite_false] using hRorient
      have hy : |y| ≤ 2 := (hw i₀).1
      have hnorm := analytic ψ X R y F b d u v layout.col hlo hhi hX₁
        (zero_lt_one.trans_le hR) hsmall hy hcp hsupp hzero
        (fun i => by simpa only [y,t,h,decide_false,orient,Bool.false_eq_true,ite_false,hRdir] using (hw i).2.1)
        (fun i => by simpa only [y,t,h,decide_false,orient,Bool.false_eq_true,ite_false,hRdir] using (hw i).2.2) hcols
      have hh : E365M1.OriginalAmbientAnalyticBound Z₀ b d u v layout.col (K*H^shifts r q*P) := by
        simpa only [hRdir,Z₀,H,P,t,len,R,E₀,loss] using hnorm
      intro π
      apply (hh π).trans
      calc
        _ ≤ revCost*(K*H^shifts r q*P) := le_mul_of_one_le_left (by positivity) hcost₁
        _ = _ := by ring
  have hprime' : primeScaleForPower (n.choose 2) X γ
      (clearingExponent n (a+r) (c+q) ψ+E₀) len loss ≤ (p : ℝ) := by
    rw [ha',hc']
    exact (computed_interval_prime_scale r q hp X ψ γ len).le.trans hprime
  apply rankLoss F p k b d u v X B E ψ R₀ E₀ len loss hbase hB hE hR₀ hBE hR₀₂ hF hprim hp' hlen
    hsupp hs hb hzero hgood hsame _ hprime'
  simpa only [Fintype.card_fin,hcard',H,P,Z₀,IntegralShiftIndex] using hpower

end
end E365Global
