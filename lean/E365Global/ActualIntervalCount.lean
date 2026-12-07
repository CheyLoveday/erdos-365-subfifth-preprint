import E365Global.UniformIntervalRank
import E365Global.ClassCount
import E365Global.IntervalInventory

/-! Charge the actual original interval to its own prime scale. The
count includes singular starts on the factor. -/
namespace E365Global

open P0365Subquarter
noncomputable section

theorem actual_interval_factor_count (r q : ℕ) (hp : (r,q) ∈ shapes)
    (H C γ : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∃ K X₀ : ℝ, 0 < K ∧ 1 ≤ X₀ ∧
      ∀ (X B E ψ δ : ℝ) (j : ℕ) (F : SourcePolynomial) (S : Finset ℕ) (b d u v : ℕ → ℕ),
        let M := roundedHeight X ψ δ
        let R := boxRootRatio B E
        let len := shortestLength (Real.sqrt (R*X^(-mesh ψ))) (R*angularSeed M j (decide (B<E)))
        X₀ ≤ X → 0 < B → 0 < E → B*E = X^ψ → 0 ≤ δ →
        51/200 ≤ ψ → ψ ≤ 463/1000 → j ∈ Finset.range (3*M+1) →
        F.totalDegree ≤ r+q → Irreducible (coarseRationalPolynomial F) → coarseIntegralPrimitive F →
        (coarseRationalPolynomial F).degreeOf 0 = r → (coarseRationalPolynomial F).degreeOf 1 = q →
        (∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) →
        (∀ e, |(F.coeff e : ℝ)| ≤ C*X^H) →
        (∀ i ∈ S, PairSource i (b i) (d i) (u i) (v i)) →
        (∀ i ∈ S, actualRealBox X B E i (b i) (d i)) →
        (∀ i ∈ S, actualDirectInterval ((B/E)*E365M1.gridLeft M j) M (b i) (d i)) →
        (∀ i ∈ S, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
        (S.card : ℝ) ≤ K*intervalPrimeScale X ψ γ (r,q) len := by
  classical
  let n := rank r q
  let a := integralTangentShift r q
  let c := integralNormalShift r q
  let A := (rectangle r q).1
  let C' := (rectangle r q).2
  have ⟨hn,ha,hc,_,_⟩ := rank_shape_data r q hp
  have ha' : a+r = A := ha
  have hc' : c+q = C' := hc
  have hK : 0 < r ∧ (r+A)*C'*r ≤ 7889920 := by
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h <;> cases h <;> norm_num [A,C',rectangle]
  obtain ⟨layout,Xrank,hXrank,rankLoss⟩ := uniform_interval_rank_loss r q hp γ hγ
  obtain ⟨K,Xcount,hKpos,hXcount,count⟩ := count_factor_of_smooth_class (r+q) 7889920 H C γ hH hC hγ
  refine ⟨K,max Xrank Xcount,hKpos,hXrank.trans (le_max_left _ _),?_⟩
  intro X B E ψ δ j F S b d u v M R len hX hB hE hBE hδ hl hh hj hdeg hir hprim hfr hfq hsupp
    hcoeff hs hb hw hz
  have hXr : Xrank ≤ X := (le_max_left _ _).trans hX
  have hXc : Xcount ≤ X := (le_max_right _ _).trans hX
  have hXp : 0 < X := zero_lt_one.trans_le (hXrank.trans hXr)
  apply count X (intervalPrimeScale X ψ γ (r,q) len) hXc
    (interval_prime_scale_floor X ψ γ hXp (r,q) len) F hdeg hir hcoeff S b d u v hs
    (fun i hi => (hb i hi).2.1) hz
  intro p hprime hscale z
  let U := S.filter (fun i => goodSourcePrime F (b i) (d i) (u i) (v i) p ∧
    sourceReduction (b i) (d i) (u i) (v i) p = z)
  have hu (i : U) := Finset.mem_filter.mp i.property
  have hsU (i : ℕ) (hi : i ∈ U) := (Finset.mem_filter.mp hi).1
  have hmove (t : Fin 2 →₀ ℕ) (ht : t ∈ F.support) (i : IntegralShiftIndex a c) :
      ∃ j, layout.col j = layout.shift i+t := by
    obtain ⟨j,hj⟩ := shapeExponent_exists r q t (hsupp t ht).1 (hsupp t ht).2
    exact ⟨layout.select j i, (layout.translated j i).trans (congrArg _ hj)⟩
  have hcols (i : Fin n ⊕ IntegralShiftIndex a c) : layout.col i 0 ≤ r+a ∧ layout.col i 1 ≤ q+c := by
    rw [layout.columnLayout.first,layout.columnLayout.second,Nat.add_comm r a,Nat.add_comm q c]
    exact ⟨Nat.le_of_lt_succ (layout.columnLayout.toEquiv i).1.isLt,
      Nat.le_of_lt_succ (layout.columnLayout.toEquiv i).2.isLt⟩
  have hbound := original_class_count_of_rank_loss (n := n) (by omega) F hprim hir a c (a+1)
    layout.shift layout.horder layout.covers layout.col layout.columnInjective hmove U b d u v
    (fun i hi => hs i (hsU i hi)) (fun i hi => hz i (hsU i hi))
  simp only [hfr,hfq] at hbound
  have hU := hbound hK.1 (fun j => (hcols j).1) (fun j => (hcols j).2) (fun rows cols hcols' => by
    have hh := rankLoss F p j (fun i => (rows i).val) (fun i => b (rows i).val)
      (fun i => d (rows i).val) (fun i => u (rows i).val) (fun i => v (rows i).val)
      X B E ψ δ hXr hB hE hBE hδ hl hh hj hir hprim hprime hsupp
      (fun i => hs _ (hu (rows i)).1) (fun i => hb _ (hu (rows i)).1)
      (fun i => hw _ (hu (rows i)).1) (fun i => hz _ (hu (rows i)).1)
      (fun i => (hu (rows i)).2.1) (fun i i' => (hu (rows i)).2.2.trans (hu (rows i')).2.2.symm)
      hscale cols hcols'
    let V : Matrix U (Fin n ⊕ IntegralShiftIndex a c) ℤ := Matrix.of fun x l =>
      E365M1.rectangleRow (a+r) (c+q) (b x) (d x) (u x) (v x) (layout.col l 0) (layout.col l 1)
    rw [Nat.add_comm r a, Nat.add_comm q c]
    change (V.submatrix rows cols).det = 0
    have hmatrix : V.submatrix rows cols =
        (E365M1.clearedAmbientRows (a+r) (c+q)
          (fun i => b (rows i).val) (fun i => d (rows i).val)
          (fun i => u (rows i).val) (fun i => v (rows i).val) layout.col).submatrix id cols := by
      ext i l
      rfl
    rw [hmatrix]
    exact hh)
  apply hU.trans
  rw [Nat.add_comm r a,Nat.add_comm q c,ha',hc']
  exact hK.2

end
end E365Global
