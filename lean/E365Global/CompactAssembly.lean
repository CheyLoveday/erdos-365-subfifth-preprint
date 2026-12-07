import E365Global.OriginalGrid
import E365Global.ActualShapeBox
import E365Global.RulingOccurrence
import E365Global.SecondPaper

/-! Sum the eight middle-profile shapes and the complementary occurrences on
one common indexed cover. The non-ruling estimates are stated at the exact
scale used in the ordinary proof. -/
namespace E365Global

open P0365Subquarter
noncomputable section

def factorBidegree (F : SourcePolynomial) : ℕ × ℕ :=
  ((coarseRationalPolynomial F).degreeOf 0, (coarseRationalPolynomial F).degreeOf 1)

def middleOccurrence (ψ : ℝ) (F : SourcePolynomial) : Prop :=
  51/200 ≤ ψ ∧ ψ ≤ 463/1000 ∧ factorBidegree F ∈ shapes

/-- Count the remaining non-ruling factors in their actual grid intervals.
The positive slack is fixed before the producer chooses its height envelope. -/
def CompactNonRulingComplement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε ∧
    ∀ (D N : ℕ) (C : ℝ), 0 < C → ∃ X₀ K : ℝ, 32 ≤ X₀ ∧ 0 < K ∧
      ∀ X B E ψ : ℝ, X₀ ≤ X → 0 < B → 0 < E → B*E = X^ψ →
        productCutoff/2 ≤ ψ → productCutoff/2 ≤ 1-(3/2)*ψ →
        ∀ (j : ℕ) (F : SourcePolynomial) (S : Finset ℕ) (b d u v : ℕ → ℕ),
          let M := roundedHeight X ψ δ
          j ∈ Finset.range (3*M+1) → F.totalDegree ≤ D →
          Irreducible (coarseRationalPolynomial F) → coarseIntegralPrimitive F →
          (∀ e, |(F.coeff e : ℝ)| ≤ C*X^N) →
          (∀ k : Fin 2, 0 < (coarseRationalPolynomial F).degreeOf k) →
          ¬ middleOccurrence ψ F →
          (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
          (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
          (∀ n ∈ S, X^productCutoff < (b n*d n : ℝ) ∧ X^productCutoff < (u n*v n : ℝ)) →
          (∀ n ∈ S, actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n)) →
          (∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0) →
          (S.card : ℝ) ≤ K*(X^(exponent+ε)/(M : ℝ))

private theorem support_in_bidegree (F : SourcePolynomial) (e : Fin 2 →₀ ℕ) (he : e ∈ F.support) :
    e 0 ≤ (factorBidegree F).1 ∧ e 1 ≤ (factorBidegree F).2 := by
  have he' : e ∈ (coarseRationalPolynomial F).support := by
    unfold coarseRationalPolynomial
    rwa [MvPolynomial.support_map_of_injective F (Int.cast_injective (α := ℚ))]
  exact ⟨MvPolynomial.monomial_le_degreeOf 0 he', MvPolynomial.monomial_le_degreeOf 1 he'⟩

private theorem total_degree_le_bidegree (F : SourcePolynomial) :
    F.totalDegree ≤ (factorBidegree F).1+(factorBidegree F).2 := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simpa [Fin.sum_univ_succ] using Nat.add_le_add (support_in_bidegree F e he).1 (support_in_bidegree F e he).2

/-- The global compact premise follows from just the non-ruling complement.
The bounds for the rulings and for the eight middle bidegrees are applied
on the same intervals and assigned factors. -/
theorem compact_residual_of_non_ruling_complement (hThue : StewartPrimitiveThue)
    (hComplement : CompactNonRulingComplement) : CompactResidualBoxCount := by
  classical
  intro ε hε
  obtain ⟨δ,hδ,hδ₁,hδε,hRest⟩ := hComplement ε hε
  obtain ⟨D,N,hD,C,Xc,hC,hXc,cover⟩ := compact_indexed_occurrence_cover δ hδ hδ₁
  obtain ⟨Xr,Kr,hXr,hKr,rest⟩ := hRest D N C hC
  obtain ⟨Cr,hCr,ruling⟩ := actual_ruling_occurrence_count hThue (ε/2) (by positivity)
  let I := shapes.toFinset
  choose Xs Ks hXs hKs shapeCount using (fun p : I =>
    actual_shape_box_count p.val.1 p.val.2 D (List.mem_toFinset.mp p.property)
      N C δ (ε/2) (by positivity) hC.le hδ.le (by positivity))
  let Krest : ℝ := Kr+2*D*Cr
  let Kshape : ℝ := ∑ p : I, Ks p
  let Xshape : ℝ := ∑ p : I, Xs p
  have hKshape : 0 ≤ Kshape := Finset.sum_nonneg (fun p _ => (hKs p).le)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨max Xc (max Xr Xshape), 4*D*Krest+Kshape, hXc.trans (le_max_left _ _),
    by dsimp [Krest]; positivity, ?_⟩
  intro X B E ψ hX hB hE hBE hψ hQ S b d u v hs hb hp
  have hXc' := (le_max_left Xc (max Xr Xshape)).trans hX
  have hXr' := ((le_max_left Xr Xshape).trans (le_max_right Xc (max Xr Xshape))).trans hX
  have hXshape' := ((le_max_right Xr Xshape).trans (le_max_right Xc (max Xr Xshape))).trans hX
  have hX32 := hXc.trans hXc'
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hρ : 0 < productCutoff := by norm_num [productCutoff]
  have hψ0 : 0 ≤ ψ := by linarith
  have hψ2 : ψ ≤ 2/3 := by linarith
  have hψupper : ψ ≤ (2/3)*(1-productCutoff/2) := by linarith
  obtain ⟨fs,hfs,hcovers⟩ := cover X ψ B E hXc' hψ hψupper hB hE hBE S b d u v hs hb
  let M := roundedHeight X ψ δ
  let J := Finset.range (3*M+1)
  let starts (j : ℕ) (F : SourcePolynomial) :=
    S.filter (fun n => actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n) ∧
      polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0)
  let paid (j : ℕ) := (fs j).filter (fun F => ¬ middleOccurrence ψ F)
  let good (p : I) (j : ℕ) := (fs j).filter (fun F => middleOccurrence ψ F ∧ factorBidegree F = p.val)
  let T (p : I) := J.biUnion (fun j => (good p j).biUnion (starts j))
  let U := J.biUnion (fun j => (paid j).biUnion (starts j))
  obtain ⟨hMone,_,hMupper⟩ := rounded_height_bounds X ψ δ hX1 hψ0 hψ2 hδ.le
  have hMpos : (0 : ℝ) < M := by linarith
  have hm := (profile_bounds ψ hψ0 hψ2).2.1
  have hpow : X^((1+δ)*profileM0 ψ+ε/2) ≤ X^(exponent+ε) := by
    apply Real.rpow_le_rpow_of_exponent_le hX1
    have hh := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+δ)
    unfold exponent
    linarith only [hh, hδε, hε]
  have hbudget (j : ℕ) (hj : j ∈ J) (F : SourcePolynomial) (hF : F ∈ paid j) :
      ((starts j F).card : ℝ) ≤ Krest*(X^(exponent+ε)/(M : ℝ)) := by
    obtain ⟨hF,hnmiddle⟩ := Finset.mem_filter.mp hF
    obtain ⟨_,hdeg,hprim,hirr,hcoeff⟩ := (hfs j hj).2 F hF
    have hz n (hn : n ∈ starts j F) := (Finset.mem_filter.mp hn).2
    have hmem n (hn : n ∈ starts j F) := (Finset.mem_filter.mp hn).1
    by_cases hruling : ∃ k : Fin 2, (coarseRationalPolynomial F).degreeOf k = 0
    · have hc := ruling X hX32 F hirr.ne_zero hruling (starts j F) b d u v
        (fun n hn => hs n (hmem n hn)) (fun n hn => (hb n (hmem n hn)).2.1) (fun n hn => (hz n hn).2)
      have hD : (F.totalDegree : ℝ) ≤ D := by exact_mod_cast hdeg
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hMpos).mpr
      calc
        ((starts j F).card : ℝ)*M ≤ (D*Cr*X^(ε/2))*(2*X^((1+δ)*profileM0 ψ)) :=
          mul_le_mul (hc.trans (by gcongr)) hMupper hMpos.le (by positivity)
        _ = (2*D*Cr)*X^((1+δ)*profileM0 ψ+ε/2) := by
          rw [Real.rpow_add hX0, mul_comm (X^((1+δ)*profileM0 ψ))]; ring
        _ ≤ (2*D*Cr)*X^(exponent+ε) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ Krest*X^(exponent+ε) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [Krest]
          linarith
    · have hpositive (k : Fin 2) : 0 < (coarseRationalPolynomial F).degreeOf k :=
        Nat.pos_of_ne_zero (fun h => hruling ⟨k,h⟩)
      have hh := rest X B E ψ hXr' hB hE hBE hψ hQ j F (starts j F) b d u v hj hdeg hirr hprim
        hcoeff hpositive hnmiddle (fun n hn => hs n (hmem n hn)) (fun n hn => hb n (hmem n hn))
        (fun n hn => hp n (hmem n hn)) (fun n hn => (hz n hn).1) (fun n hn => (hz n hn).2)
      exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : 0 ≤ 2*D*Cr))
        (div_nonneg (Real.rpow_nonneg hX0.le _) hMpos.le))
  have hU : (U.card : ℝ) ≤ (4*D*Krest)*X^(exponent+ε) := by
    have hcard : U.card ≤ ∑ j ∈ J, ∑ F ∈ paid j, (starts j F).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le))
    have hsize (j : ℕ) (hj : j ∈ J) : ((paid j).card : ℝ) ≤ D := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (hfs j hj).1
    have hJ : (J.card : ℝ) ≤ 4*M := by
      dsimp [J]
      rw [Finset.card_range]
      push_cast
      linarith
    calc
      (U.card : ℝ) ≤ ∑ j ∈ J, ∑ F ∈ paid j, ((starts j F).card : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ j ∈ J, ∑ F ∈ paid j, Krest*(X^(exponent+ε)/(M : ℝ)) :=
        Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun F hF => hbudget j hj F hF))
      _ = ∑ j ∈ J, ((paid j).card : ℝ)*(Krest*(X^(exponent+ε)/(M : ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, (D : ℝ)*(Krest*(X^(exponent+ε)/(M : ℝ))) :=
        Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hsize j hj) (by positivity))
      _ = (J.card : ℝ)*(D*(Krest*(X^(exponent+ε)/(M : ℝ)))) := by simp [nsmul_eq_mul]
      _ ≤ ((4 : ℝ)*M)*(D*(Krest*(X^(exponent+ε)/(M : ℝ)))) :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = _ := by field_simp
  have hT (p : I) : ((T p).card : ℝ) ≤ Ks p*X^(exponent+ε) := by
    by_cases hprofile : 51/200 ≤ ψ ∧ ψ ≤ 463/1000
    · have hTsub : T p ⊆ S := by
        intro n hn
        obtain ⟨j,_,hn⟩ := Finset.mem_biUnion.mp hn
        obtain ⟨F,_,hn⟩ := Finset.mem_biUnion.mp hn
        exact (Finset.mem_filter.mp hn).1
      have hXs' : Xs p ≤ X := (Finset.single_le_sum (fun q _ => zero_le_one.trans (hXs q))
        (Finset.mem_univ p)).trans hXshape'
      have hc := shapeCount p X B E ψ (T p) b d u v (good p) starts hXs' hB hE hBE hprofile.1 hprofile.2
        (fun n hn => hs n (hTsub hn)) (fun n hn => hb n (hTsub hn))
        (fun j hj => (Finset.card_filter_le _ _).trans (hfs j hj).1)
        (fun _ hn => by
          obtain ⟨j,hj,hn⟩ := Finset.mem_biUnion.mp hn
          obtain ⟨F,hF,hn⟩ := Finset.mem_biUnion.mp hn
          exact ⟨j,hj,F,hF,hn⟩)
        (fun j hj F hF => by
          obtain ⟨hF',_,hdegree⟩ := Finset.mem_filter.mp hF
          obtain ⟨_,_,hprim,hirr,hcoeff⟩ := (hfs j hj).2 F hF'
          have hdeg0 := congrArg Prod.fst hdegree
          have hdeg1 := congrArg Prod.snd hdegree
          refine ⟨by simpa only [hdegree] using total_degree_le_bidegree F, hirr, hprim, hdeg0, hdeg1,
            fun e he => by simpa only [hdegree] using support_in_bidegree F e he,
            fun e => by simpa only [Real.rpow_natCast] using hcoeff e, ?_⟩
          intro n hn
          exact ⟨Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr ⟨F,hF,hn⟩⟩,
            (Finset.mem_filter.mp hn).2.1, (Finset.mem_filter.mp hn).2.2⟩)
      refine hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 ?_) (hKs p).le)
      unfold exponent
      linarith
    · have ht0 : T p = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨j,_,hn⟩ := Finset.mem_biUnion.mp hn
        obtain ⟨F,hF,_⟩ := Finset.mem_biUnion.mp hn
        obtain ⟨_,hmiddle,_⟩ := Finset.mem_filter.mp hF
        exact hprofile ⟨hmiddle.1,hmiddle.2.1⟩
      simp only [ht0, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (hKs p).le (Real.rpow_nonneg hX0.le _)
  have hSt : S ⊆ U ∪ Finset.univ.biUnion T := by
    intro n hn
    obtain ⟨j,hj,F,hF,hw,hv⟩ := hcovers n hn
    have hstart : n ∈ starts j F := Finset.mem_filter.mpr ⟨hn,hw,hv⟩
    by_cases hmiddle : middleOccurrence ψ F
    · let p : I := ⟨factorBidegree F, List.mem_toFinset.mpr hmiddle.2.2⟩
      have hgood : F ∈ good p j := Finset.mem_filter.mpr ⟨hF,hmiddle,rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr ⟨F,hgood,hstart⟩⟩⟩)
    · have hpaid : F ∈ paid j := Finset.mem_filter.mpr ⟨hF,hmiddle⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j,hj,Finset.mem_biUnion.mpr ⟨F,hpaid,hstart⟩⟩)
  have hc : S.card ≤ U.card + ∑ p : I, (T p).card :=
    (Finset.card_le_card hSt).trans (Finset.card_union_le _ _ |>.trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  calc
    (S.card : ℝ) ≤ U.card + ∑ p : I, ((T p).card : ℝ) := by exact_mod_cast hc
    _ ≤ (4*D*Krest)*X^(exponent+ε) + ∑ p : I, Ks p*X^(exponent+ε) :=
      add_le_add hU (Finset.sum_le_sum (fun p _ => hT p))
    _ = _ := by rw [← Finset.sum_mul, ← add_mul]

theorem real_count_of_non_ruling_complement (hThue : E365M1.StewartThroughSeventeen)
    (hComplement : CompactNonRulingComplement) : RealCount := by
  have h := E365M1.stewart_through_seventeen_to_published hThue
  exact realCount_of_compactResidual h (compact_residual_of_non_ruling_complement h hComplement)

end
end E365Global
