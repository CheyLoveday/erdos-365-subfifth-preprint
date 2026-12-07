import E365Global.PivotRelation
import E365M1.ProperIntersection

/-! Count distinct original starts after rank loss across an entire class.
The height of its proper relation does not enter the final bound. -/
namespace E365Global

universe uCol
open P0365Subquarter
noncomputable section

private def outerFirst : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ) :=
  (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv)

private theorem outer_degree (F : MvPolynomial (Fin 2) ℚ) :
    (outerFirst F).natDegree = F.degreeOf 0 := by
  change ((MvPolynomial.finSuccEquiv ℚ 1 F).map
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom).natDegree = _
  rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).injective,
    MvPolynomial.natDegree_finSuccEquiv]

private theorem inner_degree (F : MvPolynomial (Fin 2) ℚ) (i : ℕ) :
    ((outerFirst F).coeff i).natDegree ≤ F.degreeOf 1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  let e := (Finsupp.single (default : Fin 1) j).cons i
  change (((MvPolynomial.finSuccEquiv ℚ 1 F).map
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom).coeff i).coeff j = 0
  rw [Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)) ((MvPolynomial.finSuccEquiv ℚ 1 F).coeff i)).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff]
  apply MvPolynomial.notMem_support_iff.mp
  intro he
  have hd := MvPolynomial.monomial_le_degreeOf 1 he
  have he1 : e 1 = j := by simp [e, Finsupp.cons]
  change e 1 ≤ _ at hd
  exact hj.not_ge (he1 ▸ hd)

private theorem outer_eval (F : MvPolynomial (Fin 2) ℚ) (s t : ℚ) :
    (outerFirst F).evalEval t s = MvPolynomial.eval ![s,t] F := by
  have he : (Polynomial.evalEvalRingHom t s).comp outerFirst.toRingHom =
      MvPolynomial.eval ![s,t] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [outerFirst, MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv_apply]
    · intro k
      fin_cases k
      · simp [outerFirst, MvPolynomial.finSuccEquiv_X_zero]
      · have hx : outerFirst (MvPolynomial.X (1 : Fin 2)) = Polynomial.C (Polynomial.X : Polynomial ℚ) := by
          change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv.toRingHom
            (MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X ((0 : Fin 1).succ))) = _
          rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
          simp [MvPolynomial.uniqueAlgEquiv_apply]
        change (outerFirst (MvPolynomial.X (1 : Fin 2))).evalEval t s = _
        simp [hx, Polynomial.evalEval_C]
  exact DFunLike.congr_fun he F

/-- One class of original starts, including the empty class. Here A and C
are full ambient degrees and a and c are the quotient's degree allowances. -/
private theorem original_class_count_of_rank_loss_proof {n : ℕ} (hn : 0 < n) {κ : Type uCol}
    [finiteCol : Fintype κ] [orderCol : LinearOrder κ] (F : SourcePolynomial) (hprim : coarseIntegralPrimitive F)
    (hirr : Irreducible (coarseRationalPolynomial F)) (a c B : ℕ)
    (shifts : κ → Fin 2 →₀ ℕ) (horder : StrictMono (fun i => shifts i 0+B*shifts i 1))
    (hcover : ∀ e : Fin 2 →₀ ℕ, e 0 ≤ a → e 1 ≤ c → ∃ i, shifts i = e)
    (col : (Fin n ⊕ κ) → Fin 2 →₀ ℕ) (hinj : Function.Injective col)
    (htranslate : ∀ t ∈ F.support, ∀ i, ∃ j, col j = shifts i+t)
    (P : Finset ℕ) (b d u v : ℕ → ℕ) (hs : ∀ x ∈ P, PairSource x (b x) (d x) (u x) (v x))
    (hf : ∀ x ∈ P, polynomialValue F (sourcePoint (b x) (d x) (u x) (v x)) = 0) :
    let Fq := coarseRationalPolynomial F
    let r := Fq.degreeOf 0
    let A := r+a
    let C := Fq.degreeOf 1+c
    let V : Matrix P (Fin n ⊕ κ) ℤ := Matrix.of fun x j =>
      E365M1.rectangleRow A C (b x) (d x) (u x) (v x) (col j 0) (col j 1)
    0 < r → (∀ j, col j 0 ≤ A) → (∀ j, col j 1 ≤ C) →
    (∀ rows : Fin n → P, ∀ cols : Fin n → Fin n ⊕ κ, Function.Injective cols →
      (V.submatrix rows cols).det = 0) →
    P.card ≤ ((r+A)*C)*r := by
  classical
  intro Fq r A C V hr ha hc hzero
  obtain ⟨G, _, hproper, hd0, hd1, hroot⟩ := original_class_proper_relation hn F hprim hirr.ne_zero
    a c B shifts horder hcover col hinj htranslate P b d u v hs ha hc hzero
  have hdiv : ¬ outerFirst Fq ∣ outerFirst G := by
    rintro ⟨Q, he⟩
    apply hproper
    exact ⟨outerFirst.symm Q, by simpa using congrArg outerFirst.symm he⟩
  have hbound := E365M1.proper_intersection_source_count (outerFirst Fq) (outerFirst G) C
    (hirr.map outerFirst) (by rwa [outer_degree]) hdiv
    (fun k => (inner_degree Fq k).trans (Nat.le_add_right _ _)) (fun k => (inner_degree G k).trans hd1)
    P b d u v hs (by
      intro x hx
      rw [outer_eval, outer_eval]
      refine ⟨?_, hroot x hx⟩
      simpa only [Fq, coarseRationalPolynomial, MvPolynomial.eval_map, polynomialValue, sourcePoint] using hf x hx)
  rw [outer_degree, outer_degree] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hd0 _)))

/-- The proper-intersection bound for the finite set of original starts. -/
theorem original_class_count_of_rank_loss : type_of% (@original_class_count_of_rank_loss_proof.{uCol}) :=
  @original_class_count_of_rank_loss_proof.{uCol}

/-- A proper auxiliary relation counts distinct original starts by the same
resultant bound used in the middle profile. -/
theorem original_sources_on_proper_relation (F : SourcePolynomial)
    (G : MvPolynomial (Fin 2) ℚ) (a c D : ℕ)
    (hir : Irreducible (coarseRationalPolynomial F)) (hD : F.totalDegree ≤ D)
    (hpos : 0 < (coarseRationalPolynomial F).degreeOf 0)
    (ha : G.degreeOf 0 ≤ a) (hc : G.degreeOf 1 ≤ c) (hproper : ¬ coarseRationalPolynomial F ∣ G)
    (S : Finset ℕ) (b d u v : ℕ → ℕ)
    (hs : ∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n))
    (hf : ∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0)
    (hg : ∀ n ∈ S, MvPolynomial.eval (sourcePoint (b n) (d n) (u n) (v n)) G = 0) :
    S.card ≤ ((D+a)*(D+c))*D := by
  let Fq := coarseRationalPolynomial F
  have hdeg : Fq.totalDegree ≤ D := by
    unfold Fq coarseRationalPolynomial MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective F (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))]
    exact hD
  have hd (i : Fin 2) : Fq.degreeOf i ≤ D := (MvPolynomial.degreeOf_le_totalDegree _ _).trans hdeg
  have hndvd : ¬ outerFirst Fq ∣ outerFirst G := by
    rintro ⟨H,hH⟩
    apply hproper
    exact ⟨outerFirst.symm H,by simpa using congrArg outerFirst.symm hH⟩
  have hmain := E365M1.proper_intersection_source_count (outerFirst Fq) (outerFirst G) (D+c)
    (hir.map outerFirst) (by rwa [outer_degree]) hndvd
    (fun i => (inner_degree Fq i).trans ((hd 1).trans (Nat.le_add_right _ _)))
    (fun i => (inner_degree G i).trans (hc.trans (Nat.le_add_left _ _)))
    S b d u v hs (by
      intro n hn
      rw [outer_eval,outer_eval]
      refine ⟨?_,hg n hn⟩
      simpa only [Fq,coarseRationalPolynomial,MvPolynomial.eval_map,polynomialValue,sourcePoint] using hf n hn)
  rw [outer_degree,outer_degree] at hmain
  exact hmain.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.add_le_add (hd 0) ha)) (hd 0))

end
end E365Global
