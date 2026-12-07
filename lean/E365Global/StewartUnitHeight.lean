import E365Global.StewartNormalizedSmall

/-! The fixed determinant-41 cover turns every regular signed unit problem
into 42 represented forms with a large discriminant. Unimodular pullback
keeps the original signed level and every ordered primitive pair. -/
namespace E365Global.Stewart
open Polynomial P0365Subquarter StewartFoundation
noncomputable section
set_option autoImplicit false

private def shellChart : Option (Fin 41) → Bool × (ℤ × ℕ)
  | none => (true,(0,1))
  | some a => (false,((a.val:ℤ),1))

private theorem shell_cover (x y : ℤ) (hxy : IsCoprime x y) :
    ∃ j : Option (Fin 41), inProjectiveDisk 41 (shellChart j) x y := by
  by_cases hy : (41:ℤ) ∣ y
  · refine ⟨none,?_,?_⟩
    · intro hx
      have h := hxy.isUnit_of_dvd' hx hy
      norm_num [Int.isUnit_iff] at h
    · simpa [shellChart] using hy
  · have hc : IsCoprime (41:ℤ) y := (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 41)).coprime_iff_not_dvd.mpr hy
    obtain ⟨A,B,h⟩ := hc
    let t := B*x
    let r := t % 41
    have hr : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
    have hr' : r < 41 := Int.emod_lt_of_pos _ (by norm_num)
    let j : Fin 41 := ⟨r.toNat, by omega⟩
    have hj : (j.val:ℤ)=r := Int.toNat_of_nonneg hr
    refine ⟨some j,hy,?_⟩
    change (41:ℤ)^1 ∣ x-(j.val:ℤ)*y
    rw [pow_one,hj]
    have he := Int.emod_add_mul_ediv t 41
    refine ⟨A*x+(t/41)*y,?_⟩
    dsimp [r,t] at *
    linear_combination -x*h - y*he

private def shellForm (F : MvPolynomial (Fin 2) ℤ) : Option (Fin 41) → MvPolynomial (Fin 2) ℤ
  | none => MvPolynomial.linearChange F 0 1 41 0
  | some j => MvPolynomial.linearChange F 41 j.val 0 1

private theorem shell_height (F : MvPolynomial (Fin 2) ℤ) (d : ℕ) (hd : 3 ≤ d)
    (hF : F.IsHomogeneous d) (hD : MvPolynomial.fixedDegreeDiscr F d ≠ 0)
    (j : Option (Fin 41)) : (shellForm F j).IsHomogeneous d ∧
    (41:ℝ)^(d*(d-1)) ≤ ‖((MvPolynomial.fixedDegreeDiscr (shellForm F j) d:ℤ):ℂ)‖ := by
  cases j with
  | none => exact ⟨hF.linearChange _ _ _ _,determinant_41_estimate F d hd hF hD 0 1 41 0 (by norm_num)⟩
  | some j => exact ⟨hF.linearChange _ _ _ _,determinant_41_estimate F d hd hF hD 41 (j.val:ℤ) 0 1 (by simp)⟩

private theorem shell_eval (F : MvPolynomial (Fin 2) ℤ) (j : Option (Fin 41)) (w : ℤ × ℤ) :
    MvPolynomial.eval ![w.1,w.2] (shellForm F j) =
      MvPolynomial.eval ![(chartLift 41 (shellChart j) w).1,(chartLift 41 (shellChart j) w).2] F := by
  cases j <;> simp [shellForm,MvPolynomial.eval_linearChange,chartLift,shellChart,add_comm]

/-- Only the strictly large points in minimum-Mahler charts at unit levels. -/
def largeNormalizedUnits : Prop :=
  ∀ (F G : MvPolynomial (Fin 2) ℤ) (d : ℕ), 3 ≤ d → d ≤ 17 →
    ∀ σ : ℤ, (σ=1 ∨ σ= -1) → MinimumMahlerRepresentative F G d σ →
    (41:ℝ)^(d*(d-1)) ≤ ‖((MvPolynomial.fixedDegreeDiscr G d:ℤ):ℂ)‖ →
    ∀ S : Finset (ℤ × ℤ), (∀ z ∈ S, IsCoprime z.1 z.2 ∧
      MvPolynomial.eval ![z.1,z.2] G = σ ∧
      (integerMahlerMeasure (MvPolynomial.affineChartLeft G))^2 < |(z.2:ℝ)|) →
    S.card ≤ 42*d

private theorem enlarged_unit_card (hlarge : largeNormalizedUnits)
    (F : MvPolynomial (Fin 2) ℤ) (d : ℕ) (hd : 3 ≤ d) (hu : d ≤ 17) (hF : F.IsHomogeneous d)
    (hD : (41:ℝ)^(d*(d-1)) ≤ ‖((MvPolynomial.fixedDegreeDiscr F d:ℤ):ℂ)‖)
    (σ : ℤ) (hσ : σ=1 ∨ σ= -1) (S : Finset (ℤ × ℤ))
    (hw : ∀ z ∈ S, IsCoprime z.1 z.2 ∧ MvPolynomial.eval ![z.1,z.2] F=σ) :
    S.card ≤ 64*d+2 := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · simp [h]
  obtain ⟨a,b,c,e,hdet,hrep,hfin,hsmall⟩ := unit_small_representative F d hF hd σ hσ _ _ (hw z hz).1 (hw z hz).2 hD
  let G := MvPolynomial.linearChange F a b c e
  let M := integerMahlerMeasure (MvPolynomial.affineChartLeft G)
  let E := Int.unimodularPairEquiv a b c e hdet
  let T := S.image E.symm
  have hT (v) (hv : v ∈ T) : IsCoprime v.1 v.2 ∧ MvPolynomial.eval ![v.1,v.2] G=σ := by
    obtain ⟨w,hw',rfl⟩ := Finset.mem_image.mp hv
    have h := hw w hw'
    have he : E (E.symm w)=w := E.apply_symm_apply _
    have ev := congrFun (eval_linearChange_eq_comp_unimodularPairEquiv F a b c e hdet) (E.symm w)
    change _ = MvPolynomial.eval ![(E (E.symm w)).1,(E (E.symm w)).2] F at ev
    refine ⟨(Int.unimodularPairEquiv_isCoprime_iff _ _ _ _ hdet _).mp ?_, ev.trans (by rw [he]; exact h.2)⟩
    change IsCoprime (E (E.symm w)).1 (E (E.symm w)).2
    rw [he]; exact h.1
  let L := T.filter (fun v => M^2 < |(v.2:ℝ)|)
  let B := T.filter (fun v => |(v.2:ℝ)| ≤ M^2)
  have hL : L.card ≤ 42*d := by
    apply hlarge F G d hd hu σ hσ hrep
    · simpa only [G,hF.fixedDegreeDiscr_linearChange_of_det_eq_one_or_neg_one (by omega) a b c e hdet] using hD
    · intro v hv
      obtain ⟨hvt,hvl⟩ := Finset.mem_filter.mp hv
      exact ⟨(hT v hvt).1,(hT v hvt).2,hvl⟩
  have hB : B.card ≤ 22*d+2 := by
    have sub : (↑B : Set (ℤ × ℤ)) ⊆ signedSmallSolutions G σ (M^2) := by
      intro v hv
      obtain ⟨hvt,hvb⟩ := Finset.mem_filter.mp hv
      exact ⟨(hT v hvt).1,(hT v hvt).2,hvb⟩
    simpa using (Set.ncard_le_ncard sub hfin).trans hsmall
  have cov : T ⊆ L ∪ B := by
    intro v hv
    rcases lt_or_ge (M^2) |(v.2:ℝ)| with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,h⟩)
  have hh := (Finset.card_le_card cov).trans (Finset.card_union_le L B)
  have hc : T.card=S.card := Finset.card_image_of_injective _ E.symm.injective
  omega

theorem signed_units_of_large_normalized (hlarge : largeNormalizedUnits) : signedUnitBound := by
  classical
  intro f _hc hs hd hu q _hq hsource σ hσ S hS
  let d := f.natDegree
  let F := q.homogenize d
  have hF : F.IsHomogeneous d := Polynomial.isHomogeneous_homogenize q
  have hD := transformed_discriminant_ne_zero f q hs hd hsource
  let T (j : Option (Fin 41)) := S.filter (fun z => inProjectiveDisk 41 (shellChart j) z.1 z.2)
  have bound (j : Option (Fin 41)) : (T j).card ≤ 64*d+2 := by
    have witness (z) (hz : z ∈ T j) : ∃ v : ℤ × ℤ, IsCoprime v.1 v.2 ∧
        MvPolynomial.eval ![v.1,v.2] (shellForm F j)=σ ∧ chartLift 41 (shellChart j) v=z := by
      obtain ⟨hz',hclass⟩ := Finset.mem_filter.mp hz
      obtain ⟨v,hv,he⟩ := primitive_preimage 41 (shellChart j) z.1 z.2 (hS z hz').1 hclass
      exact ⟨v,hv,by rw [shell_eval,he]; exact (hS z hz').2,he⟩
    choose v hv using witness
    let V := (T j).attach.image (fun z => v z.val z.property)
    have sub : T j ⊆ V.image (chartLift 41 (shellChart j)) := by
      intro z hz
      exact Finset.mem_image.mpr ⟨v z hz,Finset.mem_image.mpr ⟨⟨z,hz⟩,Finset.mem_attach _ _,rfl⟩,(hv z hz).2.2⟩
    have spec := shell_height F d hd hF hD j
    apply (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
    apply enlarged_unit_card hlarge _ d hd hu spec.1 spec.2 σ hσ
    intro z hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hv _ w.property).1,(hv _ w.property).2.1⟩
  have cov : S ⊆ (Finset.univ : Finset (Option (Fin 41))).biUnion T := by
    intro z hz
    obtain ⟨j,hj⟩ := shell_cover _ _ (hS z hz).1
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hz,hj⟩⟩
  calc
    S.card ≤ ∑ j : Option (Fin 41), (T j).card := (Finset.card_le_card cov).trans Finset.card_biUnion_le
    _ ≤ ∑ _j : Option (Fin 41), (64*d+2) := Finset.sum_le_sum (fun j _ => bound j)
    _ ≤ 2800*f.natDegree := by simp [d]; omega

end
end E365Global.Stewart

