import PaperProofs.ClassCounts

/-! Degree-five integral sections of an original relation. The twelve original monomials cover both orientations. The common factor is removed before choosing a source. Adapted from the published CF12 and CF13 proofs. -/
namespace E365Global.GraphFive
open P0365Subquarter
noncomputable section
set_option autoImplicit false

def boundedSections (X : ℝ) (D A B : Polynomial ℤ) : Prop :=
  D ≠ 0 ∧ D.IsPrimitive ∧ IsCoprime (rationalPolynomial A) (rationalPolynomial B) ∧
    D.natDegree ≤ 5 ∧ A.natDegree ≤ 5 ∧ B.natDegree ≤ 5 ∧
    ∀ P ∈ ({D,A,B} : Finset (Polynomial ℤ)), ∀ k, |(P.coeff k : ℝ)| ≤ X^(15:ℕ)

def relationExponentFive (inverse : Bool) (j : Fin 12) : Fin 2 →₀ ℕ :=
  Finsupp.single (if inverse then 1 else 0) (j.val % 6) +
    Finsupp.single (if inverse then 0 else 1) (if j.val < 6 then 0 else 1)

def relationPolynomialFive (inverse : Bool) (c : Fin 12 → ℤ) : SourcePolynomial :=
  ∑ j : Fin 12, MvPolynomial.monomial (relationExponentFive inverse j) (c j)

def boundedSourceRelationFive (inverse : Bool) (X : ℝ) (G : SourcePolynomial) : Prop :=
  G ≠ 0 ∧ (∀ e, |(G.coeff e : ℝ)| ≤ X ^ (14 : ℕ)) ∧
    ∀ e ∈ G.support, e (if inverse then 1 else 0) ≤ 5 ∧
      e (if inverse then 0 else 1) ≤ 1

def graphSectionFive (inverse : Bool) (G : SourcePolynomial) (t : Fin 2) : Polynomial ℤ :=
  ∑ k : Fin 6, Polynomial.monomial k.val
    (G.coeff (relationExponentFive inverse ⟨k.val+6*t.val,by omega⟩))

def chartMonomialFive {R : Type*} [CommRing R] (inverse : Bool)
    (z : Fin 2 → R) (j : Fin 12) : R :=
  z (if inverse then 1 else 0) ^ (j.val % 6) *
    (if j.val < 6 then 1 else z (if inverse then 0 else 1))

private theorem exponent_injective (inverse : Bool) : Function.Injective (relationExponentFive inverse) := by
  intro j k h
  have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  apply Fin.ext
  cases inverse <;> by_cases hj : j.val < 6 <;> by_cases hk : k.val < 6 <;>
    simp [relationExponentFive,hj,hk] at h0 h1 <;> omega

theorem relation_polynomial_five :
    ∀ (inverse : Bool) (c : Fin 12 → ℤ),
    (∀ j, (relationPolynomialFive inverse c).coeff (relationExponentFive inverse j) = c j) ∧
    (relationPolynomialFive inverse c = 0 ↔ c = 0) ∧
    (∀ e, (relationPolynomialFive inverse c).coeff e = 0 ∨
      ∃ j, e = relationExponentFive inverse j ∧ (relationPolynomialFive inverse c).coeff e = c j) ∧
    (∀ e ∈ (relationPolynomialFive inverse c).support,
      e (if inverse then 1 else 0) ≤ 5 ∧ e (if inverse then 0 else 1) ≤ 1) ∧
    ∀ z : Fin 2 → ℚ, polynomialValue (relationPolynomialFive inverse c) z =
      ∑ j : Fin 12, (c j : ℚ) * chartMonomialFive inverse z j := by
  classical
  intro inverse c
  have hcoeff (j : Fin 12) : (relationPolynomialFive inverse c).coeff (relationExponentFive inverse j) = c j := by
    unfold relationPolynomialFive
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      rw [ite_eq_right (fun h => hkj (exponent_injective inverse h))]
    · simp
  have hother (e : Fin 2 →₀ ℕ) : (relationPolynomialFive inverse c).coeff e = 0 ∨
      ∃ j, e = relationExponentFive inverse j ∧ (relationPolynomialFive inverse c).coeff e = c j := by
    by_cases he : ∃ j, e = relationExponentFive inverse j
    · obtain ⟨j,rfl⟩ := he
      exact Or.inr ⟨j,rfl,hcoeff j⟩
    · left
      unfold relationPolynomialFive
      simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
      apply Finset.sum_eq_zero
      intro j hj
      exact ite_eq_right (fun h => he ⟨j,h.symm⟩)
  refine ⟨hcoeff,?_,hother,?_,?_⟩
  · constructor
    · intro h
      ext j
      have hj := hcoeff j
      rw [h] at hj
      simpa using hj.symm
    · intro h
      simp [h,relationPolynomialFive]
  · intro e he
    obtain hz | ⟨j,rfl,hj⟩ := hother e
    · exact False.elim ((MvPolynomial.mem_support_iff.mp he) hz)
    · cases inverse <;> by_cases hj : j.val < 6 <;> simp [relationExponentFive,hj] <;> omega
  · intro z
    unfold relationPolynomialFive polynomialValue
    rw [MvPolynomial.eval₂_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [MvPolynomial.eval₂_monomial,Finsupp.prod_pow]
    cases inverse <;> fin_cases j <;>
      simp [relationExponentFive,chartMonomialFive,Fin.prod_univ_succ,mul_comm,mul_left_comm,mul_assoc]

private theorem exponent_cover (inverse : Bool) (e : Fin 2 →₀ ℕ)
    (hf : e (if inverse then 1 else 0) ≤ 5)
    (ht : e (if inverse then 0 else 1) ≤ 1) :
    ∃ j : Fin 12, e = relationExponentFive inverse j := by
  let j : Fin 12 := ⟨e (if inverse then 1 else 0)+6*e (if inverse then 0 else 1),by omega⟩
  refine ⟨j,?_⟩
  ext i
  cases inverse <;> dsimp at hf ht <;> fin_cases i <;>
    simp [relationExponentFive,j] <;> try split_ifs
  all_goals omega

private theorem section_coeff (inverse : Bool) (G : SourcePolynomial) (t : Fin 2) (k : ℕ) :
    (graphSectionFive inverse G t).coeff k =
      if hk : k < 6 then G.coeff (relationExponentFive inverse ⟨k+6*t.val,by omega⟩) else 0 := by
  classical
  simp only [graphSectionFive,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k,hk⟩ : Fin 6)]
    · simp
    · intro b hb hbk
      exact ite_eq_right (fun h => hbk (Fin.ext h))
    · simp
  · apply Finset.sum_eq_zero
    intro b hb
    exact ite_eq_right (by intro h; have := b.isLt; omega)

private theorem section_degree (inverse : Bool) (G : SourcePolynomial) (t : Fin 2) :
    (graphSectionFive inverse G t).natDegree ≤ 5 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [section_coeff, dite_eq_right (by omega)]

theorem relation_sections_five :
    ∀ (inverse : Bool) (X : ℝ) (G : SourcePolynomial), boundedSourceRelationFive inverse X G →
    let P := graphSectionFive inverse G 0
    let Q := graphSectionFive inverse G 1
    (P ≠ 0 ∨ Q ≠ 0) ∧ P.natDegree ≤ 5 ∧ Q.natDegree ≤ 5 ∧
    (∀ t : Fin 2, ∀ k, |((graphSectionFive inverse G t).coeff k : ℝ)| ≤ X^(14:ℕ)) ∧
    ∀ z : Fin 2 → ℚ, polynomialValue G z =
      integerPolynomialValue P (z (if inverse then 1 else 0)) +
      z (if inverse then 0 else 1)*integerPolynomialValue Q (z (if inverse then 1 else 0)) := by
  classical
  intro inverse X G hG
  let c : Fin 12 → ℤ := fun j => G.coeff (relationExponentFive inverse j)
  have hrec : G = relationPolynomialFive inverse c := by
    ext e
    by_cases he : e ∈ G.support
    · obtain ⟨j,rfl⟩ := exponent_cover inverse e (hG.2.2 e he).1 (hG.2.2 e he).2
      exact ((relation_polynomial_five inverse c).1 j).symm
    · rw [MvPolynomial.notMem_support_iff.mp he]
      obtain hz | ⟨j,hj,hc⟩ := (relation_polynomial_five inverse c).2.2.1 e
      · exact hz.symm
      · rw [hc]
        exact (show c j = 0 by simpa only [c,← hj] using MvPolynomial.notMem_support_iff.mp he).symm
  have heval (z : Fin 2 → ℚ) : polynomialValue G z =
      integerPolynomialValue (graphSectionFive inverse G 0) (z (if inverse then 1 else 0)) +
      z (if inverse then 0 else 1)*integerPolynomialValue (graphSectionFive inverse G 1) (z (if inverse then 1 else 0)) := by
    rw [hrec,(relation_polynomial_five inverse c).2.2.2.2]
    simp only [integerPolynomialValue,rationalPolynomial,graphSectionFive,Polynomial.map_sum,
      Polynomial.map_monomial,Polynomial.eval_finsetSum,Polynomial.eval_monomial,(relation_polynomial_five inverse c).1]
    cases inverse <;> simp [chartMonomialFive,Fin.sum_univ_succ] <;> ring
  refine ⟨?_,section_degree inverse G 0,section_degree inverse G 1,?_,heval⟩
  · by_contra h
    push Not at h
    apply hG.1
    rw [hrec]
    apply (relation_polynomial_five inverse c).2.1.mpr
    ext j
    have hj (t : Fin 2) (k : Fin 6) :
        G.coeff (relationExponentFive inverse ⟨k.val+6*t.val,by omega⟩) = 0 := by
      fin_cases t
      · simpa [section_coeff] using congrArg (fun P : Polynomial ℤ => P.coeff k.val) h.1
      · simpa [section_coeff] using congrArg (fun P : Polynomial ℤ => P.coeff k.val) h.2
    fin_cases j
    · exact hj 0 0
    · exact hj 0 1
    · exact hj 0 2
    · exact hj 0 3
    · exact hj 0 4
    · exact hj 0 5
    · exact hj 1 0
    · exact hj 1 1
    · exact hj 1 2
    · exact hj 1 3
    · exact hj 1 4
    · exact hj 1 5
  · intro t k
    rw [section_coeff]
    split_ifs
    · exact hG.2.1 _
    · simp only [Int.cast_zero,abs_zero]
      positivity

@[simp] private theorem value_mul (A B : Polynomial ℤ) (s : ℚ) :
    integerPolynomialValue (A*B) s = integerPolynomialValue A s*integerPolynomialValue B s := by
  simp [integerPolynomialValue,rationalPolynomial]
@[simp] private theorem value_neg (A : Polynomial ℤ) (s : ℚ) :
    integerPolynomialValue (-A) s = -integerPolynomialValue A s := by
  simp [integerPolynomialValue,rationalPolynomial]

theorem graph_ruling_dispatch_five :
    ∀ P Q D A B : Polynomial ℤ, D ≠ 0 → P = D*(-A) → Q = D*B →
    IsCoprime (rationalPolynomial A) (rationalPolynomial B) → D.natDegree ≤ 5 →
    (rulingRoots D).card ≤ 5 ∧
    (∀ s t : ℚ, t ≠ 0 →
      (integerPolynomialValue P s+t*integerPolynomialValue Q s = 0 ↔
        s ∈ rulingRoots D ∨ (integerPolynomialValue B s ≠ 0 ∧
          integerPolynomialValue A s ≠ 0 ∧ t = integerPolynomialValue A s/integerPolynomialValue B s))) ∧
    ((A = 0 ∨ B = 0) → ∀ s t : ℚ, t ≠ 0 →
      integerPolynomialValue P s+t*integerPolynomialValue Q s = 0 → s ∈ rulingRoots D) ∧
    (max A.natDegree B.natDegree = 0 → ∀ s t : ℚ, t ≠ 0 →
      integerPolynomialValue P s+t*integerPolynomialValue Q s = 0 →
        s ∈ rulingRoots D ∨ t = (A.coeff 0 : ℚ)/(B.coeff 0 : ℚ)) := by
  classical
  intro P Q D A B hD hP hQ hcop hdeg
  have hDm : rationalPolynomial D ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hD
  have hroot (s : ℚ) : s ∈ rulingRoots D ↔ integerPolynomialValue D s = 0 := by
    simp [rulingRoots,Polynomial.mem_roots hDm,Polynomial.IsRoot,integerPolynomialValue]
  have hcard : (rulingRoots D).card ≤ 5 := by
    calc
      _ ≤ (rationalPolynomial D).roots.card := Multiset.toFinset_card_le _
      _ ≤ (rationalPolynomial D).natDegree := Polynomial.card_roots' _
      _ = D.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective D
      _ ≤ 5 := hdeg
  have hno (s : ℚ) : ¬ (integerPolynomialValue A s = 0 ∧ integerPolynomialValue B s = 0) := by
    rintro ⟨ha,hb⟩
    obtain ⟨u,v,huv⟩ := hcop
    have hh := congrArg (Polynomial.eval s) huv
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one] at hh
    change _*integerPolynomialValue A s+_*integerPolynomialValue B s=1 at hh
    rw [ha,hb] at hh
    norm_num at hh
  have hiff (s t : ℚ) (ht : t ≠ 0) :
      integerPolynomialValue P s+t*integerPolynomialValue Q s = 0 ↔
        s ∈ rulingRoots D ∨ (integerPolynomialValue B s ≠ 0 ∧
          integerPolynomialValue A s ≠ 0 ∧ t = integerPolynomialValue A s/integerPolynomialValue B s) := by
    rw [hP,hQ,value_mul,value_mul,value_neg]
    constructor
    · intro hh
      by_cases hs : s ∈ rulingRoots D
      · exact Or.inl hs
      · right
        have hd : integerPolynomialValue D s ≠ 0 := mt (hroot s).mpr hs
        have he : -integerPolynomialValue A s+t*integerPolynomialValue B s=0 := by
          apply (mul_eq_zero.mp (show integerPolynomialValue D s *
            (-integerPolynomialValue A s+t*integerPolynomialValue B s)=0 by nlinarith [hh])).resolve_left hd
        have hb : integerPolynomialValue B s ≠ 0 := by
          intro hb
          exact hno s ⟨by rw [hb] at he; linarith,hb⟩
        have ha : integerPolynomialValue A s ≠ 0 := by
          intro ha
          rw [ha] at he
          exact (mul_ne_zero ht hb) (by linarith)
        exact ⟨hb,ha,(eq_div_iff hb).mpr (by linarith)⟩
    · rintro (hs | ⟨hb,ha,ht⟩)
      · rw [(hroot s).mp hs]; ring
      · rw [ht]; field_simp; ring
  refine ⟨hcard,hiff,?_,?_⟩
  · intro hz s t ht he
    rcases (hiff s t ht).mp he with hs | ⟨hb,ha,he⟩
    · exact hs
    · rcases hz with rfl | rfl <;> simp at *
  · intro hzero s t ht he
    rcases (hiff s t ht).mp he with hs | ⟨hb,ha,he⟩
    · exact Or.inl hs
    · right
      have ha0 := Polynomial.eq_C_of_natDegree_le_zero (show A.natDegree ≤ 0 by omega)
      have hb0 := Polynomial.eq_C_of_natDegree_le_zero (show B.natDegree ≤ 0 by omega)
      have va : integerPolynomialValue A s = (A.coeff 0 : ℚ) := by
        simpa [integerPolynomialValue,rationalPolynomial] using
          congrArg (fun Z : Polynomial ℤ => integerPolynomialValue Z s) ha0
      have vb : integerPolynomialValue B s = (B.coeff 0 : ℚ) := by
        simpa [integerPolynomialValue,rationalPolynomial] using
          congrArg (fun Z : Polynomial ℤ => integerPolynomialValue Z s) hb0
      rwa [va,vb] at he

theorem actual_graph_ruling_decomposition_five :
    ∀ (inverse : Bool) (X : ℝ) (G : SourcePolynomial), 192 ≤ X →
    boundedSourceRelationFive inverse X G → ∃ D A B : Polynomial ℤ,
      boundedSections X D A B ∧ (rulingRoots D).card ≤ 5 ∧
      ∀ n b d u v : ℕ, PairSource n b d u v →
        polynomialValue G (sourcePoint b d u v) = 0 →
          graphRulingCase inverse D A B (sourcePoint b d u v) := by
  classical
  intro inverse X G hX hG
  obtain ⟨hne,hPdeg,hQdeg,hcoeff,heval⟩ := relation_sections_five inverse X G hG
  let P := graphSectionFive inverse G 0
  let Q := graphSectionFive inverse G 1
  obtain ⟨D,A,B,hD,hprim,hP,hQ,hcop,hdegD,hdegA,hdegB⟩ := primitive_gcd_removal P Q hne
  have hDdeg : D.natDegree ≤ 5 := hdegD.trans (max_le hPdeg hQdeg)
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hH : 1 ≤ X^(14:ℕ) := one_le_pow₀ hX1
  have hfactor (Z R : Polynomial ℤ) (hR : R ≠ 0) (hdeg : R.natDegree ≤ 5)
      (hc : ∀ k, |(R.coeff k : ℝ)| ≤ X^(14:ℕ)) (hdv : Z ∣ R) :
      ∀ k, |(Z.coeff k : ℝ)| ≤ X^(15:ℕ) := by
    intro k
    calc
      _ ≤ (2:ℝ)^5*(5+1)*X^(14:ℕ) := integer_factor_height 5 _ hH R hR hdeg hc Z hdv k
      _ = 192*X^(14:ℕ) := by norm_num
      _ ≤ X*X^(14:ℕ) := mul_le_mul_of_nonneg_right hX (pow_nonneg hX0 _)
      _ = _ := by ring
  have hdheight : ∀ k, |(D.coeff k : ℝ)| ≤ X^(15:ℕ) := by
    rcases hne with hp | hq
    · exact hfactor D P hp hPdeg (hcoeff 0) ⟨-A,hP⟩
    · exact hfactor D Q hq hQdeg (hcoeff 1) ⟨B,hQ⟩
  have haheight : ∀ k, |(A.coeff k : ℝ)| ≤ X^(15:ℕ) := by
    by_cases hp : P = 0
    · have ha : A = 0 := neg_eq_zero.mp ((mul_eq_zero.mp (hP.symm.trans hp)).resolve_left hD)
      simp [ha,pow_nonneg hX0]
    · exact hfactor A P hp hPdeg (hcoeff 0) ⟨-D,by rw [hP]; ring⟩
  have hbheight : ∀ k, |(B.coeff k : ℝ)| ≤ X^(15:ℕ) := by
    by_cases hq : Q = 0
    · have hb : B = 0 := (mul_eq_zero.mp (hQ.symm.trans hq)).resolve_left hD
      simp [hb,pow_nonneg hX0]
    · exact hfactor B Q hq hQdeg (hcoeff 1) ⟨D,by rw [hQ]; ring⟩
  obtain ⟨hcard,hdispatch,hdegenerate,hconstant⟩ := graph_ruling_dispatch_five P Q D A B hD hP hQ hcop hDdeg
  refine ⟨D,A,B,⟨hD,hprim,hcop,hDdeg,hdegA.trans hPdeg,hdegB.trans hQdeg,?_⟩,hcard,?_⟩
  · intro R hR k
    simp only [Finset.mem_insert,Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl
    · exact hdheight k
    · exact haheight k
    · exact hbheight k
  · intro n b d u v hs hz
    have hb0 : (b:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs.1
    have hd0 : (d:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs.2.1
    have hu0 : (u:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs.2.2.1
    have hv0 : (v:ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs.2.2.2.1
    apply (hdispatch _ _ ?_).mp
    · rw [← heval]; exact hz
    · cases inverse <;> simp [sourcePoint,hb0,hd0,hu0,hv0]

end
end E365Global.GraphFive
