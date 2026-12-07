import PaperTargets.FactorInventory
import PaperProofs.RulingCounts

/-! A factor independent of one of the two coordinates pays only a bounded
number of the published coordinate-ruling counts. -/
namespace E365Global

open P0365Subquarter
noncomputable section

private theorem one_coordinate_polynomial (P : MvPolynomial (Fin 2) ℚ)
    (hP : P ≠ 0) (k : Fin 2) (hk : P.degreeOf k = 0) :
    ∃ p : Polynomial ℚ, p ≠ 0 ∧ p.natDegree ≤ P.totalDegree ∧
      ∀ z : Fin 2 → ℚ, p.eval (z (1-k)) = MvPolynomial.eval z P := by
  classical
  let i := 1-k
  have hi (j : Fin 2) (h : j ≠ i) : j = k := by
    fin_cases k <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  have eSingle (e : Fin 2 →₀ ℕ) (he : e ∈ P.support) :
      e = Finsupp.single i (e i) := by
    ext j
    by_cases hji : j = i
    · subst j
      simp
    · rw [Finsupp.single_eq_of_ne hji, hi j hji]
      exact Nat.eq_zero_of_le_zero (hk ▸ MvPolynomial.monomial_le_degreeOf k he)
  let p : Polynomial ℚ := ∑ e ∈ P.support, Polynomial.monomial (e i) (P.coeff e)
  have hcoeff (e : Fin 2 →₀ ℕ) (he : e ∈ P.support) : p.coeff (e i) = P.coeff e := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem e he]
    · simp
    · intro a ha hae
      apply if_neg
      intro h
      apply hae
      have heq : a i = e i := by first | exact h | exact h.symm
      exact (eSingle a ha).trans ((congrArg (Finsupp.single i) heq).trans (eSingle e he).symm)
  have hp : p ≠ 0 := by
    have hnonempty : P.support.Nonempty := by
      rcases P.support.eq_empty_or_nonempty with hempty | hnonempty
      · exfalso
        apply hP
        ext e
        exact MvPolynomial.notMem_support_iff.mp (by simp [hempty])
      · exact hnonempty
    obtain ⟨e, he⟩ := hnonempty
    intro hz
    have h := hcoeff e he
    rw [hz, Polynomial.coeff_zero] at h
    exact (MvPolynomial.mem_support_iff.mp he) h.symm
  refine ⟨p, hp, ?_, ?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    apply Finset.sum_eq_zero
    intro e he
    have hi' := (MvPolynomial.monomial_le_degreeOf i he).trans (MvPolynomial.degreeOf_le_totalDegree P i)
    exact if_neg (by omega)
  · intro z
    have heval := congrArg (MvPolynomial.eval z) P.as_sum
    simp only [map_sum, MvPolynomial.eval_monomial] at heval
    rw [heval]
    unfold p
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro e he
    rw [Polynomial.eval_monomial]
    have hh : e.prod (fun j a => z j ^ a) = z i ^ e i := by
      nth_rewrite 1 [eSingle e he]
      simp
    rw [hh]

/-- The count follows on the original starts for any nonzero factor
which depends on at most one coordinate. -/
theorem actual_ruling_occurrence_count (hThue : StewartPrimitiveThue) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 32 ≤ X → ∀ F : SourcePolynomial,
      (coarseRationalPolynomial F) ≠ 0 →
      (∃ k : Fin 2, (coarseRationalPolynomial F).degreeOf k = 0) →
      ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
        (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
        (∀ n ∈ S, (n : ℝ) ≤ 2*X) →
        (∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0) →
        (S.card : ℝ) ≤ F.totalDegree*C*X^ε := by
  classical
  obtain ⟨C, hC, hcount⟩ := coordinate_ruling_subpower hThue ε hε
  refine ⟨C, hC, ?_⟩
  intro X hX F hF hdegree S b d u v hs hXn hval
  obtain ⟨k, hk⟩ := hdegree
  obtain ⟨p, hp, hpd, he⟩ := one_coordinate_polynomial _ hF k hk
  let coord (n : ℕ) : ℚ := sourcePoint (b n) (d n) (u n) (v n) (1-k)
  let roots := p.roots.toFinset
  let T (q : ℚ) := S.filter (fun n => coord n = q)
  have hzero (n : ℕ) (hn : n ∈ S) : p.eval (coord n) = 0 := by
    change p.eval (sourcePoint (b n) (d n) (u n) (v n) (1-k)) = 0
    rw [he]
    simpa only [coarseRationalPolynomial, MvPolynomial.eval_map, polynomialValue] using hval n hn
  have hcover : S ⊆ roots.biUnion T := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨coord n, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hzero n hn)),
      Finset.mem_filter.mpr ⟨hn, rfl⟩⟩
  have hsub (q : ℚ) : ((T q).card : ℝ) ≤ C*X^ε := by
    apply hcount X hX (1-k) q
    intro n hn
    obtain ⟨hn, hq⟩ := Finset.mem_filter.mp hn
    exact ⟨hXn n hn, b n, d n, u n, v n, hs n hn, hq⟩
  have hroots : roots.card ≤ F.totalDegree := by
    have hD : (coarseRationalPolynomial F).totalDegree ≤ F.totalDegree := by
      unfold coarseRationalPolynomial MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective F (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans (hpd.trans hD))
  have hcard : (S.card : ℝ) ≤ ∑ q ∈ roots, ((T q).card : ℝ) := by
    have hc : S.card ≤ ∑ q ∈ roots, (T q).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hc
  calc
    _ ≤ ∑ q ∈ roots, C*X^ε := hcard.trans (Finset.sum_le_sum (fun q _ => hsub q))
    _ = (roots.card : ℝ)*(C*X^ε) := by simp
    _ ≤ (F.totalDegree : ℝ)*(C*X^ε) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hroots) (by positivity)
    _ = _ := by ring

end
end E365Global
