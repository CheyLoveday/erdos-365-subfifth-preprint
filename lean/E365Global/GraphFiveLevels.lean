import PaperProofs.ClassCounts
import E365M1.StewartInput

/-! Select a nonproportional low pair or a primitive irreducible factor through degree seventeen, keeping both signs on every nonzero level. The unique-factorization and finite-fiber arguments extend the published CF15 proofs. -/
namespace E365Global.GraphFive
open P0365Subquarter
noncomputable section
set_option autoImplicit false

open UniqueFactorizationMonoid

def binaryFactorDispatchSeventeen (Q : SourcePolynomial) : Prop :=
  (∃ G H : SourcePolynomial, lowBinaryFactorPair G H ∧ G ∣ Q ∧ H ∣ Q) ∨
    ∃ f : Polynomial ℤ, f.IsPrimitive ∧ Irreducible (rationalPolynomial f) ∧
      3 ≤ f.natDegree ∧ f.natDegree ≤ 17 ∧ f.homogenize f.natDegree ∣ Q

private theorem full_homogenize_power (f : Polynomial ℤ) (k : ℕ) :
    (f^k).homogenize (f.natDegree*k)=(f.homogenize f.natDegree)^k := by
  apply Polynomial.homogenize_eq_of_isHomogeneous
  · simpa only [Nat.mul_comm] using (Polynomial.isHomogeneous_homogenize (n := f.natDegree) f).pow k
  · simp [Polynomial.aeval_homogenize_X_one f le_rfl]

theorem primitive_factor_dispatch_seventeen :
    ∀ (Q : SourcePolynomial) (N : ℕ), Q.IsHomogeneous N → binaryContent Q=1 → N ≤ 17 →
    (∀ (G : SourcePolynomial) (d k : ℕ) (a : ℤ), G.IsHomogeneous d →
      (d=1 ∨ d=2) → Q ≠ MvPolynomial.C a*G^k) → binaryFactorDispatchSeventeen Q := by
  classical
  intro Q N hhom hc hN hnon
  let P := binaryDehomogenize Q
  obtain ⟨hQ,hP,hPn,hdeg,hform⟩ := primitive_dehomogenization Q N hhom hc
  change P.IsPrimitive at hP
  change P ≠ 0 at hPn
  change P.natDegree ≤ N at hdeg
  change P.homogenize N=Q at hform
  have hPpos : 0<P.natDegree := by
    by_contra hn
    have hz : P.natDegree=0 := by omega
    have he := Polynomial.eq_C_of_natDegree_eq_zero hz
    apply hnon (MvPolynomial.X 1) 1 N (P.coeff 0) (MvPolynomial.isHomogeneous_X ℤ 1) (Or.inl rfl)
    rw [← hform,he,Polynomial.homogenize_C]; simp
  have hnotunit := Polynomial.not_isUnit_of_natDegree_pos P hPpos
  obtain ⟨f,hfmem⟩ := exists_mem_normalizedFactors hPn hnotunit
  have hif := irreducible_of_normalized_factor f hfmem
  have hfdvd := dvd_of_mem_normalizedFactors hfmem
  have hfdata := primitive_irreducible_factor P f hP hif hfdvd
  have hflift := homogeneous_factor_lift P f N hP hfdvd hdeg
  rw [hform] at hflift
  by_cases hhigh : ∃ g ∈ normalizedFactors P, 3 ≤ g.natDegree
  · obtain ⟨g,hg,hgd⟩ := hhigh
    have hgdvd := dvd_of_mem_normalizedFactors hg
    have hgi := irreducible_of_normalized_factor g hg
    have hgp := primitive_irreducible_factor P g hP hgi hgdvd
    have hglift := homogeneous_factor_lift P g N hP hgdvd hdeg
    rw [hform] at hglift
    exact Or.inr ⟨g,hgp.1,hgp.2.2,hgd,hglift.2.2.1.trans hN,hglift.2.2.2.2⟩
  have hsmall (g : Polynomial ℤ) (hg : g ∈ normalizedFactors P) : g.natDegree=1 ∨ g.natDegree=2 := by
    have hp := (primitive_irreducible_factor P g hP (irreducible_of_normalized_factor g hg)
      (dvd_of_mem_normalizedFactors hg)).2.1
    have hh : ¬3≤g.natDegree := by intro h; exact hhigh ⟨g,hg,h⟩
    omega
  by_cases hgap : P.natDegree<N
  · left
    refine ⟨MvPolynomial.X 1,f.homogenize f.natDegree,infinity_low_factor_pair f (hsmall f hfmem),?_,hflift.2.2.2.2⟩
    rw [← hform,homogenization_padding P N hdeg]
    exact (dvd_pow_self (MvPolynomial.X 1 : SourcePolynomial) (by omega : N-P.natDegree ≠ 0)).trans (dvd_mul_left _ _)
  by_cases hother : ∃ g ∈ normalizedFactors P, g ≠ f
  · obtain ⟨g,hg,hgf⟩ := hother
    have hgdvd := dvd_of_mem_normalizedFactors hg
    have hgi := irreducible_of_normalized_factor g hg
    have hgp := primitive_irreducible_factor P g hP hgi hgdvd
    have hglift := homogeneous_factor_lift P g N hP hgdvd hdeg
    rw [hform] at hglift
    have hna : ¬ Associated f g := by
      intro ha
      exact hgf (mem_normalizedFactors_eq_of_associated hfmem hg ha).symm
    exact Or.inl ⟨f.homogenize f.natDegree,g.homogenize g.natDegree,
      distinct_low_factor_pair f g hfdata.1 hgp.1 hif hgi hna (hsmall f hfmem) (hsmall g hg),
      hflift.2.2.2.2,hglift.2.2.2.2⟩
  have huniq : ∀ {m : Polynomial ℤ}, m ∈ normalizedFactors P → m=f := by
    intro m hm
    by_contra hn
    exact hother ⟨m,hm,hn⟩
  obtain ⟨k,ha⟩ := exists_associated_prime_pow_of_unique_normalized_factor huniq hPn
  obtain ⟨u,hu⟩ := ha
  obtain ⟨a,hau,haeq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have he : P=Polynomial.C a*f^k := by rw [← hu,← haeq,mul_comm]
  have ha0 : a ≠ 0 := hau.ne_zero
  have hNd : N=f.natDegree*k := by
    calc
      _ = P.natDegree := by omega
      _ = (f^k).natDegree := by rw [he,Polynomial.natDegree_C_mul ha0]
      _ = _ := by simpa only [Nat.mul_comm] using Polynomial.natDegree_pow f k
  exfalso
  apply hnon (f.homogenize f.natDegree) f.natDegree k a
    (Polynomial.isHomogeneous_homogenize (n := f.natDegree) f) (hsmall f hfmem)
  rw [← hform,he,Polynomial.homogenize_C_mul,hNd,full_homogenize_power]

theorem pullback_dispatch (A B : Polynomial ℤ) (hr : 1 ≤ graphDegree A B)
    (hu : graphDegree A B ≤ 5) (hcop : IsCoprime (rationalPolynomial A) (rationalPolynomial B))
    (inverse : Bool) : binaryFactorDispatchSeventeen (binaryPrimitivePart (graphPullback inverse A B)) := by
  obtain ⟨ha,hb⟩ := mixed_sections_nonzero A B hr hcop
  obtain ⟨_,_,hh,hn⟩ := homogeneous_pullback inverse A B
  obtain ⟨hc,hprim,hform,_⟩ := binary_content_removal _ (hn ha hb).1
  have hcz : (binaryContent (graphPullback inverse A B) : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  apply primitive_factor_dispatch_seventeen _ (graphPullbackDegree inverse (graphDegree A B))
    (homogeneous_scalar_cancellation _ _ _ _ hcz hform hh) hprim
  · cases inverse <;> dsimp [graphPullbackDegree] <;> omega
  · exact primitive_small_power_transfer _ _ _ hform (homogeneous_small_power_exclusion A B hr hcop inverse)

theorem irreducible_thue_level_seventeen :
    E365M1.StewartThroughSeventeen → ∀ f : Polynomial ℤ, f.IsPrimitive →
    Irreducible (rationalPolynomial f) → 3 ≤ f.natDegree → f.natDegree ≤ 17 →
    ∀ h : ℤ, h ≠ 0 → ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, primitiveBinaryPoint z ∧ MvPolynomial.eval z (f.homogenize f.natDegree)=h) →
      S.card ≤ 2800*f.natDegree*f.natDegree^(primeSupportCount h.natAbs) := by
  intro hThue f hf hirr hd hdu h hh S hS
  obtain ⟨hc,_,_,_,hsep⟩ := high_factor_thue_admissibility f hf hirr hd
  have hs := hThue f hc hsep hd hdu h hh S hS
  simpa only [pow_add,pow_one,mul_assoc] using hs

private theorem finite_fiber_bound {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (k : ℕ) (hmap : ∀ z ∈ S, f z ∈ T)
    (hfib : ∀ r ∈ T, (S.filter (fun z => f z=r)).card ≤ k) : S.card ≤ T.card*k := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := T) (fun z hz => hmap z hz)]
  calc
    _ ≤ ∑ r ∈ T, k := Finset.sum_le_sum hfib
    _ = _ := by simp

private def signedLevelDivisors (h : ℤ) : Finset ℤ :=
  (h.natAbs.divisors.image (fun n : ℕ => (n:ℤ))) ∪
    (h.natAbs.divisors.image (fun n : ℕ => -(n:ℤ)))

private theorem signed_divisor_mem (h a : ℤ) (hh : h ≠ 0) (ha : a ∣ h) :
    a ∈ signedLevelDivisors h := by
  classical
  have hn : a.natAbs ∈ h.natAbs.divisors := Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr ha,by simpa using hh⟩
  apply Finset.mem_union.mpr
  by_cases hp : 0 ≤ a
  · left
    refine Finset.mem_image.mpr ⟨a.natAbs,hn,?_⟩
    rw [Int.natCast_natAbs,abs_of_nonneg hp]
  · right
    refine Finset.mem_image.mpr ⟨a.natAbs,hn,?_⟩
    rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hp),neg_neg]

private theorem signed_divisor_nonzero (h a : ℤ) (ha : a ∈ signedLevelDivisors h) : a ≠ 0 := by
  classical
  have hn (n : ℕ) (hm : n ∈ h.natAbs.divisors) : n ≠ 0 := by
    intro hz
    have hd := (Nat.mem_divisors.mp hm).1
    have hh := (Nat.mem_divisors.mp hm).2
    exact hh (zero_dvd_iff.mp (by simpa [hz] using hd))
  rcases Finset.mem_union.mp ha with hp | hm
  · obtain ⟨n,hnd,he⟩ := Finset.mem_image.mp hp
    intro hz
    have hc : (n:ℤ)=0 := he.trans hz
    exact hn n hnd (by exact_mod_cast hc)
  · obtain ⟨n,hnd,he⟩ := Finset.mem_image.mp hm
    intro hz
    have hc : (n:ℤ)=0 := neg_eq_zero.mp (he.trans hz)
    exact hn n hnd (by exact_mod_cast hc)

private theorem signed_divisors_card (h : ℤ) : (signedLevelDivisors h).card ≤ 2*h.natAbs.divisors.card := by
  classical
  exact (Finset.card_union_le _ _).trans
    ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by omega))

private theorem signed_divisor_abs_dvd (h a : ℤ) (ha : a ∈ signedLevelDivisors h) : a.natAbs ∣ h.natAbs := by
  classical
  rcases Finset.mem_union.mp ha with hp | hm
  · obtain ⟨n,hnd,rfl⟩ := Finset.mem_image.mp hp
    simpa using Nat.dvd_of_mem_divisors hnd
  · obtain ⟨n,hnd,rfl⟩ := Finset.mem_image.mp hm
    simpa using Nat.dvd_of_mem_divisors hnd

theorem high_factor_level_budget_seventeen :
    E365M1.StewartThroughSeventeen → ∀ (Q : SourcePolynomial) (f : Polynomial ℤ),
    f.IsPrimitive → Irreducible (rationalPolynomial f) → 3 ≤ f.natDegree →
    f.natDegree ≤ 17 → f.homogenize f.natDegree ∣ Q →
    ∀ h : ℤ, h ≠ 0 → ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, primitiveBinaryPoint z ∧ MvPolynomial.eval z Q=h) →
      S.card ≤ 95200*divisorCount h.natAbs*f.natDegree^(primeSupportCount h.natAbs) := by
  classical
  intro hThue Q f hf hirr hd hdu hfdvd h hh S hS
  let F := f.homogenize f.natDegree
  let value : (Fin 2 → ℤ) → ℤ := fun z => MvPolynomial.eval z F
  have hmap (z : Fin 2 → ℤ) (hz : z ∈ S) : value z ∈ signedLevelDivisors h := by
    obtain ⟨K,hK⟩ := hfdvd
    have hdiv : value z ∣ h := by
      refine ⟨MvPolynomial.eval z K,?_⟩
      rw [← (hS z hz).2,hK,map_mul]
    exact signed_divisor_mem h (value z) hh hdiv
  have hfib (r : ℤ) (hr : r ∈ signedLevelDivisors h) :
      (S.filter (fun z => value z=r)).card ≤ 47600*f.natDegree^(primeSupportCount h.natAbs) := by
    have hrn := signed_divisor_nonzero h r hr
    have hprec := irreducible_thue_level_seventeen hThue f hf hirr hd hdu r hrn
      (S.filter (fun z => value z=r)) (by
        intro z hz
        obtain ⟨hzS,he⟩ := Finset.mem_filter.mp hz
        exact ⟨(hS z hzS).1,he⟩)
    have hsupport : primeSupportCount r.natAbs ≤ primeSupportCount h.natAbs :=
      Finset.card_le_card (Nat.primeFactors_mono (signed_divisor_abs_dvd h r hr) (by simpa using hh))
    have hp := pow_le_pow_right₀ (show 1≤f.natDegree by omega) hsupport
    calc
      _ ≤ 2800*f.natDegree*f.natDegree^(primeSupportCount r.natAbs) := hprec
      _ ≤ 2800*f.natDegree*f.natDegree^(primeSupportCount h.natAbs) := Nat.mul_le_mul_left _ hp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hc := finite_fiber_bound S (signedLevelDivisors h) value
    (47600*f.natDegree^(primeSupportCount h.natAbs)) hmap hfib
  calc
    S.card ≤ (signedLevelDivisors h).card*(47600*f.natDegree^(primeSupportCount h.natAbs)) := hc
    _ ≤ (2*divisorCount h.natAbs)*(47600*f.natDegree^(primeSupportCount h.natAbs)) :=
      Nat.mul_le_mul_right _ (signed_divisors_card h)
    _ = _ := by ring

theorem selected_factor_level_budget_seventeen :
    E365M1.StewartThroughSeventeen → ∀ Q : SourcePolynomial, binaryFactorDispatchSeventeen Q →
    ∀ h : ℤ, h ≠ 0 → ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, primitiveBinaryPoint z ∧ MvPolynomial.eval z Q=h) →
      S.card ≤ 16*(divisorCount h.natAbs)^2+
        95200*divisorCount h.natAbs*17^(primeSupportCount h.natAbs) := by
  intro hThue Q hdispatch
  rcases hdispatch with ⟨G,H,hpair,hG,hH⟩ | ⟨f,hf,hirr,hd,hdu,hdiv⟩
  · intro h hh S hS
    exact (low_factor_divisor_budget Q G H hpair hG hH h hh S hS).trans (Nat.le_add_right _ _)
  · intro h hh S hS
    have hcount := high_factor_level_budget_seventeen hThue Q f hf hirr hd hdu hdiv h hh S hS
    have hp : f.natDegree^(primeSupportCount h.natAbs) ≤ 17^(primeSupportCount h.natAbs) :=
      Nat.pow_le_pow_left hdu _
    exact (hcount.trans (Nat.mul_le_mul_left _ hp)).trans (Nat.le_add_left _ _)

end
end E365Global.GraphFive
