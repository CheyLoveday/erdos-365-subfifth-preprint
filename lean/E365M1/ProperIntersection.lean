import PaperProofs.CanonicalSource
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.FractionRing

/-! Elimination on the original primitive ratio pair. The Sylvester degree
estimate follows the pinned Subquarter singular-point proof. Here the second
polynomial is an independent relation on the class. -/
namespace E365M1
open P0365Subquarter
noncomputable section
private abbrev Bivar := Polynomial (Polynomial ℚ)

private theorem polynomial_det_degree (n D : ℕ)
    (A : Matrix (Fin n) (Fin n) (Polynomial ℚ))
    (hA : ∀ i j, (A i j).natDegree≤D) : A.det.natDegree≤n*D := by
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hp : (∏ i, A (σ i) i).natDegree≤n*D := by
    calc
      _ ≤ ∑ i, (A (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum (fun i _ => hA (σ i) i)
      _ = n*D := by simp
  exact Polynomial.natDegree_mul_le.trans (by
    simpa only [Polynomial.natDegree_intCast,zero_add] using hp)

private theorem resultant_degree (P Q : Bivar) (m n D : ℕ)
    (hP : ∀ k, (P.coeff k).natDegree≤D) (hQ : ∀ k, (Q.coeff k).natDegree≤D) :
    (P.resultant Q m n).natDegree≤(m+n)*D := by
  unfold Polynomial.resultant
  apply polynomial_det_degree
  intro i j
  induction j using Fin.addCases <;>
    simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right]
  all_goals split_ifs
  all_goals first | exact hP _ | exact hQ _ | simp

private theorem projected_root_card (P : Polynomial ℚ) (hp : P ≠ 0) (S : Finset ℚ)
    (hs : ∀ x ∈ S, P.eval x = 0) : S.card ≤ P.natDegree := by
  classical
  have sub : S ⊆ P.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hs x hx))
  exact (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))

private theorem proper_resultant_ne (P Q : Bivar) (hP : Irreducible P) (hm : 0 < P.natDegree)
    (hdiv : ¬ P ∣ Q) : P.resultant Q ≠ 0 := by
  let K := FractionRing (Polynomial ℚ)
  let φ : Polynomial ℚ →+* K := algebraMap _ _
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have hprim := hP.isPrimitive hm.ne'
  have hir : Irreducible (P.map φ) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hP
  have cop := (hir.isCoprime_or_dvd (Q.map φ)).resolve_right
    (fun h => hdiv ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr h))
  have hn := Polynomial.resultant_ne_zero (P.map φ) (Q.map φ) cop
  intro hz
  apply hn
  simp only [Polynomial.natDegree_map_eq_of_injective hi, Polynomial.resultant_map_map, hz, map_zero]

private theorem full_fiber_impossible (P : Bivar) (hP : Irreducible P)
    (hm : 0 < P.natDegree) (x : ℚ) : P.map (Polynomial.evalRingHom x) ≠ 0 := by
  intro hz
  let l : Polynomial ℚ := Polynomial.X - Polynomial.C x
  have hd : Polynomial.C l ∣ P := by
    apply (Polynomial.C_dvd_iff_dvd_coeff l P).mpr
    intro k
    apply Polynomial.dvd_iff_isRoot.mpr
    have hh := congrArg (fun z : Polynomial ℚ => z.coeff k) hz
    simpa [Polynomial.coeff_map] using hh
  have hu := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp (hP.isPrimitive hm.ne') l hd
  exact (hu.map (Polynomial.evalRingHom x)).ne_zero (by simp [l])

/-- Two distinct curves bound the number of distinct original starts.
The outer variable is the first source ratio. The second ratio indexes
the projected fibers. The bound is uniform in both polynomials' heights. -/
theorem proper_intersection_source_count (P Q : Polynomial (Polynomial ℚ)) (D : ℕ)
    (hP : Irreducible P) (hm : 0 < P.natDegree) (hdiv : ¬ P ∣ Q)
    (hPc : ∀ k, (P.coeff k).natDegree ≤ D) (hQc : ∀ k, (Q.coeff k).natDegree ≤ D)
    (S : Finset ℕ) (b d u v : ℕ → ℕ)
    (hs : ∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n))
    (hz : ∀ n ∈ S, P.evalEval ((v n : ℚ)/u n) ((b n : ℚ)/d n) = 0 ∧
      Q.evalEval ((v n : ℚ)/u n) ((b n : ℚ)/d n) = 0) :
    S.card ≤ ((P.natDegree+Q.natDegree)*D)*P.natDegree := by
  classical
  let x (n : ℕ) : ℚ := (v n : ℚ)/u n
  let y (n : ℕ) : ℚ := (b n : ℚ)/d n
  let V := S.image x
  let fiber (t : ℚ) := S.filter (fun n => x n=t)
  have hR := proper_resultant_ne P Q hP hm hdiv
  have hroots (t : ℚ) (ht : t ∈ V) : (P.resultant Q).eval t = 0 := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨A,B,_,_,hAB⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl hm.ne')
    have hh := congrArg (Polynomial.evalEval (x n) (y n)) hAB
    obtain ⟨hp,hq⟩ := hz n hn
    change P.evalEval (x n) (y n) = 0 at hp
    change Q.evalEval (x n) (y n) = 0 at hq
    simpa [hp,hq,Polynomial.evalEval_C] using hh.symm
  have hcard := (projected_root_card _ hR V hroots).trans (resultant_degree P Q _ _ D hPc hQc)
  have hf (t : ℚ) (_ht : t ∈ V) : (fiber t).card ≤ P.natDegree := by
    have hinj : Set.InjOn y (↑(fiber t) : Set ℕ) := by
      intro n hn m hm he
      obtain ⟨hn,hnt⟩ := Finset.mem_filter.mp hn
      obtain ⟨hm,hmt⟩ := Finset.mem_filter.mp hm
      exact source_ratio_injection n m _ _ _ _ _ _ _ _ (hs n hn) (hs m hm)
        (Prod.ext he (hnt.trans hmt.symm))
    calc
      (fiber t).card = ((fiber t).image y).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (P.map (Polynomial.evalRingHom t)).natDegree := by
        apply projected_root_card _ (full_fiber_impossible P hP hm t)
        intro a ha
        obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hn,hnt⟩ := Finset.mem_filter.mp hn
        rw [← hnt, Polynomial.map_evalRingHom_eval]
        exact (hz n hn).1
      _ ≤ P.natDegree := Polynomial.natDegree_map_le
  have sub : S ⊆ V.biUnion fiber := by
    intro n hn
    exact Finset.mem_biUnion.mpr ⟨x n, Finset.mem_image.mpr ⟨n,hn,rfl⟩, Finset.mem_filter.mpr ⟨hn,rfl⟩⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_biUnion_le_card_mul V fiber P.natDegree hf).trans
    (Nat.mul_le_mul_right _ hcard))

end
end E365M1
