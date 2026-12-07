import PaperProofs.ShellPrimes
import PaperProofs.SingularCounts
import PaperTargets.FactorInventory

/-! Count the actual original starts on an assigned factor, using any prime
scale above a fixed positive power of the shell cutoff. -/
namespace E365Global
open P0365Subquarter
noncomputable section

noncomputable instance (F : SourcePolynomial) (b d u v p : ℕ) :
    Decidable (goodSourcePrime F b d u v p) := Classical.propDecidable _

/-- One panel works for all original smooth starts and all factors with the
supplied degree and height bound. Its scale can depend on the interval. -/
theorem variable_shell_source_assignment (D : ℕ) (H C γ : ℝ)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∃ (L : ℕ) (x₀ : ℝ), 0 < L ∧ 1 < x₀ ∧ ∀ X R : ℝ, x₀ ≤ X → X^γ ≤ R →
      ∃ s : Finset ℕ, s.card = L ∧
        (∀ p ∈ s, p.Prime ∧ R ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2^(L+1)*R) ∧
        (∀ F : SourcePolynomial, F.totalDegree ≤ D →
          (∀ e, |(F.coeff e : ℝ)| ≤ C*X^H) →
          ∀ n b d u v : ℕ, PairSource n b d u v → (n : ℝ) ≤ 2*X →
            nonsingularSource F b d u v →
            firstGoodPrime F b d u v s ∈ s ∧ goodSourcePrime F b d u v (firstGoodPrime F b d u v s) ∧
              sourceReduction b d u v (firstGoodPrime F b d u v s) ∈
                smoothResidues F (firstGoodPrime F b d u v s)) ∧
        ∀ F : SourcePolynomial, F.totalDegree ≤ D →
          (∑ p ∈ s, ((smoothResidues F p).card : ℝ)) ≤ (L : ℝ)*D*2^(L+1)*R := by
  let K : ℝ := H+2*(D : ℝ)+3
  obtain ⟨L,hL⟩ := exists_nat_gt ((K+1)/γ)
  have hLK : K+1<γ*(L : ℝ) := by
    rw [mul_comm γ]
    exact (div_lt_iff₀ hγ).mp hL
  have hLpos : 0<L := by
    have hk : 0 ≤ K+1 := by dsimp [K]; positivity
    by_contra! h
    have hz : L=0 := by omega
    simp [hz] at hLK
    linarith
  obtain ⟨xw,hxw,hw⟩ := actual_source_witness D H C hH hC
  refine ⟨L,max xw ((2 : ℝ)^K),hLpos,hxw.trans_le (le_max_left _ _),?_⟩
  intro X R hX hscale
  have hxw' := (le_max_left xw ((2 : ℝ)^K)).trans hX
  have htwo := (le_max_right xw ((2 : ℝ)^K)).trans hX
  have hX1 := hxw.trans_le hxw'
  have hX0 : 0<X := by linarith
  have hR : 1≤R := (Real.one_le_rpow hX1.le hγ.le).trans hscale
  have habsorb : (2*X)^K≤X^(K+1) := by
    rw [Real.mul_rpow (by norm_num) hX0.le]
    calc
      _ ≤ X*X^K := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hX0.le _)
      _ = X^(K+1) := by rw [Real.rpow_add hX0 K 1,Real.rpow_one]; ring
  obtain ⟨s,hcard,hs⟩ := bertrand_list L R hR
  refine ⟨s,hcard,hs,?_,?_⟩
  · intro F hD hcoeff n b d u v hsource hn hns
    have hcoeff' (e) : |(F.coeff e : ℝ)|≤C*(2*X)^H := (hcoeff e).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0.le (by linarith) hH) hC)
    obtain ⟨_,hNb,_⟩ := hw (2*X) (by linarith) F hD hcoeff' n b d u v hsource hn hns
    have hprod : (X^γ)^L≤∏ p ∈ s, (p : ℝ) := by
      rw [←hcard,←Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hX0.le _) (fun p hp => hscale.trans (hs p hp).2.1)
    have hstrict : X^(K+1)<(X^γ)^L := by
      rw [←Real.rpow_mul_natCast hX0.le]
      exact Real.rpow_lt_rpow_of_exponent_lt hX1 hLK
    have hsize : (sourceWitness F D b d u v).natAbs<∏ p ∈ s, p := by
      have hh : ((sourceWitness F D b d u v).natAbs : ℝ)<∏ p ∈ s, (p : ℝ) := by
        simp only [Nat.cast_natAbs,Int.cast_abs]
        exact (hNb.trans_le habsorb).trans (hstrict.trans_le hprod)
      have hcast : ((sourceWitness F D b d u v).natAbs : ℝ)<((∏ p ∈ s, p : ℕ) : ℝ) := by
        simpa only [Nat.cast_prod] using hh
      exact_mod_cast hcast
    obtain ⟨hmem,hgood,_⟩ := first_good_assignment F D n b d u v s hsource hns hD
      (fun p hp => (hs p hp).1) hsize
    refine ⟨hmem,hgood,?_⟩
    simp only [smoothResidues,dite_eq_right (hs _ hmem).1.ne_zero,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hgood.2
  · intro F hD
    exact smooth_label_budget F D L R s hD hcard (by linarith) (fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩)

/-- With a bound on each original smooth class at primes above R, charge
all distinct starts on the factor, including the original singular starts. -/
theorem count_factor_of_smooth_class (D K : ℕ) (H C γ : ℝ)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∃ A x₀ : ℝ, 0 < A ∧ 1 < x₀ ∧ ∀ X R : ℝ, x₀ ≤ X → X^γ ≤ R →
      ∀ F : SourcePolynomial, F.totalDegree ≤ D → Irreducible (coarseRationalPolynomial F) →
        (∀ e, |(F.coeff e : ℝ)| ≤ C*X^H) →
        ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
          (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
          (∀ n ∈ S, (n : ℝ) ≤ 2*X) →
          (∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0) →
          (∀ p : ℕ, p.Prime → R ≤ (p : ℝ) → ∀ z : Fin 2 → ZMod p,
            (S.filter fun n => goodSourcePrime F (b n) (d n) (u n) (v n) p ∧
              sourceReduction (b n) (d n) (u n) (v n) p = z).card ≤ K) →
          (S.card : ℝ) ≤ A*R := by
  classical
  obtain ⟨L,x₀,_,hx₀,panels⟩ := variable_shell_source_assignment D H C γ hH hC hγ
  let J : ℝ := (L : ℝ)*D*2^(L+1)
  let σ : ℝ := 2*(D : ℝ)^3
  refine ⟨σ+K*J+1,x₀,by dsimp [σ,J]; positivity,hx₀,?_⟩
  intro X R hX hR F hD hir hcoeff S b d u v hs hsize hzero hclass
  have hR1 : 1≤R := (Real.one_le_rpow (hx₀.trans_le hX).le hγ.le).trans hR
  obtain ⟨s,_,hprime,hassign,hbudget⟩ := panels X R hX hR
  let singular := S.filter fun n => singularRationalPoint F (sourcePoint (b n) (d n) (u n) (v n))
  let T (p : ℕ) (z : Fin 2 → ZMod p) := S.filter fun n =>
    goodSourcePrime F (b n) (d n) (u n) (v n) p ∧ sourceReduction (b n) (d n) (u n) (v n) p = z
  let U (p : ℕ) := (smoothResidues F p).biUnion (T p)
  have hsing : (singular.card : ℝ) ≤ σ := by
    have hh := actual_singular_source_count D F hD hir singular (by
      intro n hn
      obtain ⟨hin,hpoint⟩ := Finset.mem_filter.mp hn
      exact ⟨b n,d n,u n,v n,hs n hin,hpoint⟩)
    dsimp [σ]
    exact_mod_cast hh
  have hU (p : ℕ) (hp : p∈s) : (U p).card ≤ (smoothResidues F p).card*K := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ smoothResidues F p, K := Finset.sum_le_sum
        (fun z _ => hclass p (hprime p hp).1 (hprime p hp).2.1 z)
      _ = _ := by simp [Nat.nsmul_eq_mul]
  have hcover : S ⊆ singular ∪ s.biUnion U := by
    intro n hn
    by_cases hz : singularRationalPoint F (sourcePoint (b n) (d n) (u n) (v n))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn,hz⟩)
    · have hns : nonsingularSource F (b n) (d n) (u n) (v n) := by
        refine ⟨hzero n hn,?_⟩
        by_contra! hh
        exact hz ⟨hzero n hn,hh⟩
      obtain ⟨hp,hg,hz'⟩ := hassign F hD hcoeff n (b n) (d n) (u n) (v n) (hs n hn) (hsize n hn) hns
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hp,
        Finset.mem_biUnion.mpr ⟨_,hz',Finset.mem_filter.mpr ⟨hn,hg,rfl⟩⟩⟩)
  have hc : (S.card : ℝ) ≤ (singular.card : ℝ) + ∑ p ∈ s, ((U p).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have ht : (∑ p ∈ s, ((U p).card : ℝ)) ≤ K*(J*R) := by
    calc
      _ ≤ ∑ p ∈ s, ((smoothResidues F p).card : ℝ)*K := Finset.sum_le_sum (fun p hp => by exact_mod_cast hU p hp)
      _ = (∑ p ∈ s, ((smoothResidues F p).card : ℝ))*K := by rw [Finset.sum_mul]
      _ ≤ (J*R)*K := mul_le_mul_of_nonneg_right (hbudget F hD) (Nat.cast_nonneg K)
      _ = _ := mul_comm _ _
  calc
    (S.card : ℝ) ≤ σ+K*(J*R) := hc.trans (add_le_add hsing ht)
    _ ≤ (σ+K*J+1)*R := by
      have hσ : 0≤σ := by dsimp [σ]; positivity
      nlinarith [mul_nonneg hσ (sub_nonneg.mpr hR1)]

end
end E365Global
