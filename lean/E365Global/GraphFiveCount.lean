import E365Global.GraphFiveSections
import E365Global.GraphFiveLevels

/-! One integral resultant controls all primitive signed levels. Degree seventeen costs at most five powers of the divisor count for prime support. The fixed content costs one signed level per gcd and sign, giving a ninth power after summation. -/
namespace E365Global.GraphFive
open P0365Subquarter
noncomputable section
set_option autoImplicit false

theorem actual_mixed_resultant_five :
    ∀ (X : ℝ) (D A B : Polynomial ℤ), 32 ≤ X → boundedSections X D A B →
    1 ≤ graphDegree A B → fullGraphResultant A B ≠ 0 ∧
      |(fullGraphResultant A B : ℝ)| ≤ 3628800*X^(150:ℕ) ∧
      ∀ x y : ℤ, IsCoprime x y →
        (Int.gcd (homogeneousGraphValue A (graphDegree A B) x y)
          (homogeneousGraphValue B (graphDegree A B) x y) : ℤ) ∣ fullGraphResultant A B := by
  classical
  intro X D A B hX hdata hr
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hA : A.natDegree ≤ graphDegree A B := le_max_left _ _
  have hB : B.natDegree ≤ graphDegree A B := le_max_right _ _
  have hr5 : graphDegree A B ≤ 5 := max_le hdata.2.2.2.2.1 hdata.2.2.2.2.2.1
  have hcoefA := hdata.2.2.2.2.2.2 A (by simp)
  have hcoefB := hdata.2.2.2.2.2.2 B (by simp)
  refine ⟨full_resultant_nonzero A B hr hdata.2.2.1,?_,?_⟩
  · calc
      _ ≤ ((2*graphDegree A B).factorial : ℝ)*(X^(15:ℕ))^(2*graphDegree A B) :=
        resultant_height A B _ _ (pow_nonneg hX0 _) hcoefA hcoefB
      _ ≤ 3628800*X^(150:ℕ) := by
        apply mul_le_mul
        · have hh := Nat.factorial_le (show 2*graphDegree A B ≤ 10 by omega)
          norm_num [Nat.factorial] at hh ⊢
          exact_mod_cast hh
        · rw [← pow_mul]
          exact pow_le_pow_right₀ hX1 (by omega)
        · positivity
        · norm_num
  · intro x y hxy
    exact evaluated_gcd A B _ hr hA hB x y hxy

theorem actual_source_resultant_level_five :
    ∀ (X : ℝ) (D A B : Polynomial ℤ), 32 ≤ X → boundedSections X D A B →
    1 ≤ graphDegree A B → fullGraphResultant A B ≠ 0 ∧
      |(fullGraphResultant A B : ℝ)| ≤ 3628800*X^(150:ℕ) ∧
      ∀ (inverse : Bool) (n b d u v : ℕ), PairSource n b d u v →
        sourceGraphBranch inverse A B b d u v →
          sourceGraphGCD inverse A B b d u v ∣ (fullGraphResultant A B).natAbs ∧
          signedGraphRecovery inverse A B b d u v ∧ reducedGraphLevel inverse A B b d u v := by
  intro X D A B hX hd hr
  obtain ⟨hR,hbound,hgcd⟩ := actual_mixed_resultant_five X D A B hX hd hr
  refine ⟨hR,hbound,?_⟩
  intro inverse n b d u v hs hbranch
  have hprimitive : IsCoprime (graphParameter inverse b d u v 0) (graphParameter inverse b d u v 1) := by
    cases inverse
    · simpa [graphParameter] using (primitive_ratios n b d u v hs).1.isCoprime
    · simpa [graphParameter] using (primitive_ratios n b d u v hs).2.1.isCoprime
  have hdiv : sourceGraphGCD inverse A B b d u v ∣ (fullGraphResultant A B).natAbs :=
    Int.natCast_dvd.mp (hgcd _ _ hprimitive)
  have hrec : signedGraphRecovery inverse A B b d u v := by
    cases inverse
    · exact direct_source_recovery A B n b d u v hs hbranch
    · exact inverse_source_recovery A B n b d u v hs hbranch
  refine ⟨hdiv,hrec,?_⟩
  obtain ⟨σ,hσ,hg,hnum,hden,hlevel⟩ := hrec
  have hsign : (if inverse then σ else (1:ℤ))=1 ∨ (if inverse then σ else (1:ℤ)) = -1 := by
    cases inverse
    · exact Or.inl rfl
    · exact hσ
  obtain ⟨hc,hprim,hfactor,hcdiv,h,hh,hval,heq,hhdiv⟩ := admitted_content_level
    (graphPullback inverse A B) (graphParameter inverse b d u v)
    (sourceGraphGCD inverse A B b d u v) (graphLevelPower inverse)
    (if inverse then σ else 1) hg hsign hlevel
  exact ⟨hc,hprim,hfactor,hcdiv,h,hh,hval,heq.trans hlevel.symm,hhdiv⟩

theorem resultant_level_charges_five :
    ∀ R g h ℓ : ℕ, R ≠ 0 → g ∣ R → h ∣ g^ℓ → ℓ ≤ 3 →
    divisorCount h ≤ (divisorCount R)^3 ∧
    (∀ d : ℕ, d ≤ 17 → d^(primeSupportCount h) ≤ (divisorCount R)^5) ∧
    16*(divisorCount h)^2 ≤ 16*(divisorCount R)^6 := by
  intro R g h ℓ hR hg hh he
  obtain ⟨hgn,hhn,hs⟩ := prime_support_level R g h ℓ hR hg hh
  have hτR : 1 ≤ divisorCount R := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hR⟩⟩
  have hτg := divisor_card_dvd g R hR hg
  have hτh : divisorCount h ≤ (divisorCount R)^3 := by
    calc
      _ ≤ divisorCount (g^ℓ) := divisor_card_dvd h (g^ℓ) (pow_ne_zero _ hgn) hh
      _ ≤ (divisorCount g)^ℓ := divisor_card_pow g ℓ
      _ ≤ (divisorCount R)^ℓ := Nat.pow_le_pow_left hτg ℓ
      _ ≤ _ := pow_le_pow_right₀ hτR he
  refine ⟨hτh,?_,?_⟩
  · intro d hd
    have hw : primeSupportCount h ≤ primeSupportCount R := Finset.card_le_card hs
    calc
      _ ≤ 32^(primeSupportCount h) := Nat.pow_le_pow_left (by omega) _
      _ ≤ 32^(primeSupportCount R) := pow_le_pow_right₀ (by decide) hw
      _ = (2^(primeSupportCount R))^5 := by
        change (2^5)^(primeSupportCount R)=(2^(primeSupportCount R))^5
        rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (support_divisor_lower R hR) 5
  · calc
      _ ≤ 16*((divisorCount R)^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hτh 2)
      _ = _ := by rw [← pow_mul]

theorem fixed_content_level_bound_five :
    E365M1.StewartThroughSeventeen → ∀ (Q : SourcePolynomial) (c R g ell : ℕ) (σ : ℤ),
    binaryFactorDispatchSeventeen Q → 0<c → R≠0 → g∣R → ell≤3 → (σ=1 ∨ σ= -1) →
    ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, primitiveBinaryPoint z ∧
        (c:ℤ)*MvPolynomial.eval z Q=σ*(g:ℤ)^ell) →
      S.card≤95216*(divisorCount R)^8 := by
  classical
  intro hThue Q c R g ell σ hdispatch hc hR hg hell hσ S hS
  by_cases hempty : S=∅
  · simp [hempty]
  obtain ⟨z₀,hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  let h := MvPolynomial.eval z₀ Q
  have heq : (c:ℤ)*h=σ*(g:ℤ)^ell := (hS z₀ hz₀).2
  have hcZ : (c:ℤ)≠0 := by exact_mod_cast Nat.ne_of_gt hc
  have hg₀ : g≠0 := by
    intro hz
    exact hR (zero_dvd_iff.mp (by simpa [hz] using hg))
  have hgZ : (g:ℤ)≠0 := by exact_mod_cast hg₀
  have hσ₀ : σ≠0 := by rcases hσ with rfl | rfl <;> norm_num
  have hnonzero : σ*(g:ℤ)^ell≠0 := mul_ne_zero hσ₀ (pow_ne_zero _ hgZ)
  have hh : h≠0 := by intro hz; rw [hz,mul_zero] at heq; exact hnonzero heq.symm
  have habs : c*h.natAbs=g^ell := by
    have ha := congrArg Int.natAbs heq
    rcases hσ with rfl | rfl <;> simpa [Int.natAbs_mul] using ha
  have hdiv : h.natAbs ∣ g^ell := by rw [←habs]; exact dvd_mul_left _ _
  have hlevel := selected_factor_level_budget_seventeen hThue Q hdispatch h hh S (by
    intro z hz
    exact ⟨(hS z hz).1,mul_left_cancel₀ hcZ ((hS z hz).2.trans heq.symm)⟩)
  obtain ⟨htau,hpow,hlow⟩ := resultant_level_charges_five R g h.natAbs ell hR hg hdiv hell
  have htauR : 1≤divisorCount R := by
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hR⟩⟩)
  have hp68 : (divisorCount R)^6≤(divisorCount R)^8 := pow_le_pow_right₀ htauR (by decide : 6≤8)
  have hhigh : 95200*divisorCount h.natAbs*17^(primeSupportCount h.natAbs)≤
      95200*(divisorCount R)^8 := by
    calc
      _ ≤ (95200*(divisorCount R)^3)*(divisorCount R)^5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ htau) (hpow 17 le_rfl)
      _ = _ := by ring
  calc
    S.card ≤ 16*(divisorCount h.natAbs)^2+
        95200*divisorCount h.natAbs*17^(primeSupportCount h.natAbs) := hlevel
    _ ≤ 16*(divisorCount R)^6+95200*(divisorCount R)^8 := add_le_add hlow hhigh
    _ ≤ 16*(divisorCount R)^8+95200*(divisorCount R)^8 :=
      add_le_add (Nat.mul_le_mul_left 16 hp68) le_rfl
    _ = _ := by ring

private theorem finite_fiber_bound {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (k : ℕ) (hmap : ∀ z ∈ S, f z ∈ T)
    (hfib : ∀ r ∈ T, (S.filter (fun z => f z=r)).card ≤ k) : S.card ≤ T.card*k := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := T) (fun z hz => hmap z hz)]
  calc
    _ ≤ ∑ r ∈ T, k := Finset.sum_le_sum hfib
    _ = _ := by simp

theorem fixed_content_divisor_count_five :
    E365M1.StewartThroughSeventeen → ∀ (Q : SourcePolynomial) (c R ell : ℕ),
    binaryFactorDispatchSeventeen Q → 0<c → R≠0 → ell≤3 →
    ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, primitiveBinaryPoint z ∧ ∃ (g : ℕ) (σ : ℤ),
        g∣R ∧ (σ=1 ∨ σ= -1) ∧ (c:ℤ)*MvPolynomial.eval z Q=σ*(g:ℤ)^ell) →
      S.card≤190432*(divisorCount R)^9 := by
  classical
  intro hThue Q c R ell hdispatch hc hR hell S hS
  let T := R.divisors.product ({1,-1}:Finset ℤ)
  have hchoose : ∀ z : Fin 2 → ℤ, ∃ l : ℕ × ℤ, z∈S →
      l∈T ∧ (c:ℤ)*MvPolynomial.eval z Q=l.2*(l.1:ℤ)^ell := by
    intro z
    by_cases hz : z∈S
    · obtain ⟨g,σ,hg,hσ,he⟩ := (hS z hz).2
      refine ⟨(g,σ),fun _ => ⟨?_,he⟩⟩
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,hR⟩,by simpa using hσ⟩
    · exact ⟨(1,1),fun h => False.elim (hz h)⟩
  choose label hlabel using hchoose
  have hmap (z : Fin 2 → ℤ) (hz : z∈S) : label z∈T := (hlabel z hz).1
  have hfib (l : ℕ × ℤ) (hl : l∈T) :
      (S.filter (fun z => label z=l)).card≤95216*(divisorCount R)^8 := by
    have hmem := Finset.mem_product.mp hl
    have hsign : l.2=1 ∨ l.2= -1 := by simpa using hmem.2
    apply fixed_content_level_bound_five hThue Q c R l.1 ell l.2 hdispatch hc hR
      (Nat.dvd_of_mem_divisors hmem.1) hell hsign
    intro z hz
    obtain ⟨hzS,he⟩ := Finset.mem_filter.mp hz
    refine ⟨(hS z hzS).1,?_⟩
    simpa only [he] using (hlabel z hzS).2
  have hcard : T.card≤2*divisorCount R := by
    dsimp [T]
    rw [Finset.card_product]
    have hs : ({1,-1}:Finset ℤ).card=2 := by decide
    rw [hs]
    dsimp [divisorCount]
    omega
  calc
    S.card ≤ T.card*(95216*(divisorCount R)^8) := finite_fiber_bound S T label _ hmap hfib
    _ ≤ (2*divisorCount R)*(95216*(divisorCount R)^8) := Nat.mul_le_mul_right _ hcard
    _ = _ := by ring

theorem actual_graph_parameter_count_five :
    E365M1.StewartThroughSeventeen → ∀ (X : ℝ) (D A B : Polynomial ℤ), 32≤X →
    boundedSections X D A B → 1≤graphDegree A B → ∀ inverse : Bool,
    ∀ S : Finset (Fin 2 → ℤ),
      (∀ z ∈ S, ∃ n b d u v : ℕ, PairSource n b d u v ∧
        sourceGraphBranch inverse A B b d u v ∧ graphParameter inverse b d u v=z) →
      S.card≤190432*(divisorCount (fullGraphResultant A B).natAbs)^9 := by
  intro hThue X D A B hX hg hr inverse S hS
  let H := graphPullback inverse A B
  let Q := binaryPrimitivePart H
  let c := binaryContent H
  let R := (fullGraphResultant A B).natAbs
  obtain ⟨ha,hb⟩ := mixed_sections_nonzero A B hr hg.2.2.1
  have hH : H ≠ 0 := ((homogeneous_pullback inverse A B).2.2.2 ha hb).1
  obtain ⟨hc,_,_,heval⟩ := binary_content_removal H hH
  obtain ⟨hR,_,hactual⟩ := actual_source_resultant_level_five X D A B hX hg hr
  have hRn : R≠0 := by intro hz; exact hR (Int.natAbs_eq_zero.mp hz)
  have hdispatch : binaryFactorDispatchSeventeen Q := pullback_dispatch A B hr (max_le hg.2.2.2.2.1 hg.2.2.2.2.2.1) hg.2.2.1 inverse
  apply fixed_content_divisor_count_five hThue Q c R (graphLevelPower inverse) hdispatch hc hRn
    (by cases inverse <;> norm_num [graphLevelPower]) S
  intro z hz
  obtain ⟨n,b,d,u,v,hs,hbranch,hparam⟩ := hS z hz
  have hprimitive : primitiveBinaryPoint z := by
    rw [←hparam]
    cases inverse
    · simpa [primitiveBinaryPoint,graphParameter] using (primitive_ratios n b d u v hs).1.isCoprime
    · simpa [primitiveBinaryPoint,graphParameter] using (primitive_ratios n b d u v hs).2.1.isCoprime
  obtain ⟨hdiv,hrec,_⟩ := hactual inverse n b d u v hs hbranch
  obtain ⟨σ,hσ,_,_,_,hlevel⟩ := hrec
  refine ⟨hprimitive,sourceGraphGCD inverse A B b d u v,(if inverse then σ else 1),hdiv,?_,?_⟩
  · cases inverse
    · exact Or.inl rfl
    · exact hσ
  · rw [←hparam]
    exact (heval _).symm.trans hlevel

theorem actual_graph_source_count_five :
    E365M1.StewartThroughSeventeen → ∀ (X : ℝ) (D A B : Polynomial ℤ), 32≤X →
    boundedSections X D A B → 1≤graphDegree A B → ∀ inverse : Bool,
    ∀ S : Finset ℕ,
      (∀ n ∈ S, ∃ b d u v : ℕ, PairSource n b d u v ∧ sourceGraphBranch inverse A B b d u v) →
      S.card≤190432*(divisorCount (fullGraphResultant A B).natAbs)^9 := by
  classical
  intro hThue X D A B hX hg hr inverse S hS
  have hw : ∀ n : ℕ, ∃ b d u v : ℕ, n∈S →
      PairSource n b d u v ∧ sourceGraphBranch inverse A B b d u v := by
    intro n
    by_cases hn : n∈S
    · obtain ⟨b,d,u,v,hs,hbranch⟩ := hS n hn
      exact ⟨b,d,u,v,fun _ => ⟨hs,hbranch⟩⟩
    · exact ⟨0,0,0,0,fun h => False.elim (hn h)⟩
  choose b d u v hsource using hw
  let z : ℕ → Fin 2 → ℤ := fun n => graphParameter inverse (b n) (d n) (u n) (v n)
  have hinj : Set.InjOn z (↑S:Set ℕ) := by
    intro n hn m hm he
    exact graph_parameter_injection inverse A B n m (b n) (d n) (u n) (v n)
      (b m) (d m) (u m) (v m) (hsource n hn).1 (hsource m hm).1
      (hsource n hn).2 (hsource m hm).2 he
  have hcard : (S.image z).card=S.card := Finset.card_image_of_injOn hinj
  calc
    S.card=(S.image z).card := hcard.symm
    _ ≤ _ := actual_graph_parameter_count_five hThue X D A B hX hg hr inverse (S.image z) (by
      intro y hy
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨n,b n,d n,u n,v n,(hsource n hn).1,(hsource n hn).2,rfl⟩)

theorem polynomial_height_divisor_growth_five :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 32 ≤ X →
    ∀ R : ℕ, R ≠ 0 → (R:ℝ) ≤ 3628800*X^(150:ℕ) →
      (divisorCount R:ℝ)^9 ≤ C*X^ε := by
  intro ε hε
  have hε3628800 : 0<ε/1350 := by positivity
  obtain ⟨C,hC,hτ⟩ := divisor_subpower (ε/1350) hε3628800
  refine ⟨C^9*(3628800:ℝ)^(ε/150),mul_pos (pow_pos hC _) (Real.rpow_pos_of_pos (by norm_num) _),?_⟩
  intro X hX R hR hheight
  have hX0 : 0≤X := by linarith
  have hR0 : 0≤(R:ℝ) := by positivity
  have hτR := hτ R hR
  have he1 : (ε/1350)*(9:ℝ)=ε/150 := by ring
  have he2 : (150:ℝ)*(ε/150)=ε := by ring
  calc
    (divisorCount R:ℝ)^9 ≤ (C*(R:ℝ)^(ε/1350))^9 := by gcongr
    _ = C^9*(R:ℝ)^(ε/150) := by
      rw [mul_pow,← Real.rpow_mul_natCast hR0 (ε/1350) 9]
      norm_num only [Nat.cast_ofNat]
      rw [he1]
    _ ≤ C^9*(3628800*X^(150:ℕ))^(ε/150) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR0 hheight (by positivity))
      positivity
    _ = C^9*((3628800:ℝ)^(ε/150)*X^ε) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3628800) (pow_nonneg hX0 _),
        ← Real.rpow_natCast_mul hX0 150 (ε/150)]
      norm_num only [Nat.cast_ofNat]
      rw [he2]
    _ = _ := by ring

theorem actual_graph_source_subpower_five :
    E365M1.StewartThroughSeventeen → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
    ∀ (X : ℝ) (D A B : Polynomial ℤ), 32≤X → boundedSections X D A B →
      1≤graphDegree A B → ∀ inverse : Bool, ∀ S : Finset ℕ,
        (∀ n ∈ S, ∃ b d u v : ℕ, PairSource n b d u v ∧ sourceGraphBranch inverse A B b d u v) →
        (S.card:ℝ)≤C*X^ε := by
  intro hThue ε hε
  obtain ⟨C,hC,hbound⟩ := polynomial_height_divisor_growth_five ε hε
  refine ⟨190432*C,by positivity,?_⟩
  intro X D A B hX hg hr inverse S hS
  obtain ⟨hRn,hRheight,_⟩ := actual_mixed_resultant_five X D A B hX hg hr
  have hn : (fullGraphResultant A B).natAbs ≠ 0 := fun hz => hRn (Int.natAbs_eq_zero.mp hz)
  have hheight : ((fullGraphResultant A B).natAbs : ℝ) ≤ 3628800*X^(150:ℕ) := by
    rw [Nat.cast_natAbs,Int.cast_abs]; exact hRheight
  calc
    (S.card:ℝ)≤190432*(divisorCount (fullGraphResultant A B).natAbs:ℝ)^9 := by
      exact_mod_cast actual_graph_source_count_five hThue X D A B hX hg hr inverse S hS
    _ ≤ 190432*(C*X^ε) := mul_le_mul_of_nonneg_left (hbound X hX _ hn hheight) (by norm_num)
    _ = _ := by ring

theorem bounded_graph_ruling_class_subpower_five :
    E365M1.StewartThroughSeventeen → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧
    ∀ (X : ℝ) (D A B : Polynomial ℤ), 32≤X → boundedSections X D A B →
      ∀ inverse : Bool, ∀ S : Finset ℕ,
        (∀ n ∈ S, (n:ℝ)≤2*X ∧ ∃ b d u v : ℕ, PairSource n b d u v ∧
          graphRulingCase inverse D A B (sourcePoint b d u v)) →
        (S.card:ℝ)≤C*X^ε := by
  classical
  intro hThue ε hε
  obtain ⟨Cm,hCm,hm⟩ := actual_graph_source_subpower_five hThue ε hε
  obtain ⟨Cr,hCr,hr⟩ := coordinate_ruling_subpower (E365M1.stewart_through_seventeen_to_published hThue) ε hε
  refine ⟨6*Cr+Cm,by positivity,?_⟩
  intro X D A B hX hdata inverse S hS
  have hpow : 0≤X^ε := Real.rpow_nonneg (by linarith) _
  have hchoose : ∀ n : ℕ, ∃ b d u v : ℕ, n∈S → PairSource n b d u v ∧
      graphRulingCase inverse D A B (sourcePoint b d u v) := by
    intro n
    by_cases hn : n∈S
    · obtain ⟨b,d,u,v,hs,hg⟩ := (hS n hn).2
      exact ⟨b,d,u,v,fun _ => ⟨hs,hg⟩⟩
    · exact ⟨0,0,0,0,fun h => False.elim (hn h)⟩
  choose b d u v hw using hchoose
  let s : ℕ → ℚ := fun n => sourcePoint (b n) (d n) (u n) (v n) (if inverse then 1 else 0)
  let T := rulingRoots D
  let Sr := S.filter (fun n => s n∈T)
  let Sg := S.filter (fun n => s n∉T)
  have hT : T.card≤5 := by
    calc
      _ ≤ (rationalPolynomial D).roots.card := Multiset.toFinset_card_le _
      _ ≤ (rationalPolynomial D).natDegree := Polynomial.card_roots' _
      _ = D.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective D
      _ ≤ 5 := hdata.2.2.2.1
  have hSr : (Sr.card:ℝ)≤5*Cr*X^ε := by
    have hcard : (Sr.card:ℝ)=∑ q ∈ T, ((Sr.filter (fun n => s n=q)).card:ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f:=s) (t:=T)
        (fun n hn => (Finset.mem_filter.mp hn).2)
    rw [hcard]
    calc
      _ ≤ ∑ q ∈ T, Cr*X^ε := Finset.sum_le_sum (fun q _ => by
        apply hr X hX (if inverse then 1 else 0) q
        intro n hn
        obtain ⟨hnr,he⟩ := Finset.mem_filter.mp hn
        have hnS := (Finset.mem_filter.mp hnr).1
        exact ⟨(hS n hnS).1,b n,d n,u n,v n,(hw n hnS).1,he⟩)
      _ = (T.card:ℝ)*(Cr*X^ε) := by simp
      _ ≤ 5*(Cr*X^ε) := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
      _ = _ := by ring
  have hbranch (n : ℕ) (hn : n∈Sg) : sourceGraphBranch inverse A B (b n) (d n) (u n) (v n) := by
    obtain ⟨hnS,hnot⟩ := Finset.mem_filter.mp hn
    exact (hw n hnS).2.resolve_left hnot
  have hSg : (Sg.card:ℝ)≤(Cr+Cm)*X^ε := by
    by_cases hzero : graphDegree A B=0
    · have hbound := hr X hX (if inverse then 0 else 1)
        (integerPolynomialValue A 0/integerPolynomialValue B 0) Sg (by
          intro n hn
          have hnS := (Finset.mem_filter.mp hn).1
          exact ⟨(hS n hnS).1,b n,d n,u n,v n,(hw n hnS).1,
            constant_graph_ruling inverse A B hzero _ _ _ _ (hbranch n hn)⟩)
      exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) hpow)
    · have hbound := hm X D A B hX hdata (by omega) inverse Sg (by
        intro n hn
        exact ⟨b n,d n,u n,v n,(hw n (Finset.mem_filter.mp hn).1).1,hbranch n hn⟩)
      exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) hpow)
  have hsplit : Sr.card+Sg.card=S.card := Finset.card_filter_add_card_filter_not (s:=S) (fun n => s n∈T)
  have hsplitR : (S.card:ℝ)=(Sr.card:ℝ)+(Sg.card:ℝ) := by exact_mod_cast hsplit.symm
  rw [hsplitR]
  calc
    _ ≤ 5*Cr*X^ε+(Cr+Cm)*X^ε := add_le_add hSr hSg
    _ = _ := by ring

end
end E365Global.GraphFive
