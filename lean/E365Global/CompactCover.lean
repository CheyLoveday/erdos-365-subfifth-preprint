import E365Global.Complements
import PaperProofs.GenericCoarse
import PaperProofs.IntervalCover
import PaperProofs.FactorInventory
import PaperProofs.IntervalCounts

/-!
M1.02 coarse producer and occurrence cap at the wider compact profile cut.
The private adapters from the frozen Subquarter development are specialized
to the M1 cutoff. Interval geometry, determinant bounds, uniform rectangle
selection, bounded integer relation, factor inventory and the signed-level
counting chain use the original published declarations.
-/

namespace E365Global
open P0365Subquarter
noncomputable section
set_option autoImplicit false


def RoundedLogSlack : Prop :=
  ∀ δ κ : ℝ, 0<δ → δ≤1 → 0≤κ → ∃ X₀ : ℝ, 32≤X₀ ∧
    ∀ X : ℝ, X₀≤X → ∀ ψ : ℝ,
      productCutoff/2≤ψ → ψ≤(2/3)*(1-productCutoff/2) →
      (9/32)*productCutoff^2*Real.log X≤Real.log (roundedHeight X ψ δ:ℝ) ∧
      Real.log (roundedHeight X ψ δ:ℝ)≤Real.log X ∧
      (9/8)*(1+δ/2)*((ψ*Real.log X+κ)*
        ((1-(3/2)*ψ)*Real.log X+κ)/Real.log X)≤
          Real.log (roundedHeight X ψ δ:ℝ)

private theorem compact_log_slack : RoundedLogSlack := by
  intro δ κ hδ hδ₁ hκ
  let c : ℝ := (9/32)*productCutoff^2
  have hc : 0<c := by norm_num [c,productCutoff]
  let C : ℝ := 2*κ+κ^2
  have hC : 0≤C := by dsimp [C]; positivity
  let A : ℝ := max 1 (max (2*Real.log 2) (4*C/(δ*c)))
  refine ⟨max 32 (Real.exp A),le_max_left _ _,?_⟩
  intro X hX ψ hlo hhi
  have hX₃₂ : 32≤X := (le_max_left _ _).trans hX
  have hX₁ : 1≤X := by linarith
  have hXp : 0<X := by linarith
  have hLA : A≤Real.log X := by
    have hh := Real.log_le_log (Real.exp_pos A) ((le_max_right _ _).trans hX)
    simpa only [Real.log_exp] using hh
  have hL₁ : 1≤Real.log X := (le_max_left _ _).trans hLA
  have hL : 0<Real.log X := by linarith
  have hL₂ : 2*Real.log 2≤Real.log X :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hLA
  have hpay : 4*C≤Real.log X*(δ*c) := by
    apply (div_le_iff₀ (mul_pos hδ hc)).mp
    exact (le_trans (le_max_right _ _) (le_max_right _ _)).trans hLA
  have ht : 0<productCutoff := by norm_num [productCutoff]
  have hψ₀ : 0≤ψ := by linarith
  have hψ₂ : ψ≤2/3 := by linarith
  have hψ₁ : ψ≤1 := by linarith
  let q : ℝ := 1-(3/2)*ψ
  have hqlo : productCutoff/2≤q := by dsimp [q]; linarith
  have hq₀ : 0≤q := by linarith
  have hq₁ : q≤1 := by dsimp [q]; linarith
  have hm₀ := profile_bounds ψ hψ₀ hψ₂
  have hclow : c≤profileM0 ψ := by
    have hh := mul_le_mul hlo hqlo (by positivity : (0:ℝ)≤productCutoff/2) hψ₀
    dsimp [c,profileM0]
    dsimp [q] at hh
    nlinarith only [hh]
  let m : ℝ := (1+δ)*profileM0 ψ
  have hmlo : c≤m := by
    dsimp [m]
    nlinarith only [hclow,mul_nonneg hδ.le hm₀.1]
  have hmhi : m≤3/8 := by
    have hh := mul_le_mul_of_nonneg_right hδ₁ hm₀.1
    dsimp [m]
    nlinarith only [hh,hm₀.2.1]
  obtain ⟨hM₁,hMlo,hMhi⟩ := rounded_height_bounds X ψ δ hX₁ hψ₀ hψ₂ hδ.le
  have hMpos : (0:ℝ)<roundedHeight X ψ δ := by linarith
  have hloglo := Real.log_le_log (Real.rpow_pos_of_pos hXp m) hMlo
  rw [Real.log_rpow hXp] at hloglo
  have hloghi := Real.log_le_log hMpos hMhi
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.rpow_pos_of_pos hXp m).ne',
    Real.log_rpow hXp] at hloghi
  have hlogMlo : c*Real.log X≤Real.log (roundedHeight X ψ δ:ℝ) :=
    (mul_le_mul_of_nonneg_right hmlo hL.le).trans hloglo
  have hlogMhi : Real.log (roundedHeight X ψ δ:ℝ)≤Real.log X := by
    have hh := mul_le_mul_of_nonneg_right hmhi hL.le
    linarith
  let a : ℝ := (9/8)*(1+δ/2)
  have ha₀ : 0≤a := by dsimp [a]; positivity
  have ha₂ : a≤2 := by dsimp [a]; linarith
  have hproduct : (ψ*Real.log X+κ)*(q*Real.log X+κ)/Real.log X≤
      ψ*q*Real.log X+C := by
    have hsum : ψ+q≤2 := by linarith
    have hh := mul_le_mul_of_nonneg_right hsum (mul_nonneg hκ hL.le)
    have hk := mul_le_mul_of_nonneg_left hL₁ (sq_nonneg κ)
    apply (div_le_iff₀ hL).mpr
    dsimp [C]
    nlinarith only [hh,hk]
  have hcost : a*C≤(δ/2)*profileM0 ψ*Real.log X := by
    calc
      a*C ≤ 2*C := mul_le_mul_of_nonneg_right ha₂ hC
      _ ≤ (δ/2)*c*Real.log X := by nlinarith only [hpay]
      _ ≤ (δ/2)*profileM0 ψ*Real.log X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hclow (by positivity)) hL.le
  refine ⟨hlogMlo,hlogMhi,?_⟩
  change a*((ψ*Real.log X+κ)*(q*Real.log X+κ)/Real.log X)≤_
  calc
    _ ≤ a*(ψ*q*Real.log X+C) := mul_le_mul_of_nonneg_left hproduct ha₀
    _ ≤ m*Real.log X := by
      dsimp [a,q,m,profileM0] at hcost ⊢
      nlinarith only [hcost]
    _ ≤ Real.log (roundedHeight X ψ δ:ℝ) := hloglo

def CompactMinorVanishing : Prop :=
  ∀ δ : ℝ, 0<δ → δ≤1 → ∃ C Amax : ℕ, 1≤C ∧
    ∃ X₀ : ℝ, 32≤X₀ ∧ ∀ X ψ B E t : ℝ, X₀≤X →
      productCutoff/2≤ψ → ψ≤(2/3)*(1-productCutoff/2) →
      0<B → 0<E → 0<t → B*E=X^ψ →
      ∃ A : ℕ, A≤Amax ∧ ∀ n b d u v : RectangularIndex A C → ℕ,
        (∀ i, PairSource (n i) (b i) (d i) (u i) (v i)) →
        (∀ i, actualRealBox X B E (n i) (b i) (d i)) →
        (∀ i, actualDirectInterval t (roundedHeight X ψ δ:ℝ) (b i) (d i)) →
          (rectangularSourceMatrix A C b d u v).det=0

private theorem enlarged_product_log (B E : ℝ) (hB : 0<B) (hE : 0<E) :
    Real.log ((4*B)*(4*E))=Real.log (B*E)+Real.log 16 := by
  have he : (4*B)*(4*E)=16*(B*E) := by ring
  rw [he,Real.log_mul (by norm_num : (16:ℝ)≠0) (mul_pos hB hE).ne']
  ring

private theorem nominal_multiplier_product_log (X B E : ℝ)
    (hX : 0<X) (hB : 0<B) (hE : 0<E) :
    Real.log (reussMultiplierScale X B*reussMultiplierScale X E)=
      Real.log X-(3/2)*Real.log (B*E) := by
  have hU : 0<reussMultiplierScale X B := by dsimp [reussMultiplierScale]; positivity
  have hV : 0<reussMultiplierScale X E := by dsimp [reussMultiplierScale]; positivity
  rw [Real.log_mul hU.ne' hV.ne']
  dsimp [reussMultiplierScale]
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_rpow hX,
    Real.log_rpow hB,Real.log_rpow hE,Real.log_mul hB.ne' hE.ne']
  ring

/-- Rounded compact profiles supply the numeric budget before the source tuple;
the bound on each actual integer determinant is then strictly below one. -/
theorem compact_minor_vanishing : CompactMinorVanishing := by
  classical
  intro δ hδ hδ₁
  have hc₀ : 0<productCutoff/2 := by norm_num [productCutoff]
  have hc₀₁ : productCutoff/2≤1 := by norm_num [productCutoff]
  obtain ⟨C,Amax,hC,hchoose⟩ := uniform_rectangle_slack (δ/2) (productCutoff/2)
    (by linarith) (by linarith) hc₀ hc₀₁
  choose K hK hdet using (fun A : ℕ => actual_height_determinant A C)
  obtain ⟨L₀,hL₀,huniform⟩ := hchoose K (fun A _ => hK A)
  obtain ⟨X₁,hX₁,hrounded⟩ := compact_log_slack δ (Real.log 16) hδ hδ₁
    (Real.log_nonneg (by norm_num))
  refine ⟨C,Amax,hC,max X₁ (Real.exp L₀),hX₁.trans (le_max_left _ _),?_⟩
  intro X ψ B E t hX hψlo hψhi hB hE ht hBE
  have hX₁' : X₁≤X := (le_max_left _ _).trans hX
  have hX₃₂ : 32≤X := hX₁.trans hX₁'
  have hXp : 0<X := by linarith
  have hXone : 1≤X := by linarith
  have hL : 0<Real.log X := Real.log_pos (by linarith)
  have hLL₀ : L₀≤Real.log X := by
    have hh := Real.log_le_log (Real.exp_pos L₀) ((le_max_right _ _).trans hX)
    simpa only [Real.log_exp] using hh
  have hU : 0<reussMultiplierScale X B := by dsimp [reussMultiplierScale]; positivity
  have hV : 0<reussMultiplierScale X E := by dsimp [reussMultiplierScale]; positivity
  let S : ℝ := Real.log ((4*B)*(4*E))
  let T : ℝ := Real.log ((4*reussMultiplierScale X B)*(4*reussMultiplierScale X E))
  let a : ℝ := Real.log (roundedHeight X ψ δ:ℝ)
  have hlogBE : Real.log (B*E)=ψ*Real.log X := by rw [hBE,Real.log_rpow hXp]
  have hS : S=ψ*Real.log X+Real.log 16 := by
    dsimp [S]
    rw [enlarged_product_log B E hB hE,hlogBE]
  have hT : T=(1-(3/2)*ψ)*Real.log X+Real.log 16 := by
    dsimp [T]
    rw [enlarged_product_log _ _ hU hV,nominal_multiplier_product_log X B E hXp hB hE,hlogBE]
    ring
  have hκ : 0≤Real.log 16 := Real.log_nonneg (by norm_num)
  have hκX : Real.log 16≤Real.log X := Real.log_le_log (by norm_num) (by linarith)
  have hψ₀ : 0≤ψ := by linarith
  have hψ₁ : ψ≤1 := by have hh := hc₀.le; linarith
  have hqlo : productCutoff/2≤1-(3/2)*ψ := by linarith
  have hqhi : 1-(3/2)*ψ≤1 := by linarith
  have hSlo : productCutoff/2*Real.log X≤S := by
    rw [hS]
    linarith [mul_le_mul_of_nonneg_right hψlo hL.le]
  have hShi : S≤2*Real.log X := by
    rw [hS]
    linarith [mul_le_mul_of_nonneg_right hψ₁ hL.le]
  have hTlo : productCutoff/2*Real.log X≤T := by
    rw [hT]
    linarith [mul_le_mul_of_nonneg_right hqlo hL.le]
  have hThi : T≤2*Real.log X := by
    rw [hT]
    linarith [mul_le_mul_of_nonneg_right hqhi hL.le]
  obtain ⟨ha₀,haB,hbudget⟩ := hrounded X hX₁' ψ hψlo hψhi
  have hap : 0<a := by
    have hh : 0<(9/32:ℝ)*productCutoff^2*Real.log X := by
      have hh : 0<productCutoff := by norm_num [productCutoff]
      positivity
    exact hh.trans_le ha₀
  have hbudget' : (9/8)*(1+δ/2)*S*T≤a*Real.log X := by
    rw [←hS,←hT] at hbudget
    have he : (9/8:ℝ)*(1+δ/2)*(S*T/Real.log X)=
        ((9/8:ℝ)*(1+δ/2)*S*T)/Real.log X := by ring
    rw [he] at hbudget
    exact (div_le_iff₀ hL).mp hbudget
  obtain ⟨A,hA,hstrict⟩ := huniform (Real.log X) S T a hLL₀
    hSlo hShi hTlo hThi hap haB hbudget'
  have hMp : 0<(roundedHeight X ψ δ:ℝ) := by
    by_contra hh
    have hz : (roundedHeight X ψ δ:ℝ)=0 :=
      le_antisymm (not_lt.mp hh) (Nat.cast_nonneg _)
    dsimp [a] at hap
    rw [hz,Real.log_zero] at hap
    linarith
  have hM : 1<(roundedHeight X ψ δ:ℝ) := by
    have hh := Real.exp_lt_exp.mpr hap
    simpa only [a,Real.exp_zero,Real.exp_log hMp] using hh
  have hMX : (roundedHeight X ψ δ:ℝ)≤X := (Real.log_le_log_iff hMp hXp).mp haB
  refine ⟨A,hA,?_⟩
  intro n b d u v hs hbox hint
  have hd := hdet A X (roundedHeight X ψ δ:ℝ) B E t hXone hM hMX hB hE ht
    n b d u v hs hbox hint
  change |((rectangularSourceMatrix A C b d u v).det:ℝ)|≤K A*Real.exp
    (((Fintype.card (RectangularIndex A C):ℝ)/2)*((A:ℝ)*S+(C:ℝ)*T)-
      latticeDeterminantLower (Fintype.card (RectangularIndex A C)) a (Real.log X)) at hd
  obtain ⟨hlo,hhi⟩ := abs_lt.mp (hd.trans_lt hstrict)
  have hlo' : (-1:ℤ)<(rectangularSourceMatrix A C b d u v).det := by exact_mod_cast hlo
  have hhi' : (rectangularSourceMatrix A C b d u v).det<(1:ℤ) := by exact_mod_cast hhi
  omega

def CompactCoarsePolynomial : Prop :=
  ∀ δ : ℝ, 0<δ → δ≤1 → ∃ D N : ℕ, 1≤D ∧
    ∃ K X₀ : ℝ, 0<K ∧ 32≤X₀ ∧
      ∀ X ψ B E t : ℝ, X₀≤X →
        productCutoff/2≤ψ → ψ≤(2/3)*(1-productCutoff/2) →
        0<B → 0<E → 0<t → B*E=X^ψ →
        ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
          (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
          (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
          (∀ n ∈ S, actualDirectInterval t (roundedHeight X ψ δ:ℝ) (b n) (d n)) →
          ∃ F : SourcePolynomial, F≠0 ∧ F.totalDegree≤D ∧
            (∀ e, |(F.coeff e:ℝ)|≤K*X^N) ∧
            ∀ n ∈ S, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n))=0

private def rectangleExponent {A C : ℕ} (j : RectangularIndex A C) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 j.1.val+Finsupp.single 1 j.2.val

private def rectanglePolynomial (A C : ℕ) (c : RectangularIndex A C → ℤ) :
    SourcePolynomial :=
  ∑ j : RectangularIndex A C,MvPolynomial.monomial (rectangleExponent j) (c j)

private theorem rectangle_exponent_injective {A C : ℕ} :
    Function.Injective (@rectangleExponent A C) := by
  intro j k h
  have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  apply Prod.ext <;> apply Fin.ext
  · simpa [rectangleExponent] using h0
  · simpa [rectangleExponent] using h1

private theorem rectangle_coefficient {A C : ℕ} (c : RectangularIndex A C → ℤ)
    (j : RectangularIndex A C) :
    (rectanglePolynomial A C c).coeff (rectangleExponent j)=c j := by
  classical
  unfold rectanglePolynomial
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k hk hkj
    rw [ite_eq_right (fun h => hkj (rectangle_exponent_injective h))]
  · simp

private theorem rectangle_other_coefficient {A C : ℕ}
    (c : RectangularIndex A C → ℤ) (e : Fin 2 →₀ ℕ) :
    (rectanglePolynomial A C c).coeff e=0 ∨
      ∃ j : RectangularIndex A C,
        (rectanglePolynomial A C c).coeff e=c j := by
  classical
  by_cases he : ∃ j : RectangularIndex A C,e=rectangleExponent j
  · obtain ⟨j,rfl⟩ := he
    exact Or.inr ⟨j,rectangle_coefficient c j⟩
  · left
    unfold rectanglePolynomial
    simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
    apply Finset.sum_eq_zero
    intro j hj
    exact ite_eq_right (fun h => he ⟨j,h.symm⟩)

private theorem rectangle_nonzero {A C : ℕ} (c : RectangularIndex A C → ℤ)
    (hc : c≠0) : rectanglePolynomial A C c≠0 := by
  intro hz
  apply hc
  ext j
  have hj := rectangle_coefficient c j
  rw [hz] at hj
  simpa using hj.symm

private theorem rectangle_degree {A C : ℕ} (c : RectangularIndex A C → ℤ) :
    (rectanglePolynomial A C c).totalDegree≤A+C := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have hdeg := MvPolynomial.totalDegree_monomial_le (rectangleExponent j) (c j)
  have he : (rectangleExponent j).sum (fun _ => id)=j.1.val+j.2.val := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [rectangleExponent,Fin.sum_univ_succ]
  exact hdeg.trans (he ▸ Nat.add_le_add (Nat.le_of_lt_succ j.1.is_lt)
    (Nat.le_of_lt_succ j.2.is_lt))

private theorem rectangle_value {A C : ℕ} (c : RectangularIndex A C → ℤ)
    (z : Fin 2 → ℚ) :
    polynomialValue (rectanglePolynomial A C c) z=
      ∑ j : RectangularIndex A C,(c j:ℚ)*z 0^j.1.val*z 1^j.2.val := by
  classical
  unfold rectanglePolynomial polynomialValue
  rw [MvPolynomial.eval₂_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [MvPolynomial.eval₂_monomial,Finsupp.prod_pow]
  simp [rectangleExponent,Fin.prod_univ_succ,mul_assoc]

private theorem rectangle_entry_rational {A C : ℕ} (b d u v : ℕ)
    (hd : 0<d) (hu : 0<u) (j : RectangularIndex A C) :
    (rectangularIntegerEntry A C b d u v j.1.val j.2.val:ℚ)=
      ((d:ℚ)^A*(u:ℚ)^C)*(((b:ℚ)/d)^j.1.val*((v:ℚ)/u)^j.2.val) := by
  have hd' : (d:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hu' : (u:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hu)
  have hda : (d:ℚ)^A=(d:ℚ)^j.1.val*(d:ℚ)^(A-j.1.val) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.1.is_lt)]
  have huc : (u:ℚ)^C=(u:ℚ)^j.2.val*(u:ℚ)^(C-j.2.val) := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ j.2.is_lt)]
  simp only [rectangularIntegerEntry,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [div_pow,div_pow,hda,huc]
  field_simp [hd',hu']

private theorem rectangle_evaluation {A C : ℕ} (n b d u v : ℕ)
    (hs : PairSource n b d u v) (c : RectangularIndex A C → ℤ)
    (hz : ∑ j : RectangularIndex A C,
      rectangularIntegerEntry A C b d u v j.1.val j.2.val*c j=0) :
    polynomialValue (rectanglePolynomial A C c) (sourcePoint b d u v)=0 := by
  have hd : (d:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hs.2.1)
  have hu : (u:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hs.2.2.1)
  have hden : (d:ℚ)^A*(u:ℚ)^C≠0 := by positivity
  have heq : ((∑ j : RectangularIndex A C,
      rectangularIntegerEntry A C b d u v j.1.val j.2.val*c j:ℤ):ℚ)=
      ((d:ℚ)^A*(u:ℚ)^C)*polynomialValue
        (rectanglePolynomial A C c) (sourcePoint b d u v) := by
    rw [rectangle_value]
    simp only [Int.cast_sum,Int.cast_mul,Finset.mul_sum,sourcePoint,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    apply Finset.sum_congr rfl
    intro j hj
    rw [rectangle_entry_rational b d u v hs.2.1 hs.2.2.1 j]
    ring
  have hp : ((d:ℚ)^A*(u:ℚ)^C)*polynomialValue
      (rectanglePolynomial A C c) (sourcePoint b d u v)=0 := by
    rw [←heq,hz]; norm_num
  exact (mul_eq_zero.mp hp).resolve_left hden

private theorem source_coordinate_bounds (X : ℝ) (hX : 1≤X) (n b d u v : ℕ)
    (hs : PairSource n b d u v) (hn : (n:ℝ)≤2*X) :
    (b:ℝ)≤3*X ∧ (d:ℝ)≤3*X ∧ (u:ℝ)≤3*X ∧ (v:ℝ)≤3*X := by
  obtain ⟨hb3,hu2,hd3,hv2⟩ := source_bounds n b d u v hs
  have bound (q k : ℕ) (hq : 0<q) (hk : k≠0) (hp : q^k≤n+1) :
      (q:ℝ)≤3*X := by
    have hq₁ : (1:ℝ)≤q := by exact_mod_cast hq
    have hp' : (q:ℝ)^k≤(n:ℝ)+1 := by exact_mod_cast hp
    exact (le_self_pow₀ hq₁ hk).trans (hp'.trans (by linarith))
  exact ⟨bound b 3 hs.1 (by decide) (by omega),
    bound d 3 hs.2.1 (by decide) hd3,
    bound u 2 hs.2.2.1 (by decide) (by omega),
    bound v 2 hs.2.2.2.1 (by decide) hv2⟩

private theorem mixed_bound (a b Y : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hY : 0≤Y) (haY : a≤Y) (hbY : b≤Y) (k N : ℕ) (hk : k≤N) :
    a^k*b^(N-k)≤Y^N := by
  calc
    _≤Y^k*Y^(N-k) := mul_le_mul (pow_le_pow_left₀ ha haY _)
      (pow_le_pow_left₀ hb hbY _) (pow_nonneg hb _) (pow_nonneg hY _)
    _=Y^N := by rw [←pow_add,Nat.add_sub_of_le hk]

private theorem rectangle_entry_bound (X : ℝ) (hX : 1≤X)
    (n b d u v A C D : ℕ) (hs : PairSource n b d u v)
    (hn : (n:ℝ)≤2*X) (hD : A+C≤D) (j : RectangularIndex A C) :
    |(rectangularIntegerEntry A C b d u v j.1.val j.2.val:ℝ)|≤(3*X)^D := by
  obtain ⟨hb,hd,hu,hv⟩ := source_coordinate_bounds X hX n b d u v hs hn
  have hY : (1:ℝ)≤3*X := by linarith
  simp only [rectangularIntegerEntry,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [abs_of_nonneg (by positivity)]
  have hbd := mixed_bound (b:ℝ) (d:ℝ) (3*X) (by positivity) (by positivity)
    (by linarith) hb hd _ A (Nat.le_of_lt_succ j.1.is_lt)
  have hvu := mixed_bound (v:ℝ) (u:ℝ) (3*X) (by positivity) (by positivity)
    (by linarith) hv hu _ C (Nat.le_of_lt_succ j.2.is_lt)
  calc
    _=((b:ℝ)^j.1.val*(d:ℝ)^(A-j.1.val))*
        ((v:ℝ)^j.2.val*(u:ℝ)^(C-j.2.val)) := by ring
    _≤(3*X)^A*(3*X)^C := mul_le_mul hbd hvu (by positivity) (by positivity)
    _=(3*X)^(A+C) := (pow_add _ _ _).symm
    _≤(3*X)^D := pow_le_pow_right₀ hY hD

/-- Uniform original integer-minor vanishing constructs the actual polynomial;
degree, coefficient exponent and constant all precede every source population. -/
theorem compact_coarse_polynomial : CompactCoarsePolynomial := by
  classical
  intro δ hδ hδ₁
  obtain ⟨C,Amax,hC,X₀,hX₀,hminors⟩ := compact_minor_vanishing δ hδ hδ₁
  let D := Amax+C
  let Hmax := (Amax+1)*(C+1)
  let N := D*(Hmax-1)
  let K : ℝ := ((Hmax-1).factorial:ℝ)*(3:ℝ)^N
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨D,N,by dsimp [D]; omega,K,X₀,hK,hX₀,?_⟩
  intro X ψ B E t hX hψlo hψhi hB hE ht hBE S b d u v hs hbox hint
  have hX₁ : 1≤X := by linarith
  obtain ⟨A,hA,hzero⟩ := hminors X ψ B E t hX hψlo hψhi hB hE ht hBE
  let H := Fintype.card (RectangularIndex A C)
  let e : RectangularIndex A C ≃ Fin H := Fintype.equivFin _
  let rows (i : S) (j : Fin H) : ℤ :=
    rectangularIntegerEntry A C (b i.val) (d i.val) (u i.val) (v i.val)
      (e.symm j).1.val (e.symm j).2.val
  have hH : 1≤H := by
    dsimp [H]
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos A) (Nat.succ_pos C))
  have hD : A+C≤D := by dsimp [D]; omega
  have hHmax : H≤Hmax := by
    dsimp [H,Hmax]
    simpa using Nat.mul_le_mul_right (C+1) (Nat.add_le_add_right hA 1)
  have hentry (i : S) (j : Fin H) : |(rows i j:ℝ)|≤(3*X)^D :=
    rectangle_entry_bound X hX₁ i.val (b i.val) (d i.val) (u i.val) (v i.val)
      A C D (hs i.val i.property) (hbox i.val i.property).2.1 hD (e.symm j)
  have hzero' (f : Fin H → S) : (Matrix.of (fun i j => rows (f i) j)).det=0 := by
    let nr : RectangularIndex A C → ℕ := fun j => (f (e j)).val
    have hm := hzero nr (fun j => b (nr j)) (fun j => d (nr j))
      (fun j => u (nr j)) (fun j => v (nr j))
      (fun j => hs _ (f (e j)).property)
      (fun j => hbox _ (f (e j)).property)
      (fun j => hint _ (f (e j)).property)
    have heq : Matrix.reindex e e (rectangularSourceMatrix A C
        (fun j => b (nr j)) (fun j => d (nr j))
        (fun j => u (nr j)) (fun j => v (nr j)))=
        Matrix.of (fun i j => rows (f i) j) := by
      ext i j
      simp [Matrix.reindex_apply,rectangularSourceMatrix,rows,nr]
    rw [←heq,Matrix.det_reindex_self]
    exact hm
  obtain ⟨c,hc,hcL,hrel⟩ := generic_bounded_integer_relation H hH S rows ((3*X)^D)
    (one_le_pow₀ (by linarith : (1:ℝ)≤3*X)) hentry hzero'
  let cr : RectangularIndex A C → ℤ := fun j => c (e j)
  have hcr : cr≠0 := by
    intro hz
    apply hc
    ext j
    have hh := congrFun hz (e.symm j)
    simpa [cr] using hh
  have hcoeff (j : RectangularIndex A C) : |(cr j:ℝ)|≤K*X^N := by
    calc
      _≤((H-1).factorial:ℝ)*((3*X)^D)^(H-1) := hcL (e j)
      _=((H-1).factorial:ℝ)*(3*X)^(D*(H-1)) := by rw [pow_mul]
      _≤((Hmax-1).factorial:ℝ)*(3*X)^N := by
        apply mul_le_mul
        · exact_mod_cast Nat.factorial_le (Nat.sub_le_sub_right hHmax 1)
        · exact pow_le_pow_right₀ (by linarith : (1:ℝ)≤3*X)
            (Nat.mul_le_mul_left D (Nat.sub_le_sub_right hHmax 1))
        · positivity
        · positivity
      _=K*X^N := by dsimp [K]; rw [mul_pow]; ring
  refine ⟨rectanglePolynomial A C cr,rectangle_nonzero cr hcr,
    (rectangle_degree cr).trans hD,?_,?_⟩
  · intro z
    obtain hz | ⟨j,hj⟩ := rectangle_other_coefficient cr z
    · rw [hz]; simp only [Int.cast_zero,abs_zero]
      exact le_of_lt (mul_pos hK (pow_pos (by linarith : 0<X) _))
    · rw [hj]
      exact hcoeff j
  · intro n hn
    have heq : ∑ j : RectangularIndex A C,
        rectangularIntegerEntry A C (b n) (d n) (u n) (v n) j.1.val j.2.val*cr j=0 := by
      have hh := hrel (⟨n,hn⟩:S)
      rw [←e.sum_comp] at hh
      simpa [rows,cr] using hh
    exact rectangle_evaluation n (b n) (d n) (u n) (v n) (hs n hn) cr heq

/-- On each original interval, the actual uniform coarse producer and the
published interval count give the original M1 occurrence baseline. The
coarse count bounds a union of boundedly many factors, so it bounds any
assigned factor within that interval as well. -/
theorem compact_interval_baseline (hThue : StewartPrimitiveThue) (δ ε : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε) :
    ∃ X₀ K : ℝ, 32 ≤ X₀ ∧ 0 < K ∧
      ∀ X ψ B E t : ℝ, X₀ ≤ X →
        productCutoff/2 ≤ ψ → ψ ≤ (2/3)*(1-productCutoff/2) →
        0 < B → 0 < E → 0 < t → B*E = X^ψ →
        ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
          (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
          (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
          (∀ n ∈ S, actualDirectInterval t (roundedHeight X ψ δ : ℝ) (b n) (d n)) →
          (S.card : ℝ) ≤ K * roundedScale X ψ δ * X^ε := by
  obtain ⟨D, N, _, C, Xc, hC, hXc, hcoarse⟩ := compact_coarse_polynomial δ hδ hδ₁
  obtain ⟨Xi, K, hXi, hK, hcount⟩ := coarse_interval_source_count hThue D (N : ℝ) C δ
    (Nat.cast_nonneg N) hC.le hδ hδ₁ ε hε
  refine ⟨max Xc Xi, K, hXc.trans (le_max_left _ _), hK, ?_⟩
  intro X ψ B E t hX hψlo hψhi hB hE ht hBE S b d u v hs hb hi
  have hρ : 0 < productCutoff := by norm_num [productCutoff]
  obtain ⟨F, hF, hFD, hFC, hFzero⟩ := hcoarse X ψ B E t
    ((le_max_left _ _).trans hX) hψlo hψhi hB hE ht hBE S b d u v hs hb hi
  exact hcount X ψ B E t ((le_max_right _ _).trans hX) (by linarith) (by linarith)
    hB hE ht hBE F hF hFD (by simpa only [Real.rpow_natCast] using hFC) S b d u v hs hb hi hFzero

/-- One original grid and a bounded factor list per grid interval, with a
common coefficient-height bound and a covering occurrence for every
original start. This statement retains rational irreducibility. -/
def CompactOccurrenceCover : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ D N : ℕ, 0 < D ∧ ∃ H X₀ : ℝ, 0 < H ∧ 32 ≤ X₀ ∧
      ∀ X ψ B E : ℝ, X₀ ≤ X →
        productCutoff/2 ≤ ψ → ψ ≤ (2/3)*(1-productCutoff/2) →
        0 < B → 0 < E → B*E = X^ψ →
        ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
          (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
          (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
          ∃ (A : Finset ℝ) (factors : ℝ → Finset SourcePolynomial),
            A.card ≤ 3 * roundedHeight X ψ δ + 1 ∧
            (∀ t ∈ A, 0 < t ∧ (factors t).card ≤ D ∧
              ∀ F ∈ factors t,
                0 < F.totalDegree ∧ F.totalDegree ≤ D ∧
                coarseIntegralPrimitive F ∧ Irreducible (coarseRationalPolynomial F) ∧
                ∀ e, |(F.coeff e : ℝ)| ≤ H * X^N) ∧
            ∀ n ∈ S, ∃ t ∈ A, ∃ F ∈ factors t,
              actualDirectInterval t (roundedHeight X ψ δ : ℝ) (b n) (d n) ∧
              polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0

theorem compact_occurrence_cover : CompactOccurrenceCover := by
  classical
  intro δ hδ hδ₁
  obtain ⟨D, N, hD, H, X₀, hH, hX₀, hcoarse⟩ := compact_coarse_polynomial δ hδ hδ₁
  obtain ⟨K, hK, hfactor⟩ := uniform_primitive_factor_cover D (N : ℝ) H (by positivity) hH.le
  refine ⟨D, N, by omega, K, X₀, hK, hX₀, ?_⟩
  intro X ψ B E hX hψlo hψhi hB hE hBE S b d u v hs hb
  have hρ : 0 < productCutoff := by norm_num [productCutoff]
  have hX1 : 1 ≤ X := by linarith [hX₀.trans hX]
  let M := roundedHeight X ψ δ
  have hM : 1 ≤ M := by
    have h := (rounded_height_bounds X ψ δ hX1 (by linarith) (by linarith) hδ.le).1
    exact_mod_cast h
  obtain ⟨A, hA, hpos, hcover⟩ := actual_box_interval_cover X B E hB hE M hM
  let T (t : ℝ) := S.filter (fun n => actualDirectInterval t (M : ℝ) (b n) (d n))
  have hpart (t : ℝ) (ht : t ∈ A) : ∃ fs : Finset SourcePolynomial,
      fs.card ≤ D ∧ (∀ F ∈ fs,
        0 < F.totalDegree ∧ F.totalDegree ≤ D ∧
        coarseIntegralPrimitive F ∧ Irreducible (coarseRationalPolynomial F) ∧
        ∀ e, |(F.coeff e : ℝ)| ≤ K * X^N) ∧
      ∀ n ∈ T t, ∃ F ∈ fs, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0 := by
    obtain ⟨F, hF, hFD, hFC, hFzero⟩ := hcoarse X ψ B E t hX hψlo hψhi hB hE (hpos t ht) hBE
      (T t) b d u v (fun n hn => hs n (Finset.mem_filter.mp hn).1)
      (fun n hn => hb n (Finset.mem_filter.mp hn).1)
      (fun _ hn => (Finset.mem_filter.mp hn).2)
    obtain ⟨fs, hfs, hfsF, hzeros⟩ := hfactor X hX1 F hF hFD
      (by simpa only [Real.rpow_natCast] using hFC)
    refine ⟨fs, hfs, ?_, fun n hn => hzeros _ (hFzero n hn)⟩
    intro G hG
    obtain ⟨_, hGd, hGD, hGp, hGi, hGc⟩ := hfsF G hG
    exact ⟨hGd, hGD, hGp, hGi, by simpa only [Real.rpow_natCast] using hGc⟩
  let factors (t : ℝ) : Finset SourcePolynomial := if ht : t ∈ A then (hpart t ht).choose else ∅
  refine ⟨A, factors, hA, ?_, ?_⟩
  · intro t ht
    have hh := (hpart t ht).choose_spec
    exact ⟨hpos t ht, by simpa [factors, ht] using And.intro hh.1 hh.2.1⟩
  · intro n hn
    obtain ⟨t, ht, hinterval⟩ := hcover n (b n) (d n) (hb n hn)
    obtain ⟨F, hF, hz⟩ := (hpart t ht).choose_spec.2.2 n (Finset.mem_filter.mpr ⟨hn, hinterval⟩)
    exact ⟨t, ht, F, by simpa [factors, ht] using hF, hinterval, hz⟩

end
end E365Global
