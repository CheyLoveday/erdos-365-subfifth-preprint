import PaperProofs.GenericCoarse
import E365M1.OriginalAmbientRows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Rank loss supplies one integer relation for every row in the class.
With an invertible shift pivot it lies outside the rational shift span. -/
namespace E365Global

universe uCol uIndex
open P0365Subquarter
noncomputable section

/-- The right columns are the chosen shift pivot, after one fixed reordering
of the ambient rectangle. The left columns are its complement. -/
theorem fixed_pivot_relation {n : ℕ} (hn : 0 < n) {κ : Type uCol} [finiteCol : Fintype κ] [decEqCol : DecidableEq κ]
    (ι : Type) (V : Matrix ι (Fin n ⊕ κ) ℤ) (S : Matrix κ (Fin n ⊕ κ) ℚ)
    (hpivot : (S.submatrix id Sum.inr).det ≠ 0) (L : ℝ) (hL : 1 ≤ L)
    (hV : ∀ x j, |(V x (Sum.inl j) : ℝ)| ≤ L)
    (hrank : ∀ f : Fin n → ι, (V.submatrix f Sum.inl).det = 0) :
    ∃ g : (Fin n ⊕ κ) → ℤ, g ≠ 0 ∧ (∀ j, g (Sum.inr j) = 0) ∧
      (∀ j, |(g (Sum.inl j) : ℝ)| ≤ ((n-1).factorial : ℝ)*L^(n-1)) ∧
      (∀ x, ∑ j, V x j*g j = 0) ∧
      ¬ ∃ z : κ → ℚ, Matrix.vecMul z S = fun j => (g j : ℚ) := by
  classical
  obtain ⟨v, hv, hsize, hzero⟩ := generic_bounded_integer_relation n hn ι
    (fun x j => V x (Sum.inl j)) L hL hV hrank
  let g : (Fin n ⊕ κ) → ℤ := Sum.elim v (fun _ => 0)
  have hg : g ≠ 0 := by
    intro h
    exact hv (funext fun j => congrFun h (Sum.inl j))
  refine ⟨g, hg, fun _ => rfl, hsize, ?_, ?_⟩
  · intro x
    simpa [Fintype.sum_sum_type, g] using hzero x
  · rintro ⟨z, hz⟩
    let P := S.submatrix id Sum.inr
    have hinj : Function.Injective (fun y : κ → ℚ => Matrix.vecMul y P) :=
      Matrix.vecMul_injective_of_isUnit (P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hpivot))
    have hright : Matrix.vecMul z P = 0 := by
      funext j
      simpa [P, g, Matrix.vecMul, dotProduct] using congrFun hz (Sum.inr j)
    have hz' : z = 0 := hinj (by simpa using hright)
    rw [hz', Matrix.zero_vecMul] at hz
    apply hg
    funext j
    have hj := congrFun hz j
    change (0 : ℚ) = (g j : ℚ) at hj
    exact_mod_cast hj.symm

open MvPolynomial

private theorem quotient_in_shift_span {κ ν : Type*} [Fintype κ]
    (a c : ℕ) (shifts : κ → Fin 2 →₀ ℕ) (hinj : Function.Injective shifts)
    (hcover : ∀ e : Fin 2 →₀ ℕ, e 0 ≤ a → e 1 ≤ c → ∃ i, shifts i = e)
    (col : ν → Fin 2 →₀ ℕ) (F G : MvPolynomial (Fin 2) ℚ) (hF : F ≠ 0) (hG : G ≠ 0)
    (h0 : G.degreeOf 0 ≤ F.degreeOf 0+a) (h1 : G.degreeOf 1 ≤ F.degreeOf 1+c) (hdiv : F ∣ G) :
    ∃ z : κ → ℚ, Matrix.vecMul z (Matrix.of fun i j =>
        (monomial (shifts i) 1 * F).coeff (col j)) = fun j => G.coeff (col j) := by
  classical
  obtain ⟨H, rfl⟩ := hdiv
  have hH : H ≠ 0 := fun hz => hG (by rw [hz, mul_zero])
  rw [degreeOf_mul_eq hF hH] at h0 h1
  have sub : H.support ⊆ Finset.univ.image shifts := by
    intro e he
    obtain ⟨i, hi⟩ := hcover e ((monomial_le_degreeOf 0 he).trans (by omega))
      ((monomial_le_degreeOf 1 he).trans (by omega))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have expansion : (∑ i, monomial (shifts i) (H.coeff (shifts i))) = H := by
    calc
      _ = ∑ e ∈ Finset.univ.image shifts, monomial e (H.coeff e) :=
        (Finset.sum_image hinj.injOn).symm
      _ = ∑ e ∈ H.support, monomial e (H.coeff e) := by
        symm
        apply Finset.sum_subset sub
        intro e _ he
        simp [notMem_support_iff.mp he]
      _ = H := H.as_sum.symm
  refine ⟨fun i => H.coeff (shifts i), ?_⟩
  funext j
  have he := congrArg (fun P : MvPolynomial (Fin 2) ℚ => (P*F).coeff (col j)) expansion
  simp only [Finset.sum_mul, coeff_sum] at he
  change (∑ i, H.coeff (shifts i)*(monomial (shifts i) 1*F).coeff (col j)) = _
  calc
    _ = ∑ i, (monomial (shifts i) (H.coeff (shifts i))*F).coeff (col j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← coeff_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
    _ = (H*F).coeff (col j) := he
    _ = _ := by rw [mul_comm H F]

/-- Every multiple in the ambient bidegree has a quotient supported on the
shift rectangle. Thus the relation obtained after rank loss is a polynomial
outside the principal ideal of the curve. -/
private theorem fixed_pivot_proper_polynomial_proof {n : ℕ} (hn : 0 < n) {κ : Type uCol}
    [finiteCol : Fintype κ] [decEqCol : DecidableEq κ] (ι : Type) (V : Matrix ι (Fin n ⊕ κ) ℤ)
    (F : MvPolynomial (Fin 2) ℚ) (hF : F ≠ 0) (a c : ℕ)
    (shifts : κ → Fin 2 →₀ ℕ) (hinj : Function.Injective shifts)
    (hcover : ∀ e : Fin 2 →₀ ℕ, e 0 ≤ a → e 1 ≤ c → ∃ i, shifts i = e)
    (col : (Fin n ⊕ κ) → Fin 2 →₀ ℕ) (hcol : Function.Injective col)
    (ha : ∀ j, col j 0 ≤ F.degreeOf 0+a) (hc : ∀ j, col j 1 ≤ F.degreeOf 1+c) :
    let S : Matrix κ (Fin n ⊕ κ) ℚ := Matrix.of fun i j => (monomial (shifts i) 1*F).coeff (col j)
    (S.submatrix id Sum.inr).det ≠ 0 → ∀ L : ℝ, 1 ≤ L →
    (∀ x j, |(V x (Sum.inl j) : ℝ)| ≤ L) →
    (∀ f : Fin n → ι, (V.submatrix f Sum.inl).det = 0) →
    ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ¬ F ∣ G ∧ G.degreeOf 0 ≤ F.degreeOf 0+a ∧
      G.degreeOf 1 ≤ F.degreeOf 1+c ∧ G.support ⊆ Finset.univ.image col ∧
      ∀ x, ∑ j, (V x j : ℚ)*G.coeff (col j) = 0 := by
  classical
  intro S hpivot L hL hV hrank
  obtain ⟨g, hg, _, _, hz, hout⟩ := fixed_pivot_relation hn ι V S hpivot L hL hV hrank
  let G : MvPolynomial (Fin 2) ℚ := ∑ j, monomial (col j) (g j : ℚ)
  have coeffs (j) : G.coeff (col j) = (g j : ℚ) := by
    simp only [G, coeff_sum, coeff_monomial, hcol.eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hG : G ≠ 0 := by
    intro h
    apply hg
    funext j
    have hj := coeffs j
    rw [h, MvPolynomial.coeff_zero] at hj
    change (0 : ℚ) = (g j : ℚ) at hj
    change g j = 0
    exact_mod_cast hj.symm
  have sub : G.support ⊆ Finset.univ.image col := by
    intro e he
    by_contra h
    have hmiss (j) : col j ≠ e := fun hj => h (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    exact (mem_support_iff.mp he) (by simp [G, coeff_sum, coeff_monomial, hmiss])
  have deg (k : Fin 2) (D : ℕ) (hD : ∀ j, col j k ≤ D) : G.degreeOf k ≤ D := by
    apply degreeOf_le_iff.mpr
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (sub he)
    exact hD j
  refine ⟨G, hG, ?_, deg 0 _ ha, deg 1 _ hc, sub, ?_⟩
  · intro hdiv
    obtain ⟨z, h⟩ := quotient_in_shift_span a c shifts hinj hcover col F G hF hG
      (deg 0 _ ha) (deg 1 _ hc) hdiv
    exact hout ⟨z, h.trans (funext coeffs)⟩
  · intro x
    simp only [coeffs]
    exact_mod_cast hz x

/-- The original fixed-pivot statement, with its universe parameter instantiated. -/
theorem fixed_pivot_proper_polynomial : type_of% (@fixed_pivot_proper_polynomial_proof.{uCol}) :=
  @fixed_pivot_proper_polynomial_proof.{uCol}

#print axioms fixed_pivot_proper_polynomial

private theorem cleared_power (s t a k : ℕ) (ht : 0 < t) (hk : k ≤ a) :
    (s : ℚ)^k * (t : ℚ)^(a-k) = (t : ℚ)^a * ((s : ℚ)/t)^k := by
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : (t : ℚ)^a = (t : ℚ)^k*(t : ℚ)^(a-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [he, div_pow]
  field_simp <;> ring

/-- Reverse the common row clearing on an arbitrary supported rational
relation. Both coordinates are evaluated at the original source. -/
theorem eval_zero_of_cleared_relation {ν : Type uIndex} [finiteIndex : Fintype ν]
    (a c b d u v : ℕ) (hd : 0 < d) (hu : 0 < u) (col : ν → Fin 2 →₀ ℕ)
    (hinj : Function.Injective col) (ha : ∀ j, col j 0 ≤ a) (hc : ∀ j, col j 1 ≤ c)
    (G : MvPolynomial (Fin 2) ℚ) (hsupp : G.support ⊆ Finset.univ.image col)
    (hz : ∑ j, (E365M1.rectangleRow a c b d u v (col j 0) (col j 1) : ℚ)*G.coeff (col j) = 0) :
    MvPolynomial.eval (sourcePoint b d u v) G = 0 := by
  classical
  let f := fun e : Fin 2 →₀ ℕ => monomial e (G.coeff e)
  have hsum : (∑ j, f (col j)) = G := by
    calc
      _ = ∑ e ∈ Finset.univ.image col, f e := (Finset.sum_image hinj.injOn).symm
      _ = ∑ e ∈ G.support, f e := by
        symm
        apply Finset.sum_subset hsupp
        intro e _ he
        simp [f, notMem_support_iff.mp he]
      _ = G := G.as_sum.symm
  let H : ℚ := (d : ℚ)^a * (u : ℚ)^c
  have hH : H ≠ 0 := by dsimp [H]; positivity
  have he (j : ν) : H * MvPolynomial.eval (sourcePoint b d u v) (f (col j)) =
      (E365M1.rectangleRow a c b d u v (col j 0) (col j 1) : ℚ)*G.coeff (col j) := by
    simp only [f, eval_monomial, (col j).prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two,
      sourcePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      E365M1.rectangleRow, Int.cast_mul, Int.cast_pow, Int.cast_natCast, H]
    have h1 := cleared_power b d a (col j 0) hd (ha j)
    have h2 := cleared_power v u c (col j 1) hu (hc j)
    calc
      _ = ((d : ℚ)^a*((b : ℚ)/d)^(col j 0))*((u : ℚ)^c*((v : ℚ)/u)^(col j 1))*G.coeff (col j) := by ring
      _ = _ := by rw [← h1, ← h2]; ring
  have heval : H * MvPolynomial.eval (sourcePoint b d u v) G = 0 := calc
    _ = H * MvPolynomial.eval (sourcePoint b d u v) (∑ j, f (col j)) := by rw [hsum]
    _ = ∑ j, H * MvPolynomial.eval (sourcePoint b d u v) (f (col j)) := by rw [map_sum, Finset.mul_sum]
    _ = _ := (Finset.sum_congr rfl (fun j _ => he j)).trans hz
  exact (mul_eq_zero.mp heval).resolve_left hH

#print axioms eval_zero_of_cleared_relation

/-- Choose a pivot once for the primitive factor, then obtain a proper
relation on the entire original class from rank loss on every ordered tuple. -/
private theorem original_class_proper_relation_proof {n : ℕ} (hn : 0 < n) {κ : Type uCol}
    [finiteCol : Fintype κ] [orderCol : LinearOrder κ] (F : SourcePolynomial) (hprim : coarseIntegralPrimitive F)
    (hF : coarseRationalPolynomial F ≠ 0) (a c B : ℕ)
    (shifts : κ → Fin 2 →₀ ℕ) (horder : StrictMono (fun i => shifts i 0+B*shifts i 1))
    (hcover : ∀ e : Fin 2 →₀ ℕ, e 0 ≤ a → e 1 ≤ c → ∃ i, shifts i = e)
    (col : (Fin n ⊕ κ) → Fin 2 →₀ ℕ) (hinj : Function.Injective col)
    (htranslate : ∀ t ∈ F.support, ∀ i, ∃ j, col j = shifts i+t)
    (P : Finset ℕ) (b d u v : ℕ → ℕ) (hs : ∀ x ∈ P, PairSource x (b x) (d x) (u x) (v x)) :
    let Fq := coarseRationalPolynomial F
    let A := Fq.degreeOf 0+a
    let C := Fq.degreeOf 1+c
    let V : Matrix P (Fin n ⊕ κ) ℤ := Matrix.of fun x j =>
      E365M1.rectangleRow A C (b x) (d x) (u x) (v x) (col j 0) (col j 1)
    (∀ j, col j 0 ≤ A) → (∀ j, col j 1 ≤ C) →
    (∀ rows : Fin n → P, ∀ cols : Fin n → Fin n ⊕ κ, Function.Injective cols →
      (V.submatrix rows cols).det = 0) →
    ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧ ¬ Fq ∣ G ∧ G.degreeOf 0 ≤ A ∧
      G.degreeOf 1 ≤ C ∧ ∀ x ∈ P, MvPolynomial.eval (sourcePoint (b x) (d x) (u x) (v x)) G = 0 := by
  classical
  intro Fq A C V ha hc hrank
  obtain ⟨t, ht, hodd⟩ := E365M1.primitive_shift_minor_avoids_prime F hprim shifts B horder 2 Nat.prime_two
  choose pick hpick using htranslate t ht
  have hshift : Function.Injective shifts := fun i j he =>
    horder.injective (congrArg (fun e : Fin 2 →₀ ℕ => e 0+B*e 1) he)
  have hpicki : Function.Injective pick := by
    intro i j he
    have hh := congrArg col he
    rw [hpick, hpick] at hh
    exact hshift (add_right_cancel hh)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair Sum.inr pick Sum.inr_injective hpicki
  let cols := col ∘ π
  let U := V.submatrix id π
  let S : Matrix κ (Fin n ⊕ κ) ℚ := Matrix.of fun i j => (monomial (shifts i) 1*Fq).coeff (cols j)
  have he : (Int.castRingHom ℚ).mapMatrix (E365M1.shiftMinor F shifts t) = S.submatrix id Sum.inr := by
    ext i j
    change ((monomial (shifts i) 1*F).coeff (shifts j+t) : ℚ) = (monomial (shifts i) 1*Fq).coeff (col (π (Sum.inr j)))
    rw [hπ, hpick]
    change (Int.castRingHom ℚ) ((monomial (shifts i) 1*F).coeff _) = _
    rw [← MvPolynomial.coeff_map]
    simp [Fq, coarseRationalPolynomial]
  have hz : (E365M1.shiftMinor F shifts t).det ≠ 0 := fun h => hodd (by rw [h]; exact dvd_zero _)
  have hpivot : (S.submatrix id Sum.inr).det ≠ 0 := by
    rw [← he, ← RingHom.map_det]
    change ((E365M1.shiftMinor F shifts t).det : ℚ) ≠ 0
    exact_mod_cast hz
  let total := ∑ x : P, ∑ j : Fin n, |(U x (Sum.inl j) : ℝ)|
  have htotal : 0 ≤ total := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsize (x : P) (j : Fin n) : |(U x (Sum.inl j) : ℝ)| ≤ total+1 := by
    have hj := Finset.single_le_sum (f := fun j : Fin n => |(U x (Sum.inl j) : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hx := Finset.single_le_sum (f := fun x : P => ∑ j : Fin n, |(U x (Sum.inl j) : ℝ)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    exact (hj.trans hx).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨G, hG, hproper, hdeg0, hdeg1, hsupp, hzero⟩ :=
    fixed_pivot_proper_polynomial hn P U Fq hF a c shifts hshift hcover cols
      (hinj.comp π.injective) (fun j => ha (π j)) (fun j => hc (π j)) hpivot
      (total+1) (by linarith) hsize (fun rows => hrank rows (π ∘ Sum.inl) (π.injective.comp Sum.inl_injective))
  refine ⟨G, hG, hproper, hdeg0, hdeg1, ?_⟩
  intro x hx
  exact eval_zero_of_cleared_relation A C (b x) (d x) (u x) (v x) (hs x hx).2.1 (hs x hx).2.2.1
    cols (hinj.comp π.injective) (fun j => ha (π j)) (fun j => hc (π j)) G hsupp (hzero ⟨x, hx⟩)

/-- The original fixed-pivot statement, with its universe parameter instantiated. -/
theorem original_class_proper_relation : type_of% (@original_class_proper_relation_proof.{uCol}) :=
  @original_class_proper_relation_proof.{uCol}

#print axioms original_class_proper_relation

end
end E365Global
