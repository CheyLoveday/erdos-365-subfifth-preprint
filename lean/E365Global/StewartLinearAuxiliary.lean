import E365Global.StewartAuxiliaryHeight
import E365Global.StewartRationalJets
import E365Global.StewartWronskian

/-! The integer solution of the coefficient system supplies the two actual
univariate polynomials in Thue's linear auxiliary A(X)+Y B(X). -/
namespace E365Global.Stewart
open Polynomial StewartFoundation
noncomputable section
set_option autoImplicit false
attribute [local instance] Matrix.seminormedAddCommGroup

def linearSlice {m : ℕ} (c : rectangle m 1 → ℤ) (b : Fin 2) : ℤ[X] :=
  ∑ i : Fin (m+1), monomial i.val (c (i,b))

theorem slice_degree {m : ℕ} (c : rectangle m 1 → ℤ) (b : Fin 2) : (linearSlice c b).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_monomial_le _).trans (by have h:=i.isLt; omega))

theorem slice_coeff {m : ℕ} (c : rectangle m 1 → ℤ) (b : Fin 2) (i : Fin (m+1)) :
    (linearSlice c b).coeff i.val=c (i,b) := by
  classical
  unfold linearSlice
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [coeff_monomial,show j.val ≠ i.val from fun hh => h (Fin.ext hh)]
  · simp

theorem slice_norm {m : ℕ} (c : rectangle m 1 → ℤ) (b : Fin 2) (i : ℕ) :
    ‖((linearSlice c b).map (Int.castRingHom ℂ)).coeff i‖ ≤ ‖c‖ := by
  by_cases h : i < m+1
  · rw [coeff_map,slice_coeff c b ⟨i,h⟩,Int.coe_castRingHom,Complex.norm_intCast]
    simpa only [Int.norm_eq_abs] using norm_le_pi_norm c (⟨i,h⟩,b)
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (lt_of_le_of_lt (slice_degree c b) (by omega))),norm_zero]
    exact norm_nonneg _

theorem slice_rectangle_jet {m : ℕ} (c : rectangle m 1 → ℤ) (z w : ℂ) (j : ℕ) :
    (hasseDeriv j ((linearSlice c 0).map (Int.castRingHom ℂ)+C w*(linearSlice c 1).map (Int.castRingHom ℂ))).eval z =
    rectangleJet m 1 (auxiliaryPolynomial c) z w (j,0) := by
  have hs (b : Fin 2) : (hasseDeriv j ((linearSlice c b).map (Int.castRingHom ℂ))).eval z =
      ∑ i : Fin (m+1), (c (i,b):ℂ)*((i.val.choose j:ℂ)*z^(i.val-j)) := by
    simp only [linearSlice,Polynomial.map_sum,map_sum,map_monomial,hasseDeriv_monomial,eval_finsetSum,eval_monomial,Int.coe_castRingHom]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← smul_eq_C_mul,map_add,map_smul,eval_add,eval_smul,hs,hs,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  unfold rectangleJet rectangle
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  have h0 : (auxiliaryPolynomial c).coeff (exponentPair i.val 0)=c (i,0) := auxiliary_coeff c (i,0)
  have h1 : (auxiliaryPolynomial c).coeff (exponentPair i.val 1)=c (i,1) := auxiliary_coeff c (i,1)
  simp only [h0,h1,Fin.val_zero,Fin.val_one,Nat.choose_zero_right,Nat.cast_one,one_mul,mul_one,
    Nat.sub_zero,pow_zero,pow_one]
  ring

theorem exists_linear_auxiliary (α : ℂ) (hα : IsIntegral ℤ α) (d m k : ℕ)
    (M : ℝ) (hM : 16 ≤ M) (hmeas : integerMahlerMeasure (minpoly ℤ α) ≤ M)
    (hbase : (4:ℝ)^(minpoly ℤ α).natDegree ≤ M) (he : 0 < (minpoly ℤ α).natDegree)
    (hk : 0 < k) (hspace : (minpoly ℤ α).natDegree*k < 2*(m+1))
    (hratio : (((minpoly ℤ α).natDegree:ℝ)*k)/(2*((m:ℝ)+1)-((minpoly ℤ α).natDegree:ℝ)*k) ≤ 8*(d:ℝ)) :
    ∃ c : rectangle m 1 → ℤ, (linearSlice c 0 ≠ 0 ∨ linearSlice c 1 ≠ 0) ∧
      ‖c‖ ≤ M^(24*d*(m+1)) ∧
      (X-C α)^k ∣ (linearSlice c 0).map (Int.castRingHom ℂ)+C α*(linearSlice c 1).map (Int.castRingHom ℂ) := by
  classical
  let g := minpoly ℤ α
  let J := (Finset.range k).image (fun j : ℕ => (j,(0:ℕ)))
  have hJ : J.card=k := by
    unfold J
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),Finset.card_range]
  obtain ⟨c,hP,hC,hv⟩ := exists_jet_auxiliary α hα m 1 J (by rw [hJ]; exact Nat.mul_pos hk he)
    (by rw [hJ,Nat.mul_comm k,Nat.mul_comm (m+1)]; exact hspace)
  refine ⟨c,?_,?_,?_⟩
  · by_contra! hh
    have hc (t : rectangle m 1) : c t=0 := by
      rcases t with ⟨i,b⟩
      have h := (slice_coeff c b i).symm
      fin_cases b
      · simpa [hh.1] using h
      · simpa [hh.2] using h
    apply hP
    simp [auxiliaryPolynomial,hc]
  · apply hC.trans
    let MM := M^(2*(m+1))
    have hMM : max 1 ‖jetMatrix g m 1 J‖ ≤ MM := max_le (one_le_pow₀ (by linarith)) (jet_matrix_mahler g (minpoly.monic hα) he M hM hmeas hbase m 1 J)
    have hN : Fintype.card (rectangle m 1)=2*(m+1) := by simp [rectangle,Nat.mul_comm]
    have hR : Fintype.card ((↥J) × Fin g.natDegree)=g.natDegree*k := by simp [hJ,Nat.mul_comm]
    have hNpow : (2*((m:ℝ)+1)) ≤ M^(m+1) := by
      calc
        _ ≤ 2*(2:ℝ)^m := by exact_mod_cast Nat.mul_le_mul_left 2 m.lt_two_pow_self
        _ = (2:ℝ)^(m+1) := (pow_succ' _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hb : (2*((m:ℝ)+1))*max 1 ‖jetMatrix g m 1 J‖ ≤ M^(3*(m+1)) := by
      calc
        _ ≤ M^(m+1)*MM := mul_le_mul hNpow hMM (le_trans zero_le_one (le_max_left _ _)) (by positivity)
        _ = _ := by dsimp [MM]; rw [← pow_add]; congr 1; omega
    change ((Fintype.card (rectangle m 1):ℝ)*max 1 ‖jetMatrix g m 1 J‖)^
      ((Fintype.card (↥J × Fin g.natDegree):ℝ)/((Fintype.card (rectangle m 1):ℝ)-(Fintype.card (↥J × Fin g.natDegree):ℝ))) ≤ _
    rw [hN,hR]; push_cast
    let ρ := ((g.natDegree:ℝ)*k)/(2*((m:ℝ)+1)-(g.natDegree:ℝ)*k)
    have hpos : 0 ≤ ρ := by
      have hh : (g.natDegree:ℝ)*(k:ℝ)<2*((m:ℝ)+1) := by exact_mod_cast hspace
      exact div_nonneg (by positivity) (by linarith)
    calc
      _ ≤ (M^(3*(m+1)))^ρ := Real.rpow_le_rpow (by positivity) hb hpos
      _ ≤ (M^(3*(m+1)))^((8*d:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by linarith)) (by simpa only [ρ,g,Nat.cast_mul,Nat.cast_ofNat] using hratio)
      _ = _ := by rw [Real.rpow_natCast,← pow_mul]; congr 1; ring
  · apply order_from_jets
    intro j hj
    rw [slice_rectangle_jet,rectangleJet_diagonal]
    exact hv (j,0) (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)

end
end E365Global.Stewart
