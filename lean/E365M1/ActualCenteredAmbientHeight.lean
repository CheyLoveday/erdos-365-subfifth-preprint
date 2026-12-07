import E365M1.CenteredShiftMinorTransfer
import E365M1.SameSmoothClassHeight

/-! The exact centered height inequality for a fixed full ambient rectangle
and the original smooth evaluation tuple. -/
namespace E365M1

open Matrix MvPolynomial P0365Subquarter
open scoped Matrix BigOperators
noncomputable section

private theorem centered_enumerated_rectangle_prod_one {ν : Type*} [Fintype ν]
    (R : ℂ) (hR : R ≠ 0) (a c : ℕ) (coordinates : ν → Fin 2 →₀ ℕ)
    (layout : ν ≃ Fin (a+1) × Fin (c+1))
    (hI : ∀ j, coordinates j 0 = (layout j).1.val)
    (hJ : ∀ j, coordinates j 1 = (layout j).2.val) :
    (∏ j, centeredColumn R a c (coordinates j 0) (coordinates j 1)) = 1 := by
  let w (z : Fin (a+1) × Fin (c+1)) := centeredColumn R a c z.1.val z.2.val
  calc
    _ = ∏ j, w (layout j) := by
      apply Finset.prod_congr rfl
      intro j _
      simp only [hI j, hJ j, w]
    _ = ∏ z, w z := Equiv.prod_comp layout w
    _ = 1 := centered_columns_prod_one R hR a c

private theorem centered_coefficients_norm_pos {μ : Type*} [Fintype μ]
    (F : SourcePolynomial) (hF : F ≠ 0) (R : ℂ) (hR : R ≠ 0)
    (r q : ℕ) (coefficientExponent : μ → Fin 2 →₀ ℕ)
    (hcover : ∀ t ∈ F.support, ∃ j, coefficientExponent j = t) :
    0 < ‖centeredCoefficients F R r q coefficientExponent‖ := by
  apply norm_pos_iff.mpr
  intro hz
  apply hF
  ext t
  rw [MvPolynomial.coeff_zero]
  by_cases ht : t ∈ F.support
  · obtain ⟨j, hj⟩ := hcover t ht
    have hc : (F.coeff t : ℂ) * centeredColumn R r q (t 0) (t 1) = 0 := by
      simpa only [centeredCoefficients, hj, Pi.zero_apply] using congrFun hz j
    have hw : centeredColumn R r q (t 0) (t 1) ≠ 0 := zpow_ne_zero _ hR
    exact_mod_cast (mul_eq_zero.mp hc).resolve_right hw
  · exact MvPolynomial.notMem_support_iff.mp ht

/-- An enumeration and the two coordinate identities of a complete rectangle. -/
structure CenteredRectangleEnumeration (ι : Type*) (a c : ℕ) (exponent : ι → Fin 2 →₀ ℕ) where
  toEquiv : ι ≃ Fin (a+1) × Fin (c+1)
  first : ∀ j, exponent j 0 = (toEquiv j).1.val
  second : ∀ j, exponent j 1 = (toEquiv j).2.val

/-- In a fixed ambient rectangle a uniform constant times the centered
height to the number of shifts pays at least the full smooth-class power
of the prime. The evaluation upper bound is on normalized determinants
of the same integer rows and column order. -/
theorem actual_centered_ambient_height_inequality {n : ℕ} {μ κ : Type*}
    [finCoeff : Fintype μ] [finShift : Fintype κ] [ordShift : LinearOrder κ]
    (hn : 0 < n) (B a c r q : ℕ)
    (shifts : κ → Fin 2 →₀ ℕ)
    (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (shiftLayout : CenteredRectangleEnumeration κ a c shifts)
    (coefficientExponent : μ → Fin 2 →₀ ℕ)
    (hcoeff : Function.Injective coefficientExponent)
    (columnExponent : (Fin n ⊕ κ) → Fin 2 →₀ ℕ)
    (columnLayout : CenteredRectangleEnumeration (Fin n ⊕ κ) (a+r) (c+q) columnExponent)
    (select : μ → κ → Fin n ⊕ κ)
    (hselect : ∀ t i, columnExponent (select t i) = shifts i + coefficientExponent t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SourcePolynomial) (p : ℕ) (b d u v : Fin n → ℕ) (R : ℂ) (T : ℝ),
      F ≠ 0 → coarseIntegralPrimitive F → p.Prime → R ≠ 0 →
      (∀ t ∈ F.support, ∃ j, coefficientExponent j = t) →
      (∀ i, 0 < d i) → (∀ i, 0 < u i) →
      (∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
      (∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p) →
      (∀ i j, sourceReduction (b i) (d i) (u i) (v i) p =
        sourceReduction (b j) (d j) (u j) (v j) p) →
      (∃ cols : Fin n → Fin n ⊕ κ, Function.Injective cols ∧
        ((clearedAmbientRows (a+r) (c+q) b d u v columnExponent).submatrix id cols).det ≠ 0) →
      OriginalAmbientAnalyticBound R b d u v columnExponent T →
      (p : ℝ)^n.choose 2 * (C * ‖centeredCoefficients F R r q coefficientExponent‖ ^ Fintype.card κ) ≤
        ‖(∏ i, (d i : ℂ)^(a+r) * (u i : ℂ)^(c+q)) *
          (R^(2*(a+r)+3*(c+q)))^n‖ * T := by
  obtain ⟨C, hC, hbound⟩ := original_centered_shift_minor_lower_bound shifts coefficientExponent
    columnExponent hcoeff B horder select hselect
  refine ⟨C, hC, ?_⟩
  intro F p b d u v R T hF hprim hp hR hcover hd hu hroot hg hres hfull hupper
  have hcolumn : Function.Injective columnExponent := by
    intro i j hij
    apply columnLayout.toEquiv.injective
    apply Prod.ext
    · apply Fin.ext
      rw [← columnLayout.first i, ← columnLayout.first j, hij]
    · apply Fin.ext
      rw [← columnLayout.second i, ← columnLayout.second j, hij]
  have ha (j : Fin n ⊕ κ) : columnExponent j 0 ≤ a+r := by
    rw [columnLayout.first j]
    exact Nat.le_of_lt_succ (columnLayout.toEquiv j).1.isLt
  have hc (j : Fin n ⊕ κ) : columnExponent j 1 ≤ c+q := by
    rw [columnLayout.second j]
    exact Nat.le_of_lt_succ (columnLayout.toEquiv j).2.isLt
  have htranslate (t : Fin 2 →₀ ℕ) (ht : t ∈ F.support) (s : κ) :
      ∃ j, columnExponent j = shifts s + t := by
    obtain ⟨z, hz⟩ := hcover t ht
    exact ⟨select z s, by rw [hselect, hz]⟩
  have hselected (t : μ) : Function.Injective (select t) := by
    intro i j hij
    have h := congrArg columnExponent hij
    simp only [hselect] at h
    exact horder.injective (congrArg (fun e : Fin 2 →₀ ℕ => e 0 + B * e 1) (add_right_cancel h))
  have hrows := centered_enumerated_rectangle_prod_one R hR a c shifts shiftLayout.toEquiv shiftLayout.first shiftLayout.second
  have hcols := centered_enumerated_rectangle_prod_one R hR (a+r) (c+q) columnExponent
    columnLayout.toEquiv columnLayout.first columnLayout.second
  obtain ⟨t, ht⟩ := hbound F R a c r q hR hcover hrows
    (centered_coefficients_norm_pos F hF R hR r q coefficientExponent hcover)
  exact smooth_original_ambient_height_inequality hn F hprim shifts B (a+r) (c+q) p hp horder
    columnExponent hcolumn ha hc htranslate b d u v hd hu hroot hg hres hfull R hR _ T hcols
    ⟨select t, hselected t, ht⟩ hupper

end
end E365M1
