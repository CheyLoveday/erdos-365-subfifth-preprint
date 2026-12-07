import E365M1.OriginalAmbientShiftMinors
import E365M1.ShiftCoefficientCompactness
import E365M1.CenteredAmbientScaling
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Center the original shift rows, then transport the compact norm bound
back to their actual weighted complementary minors. -/
namespace E365M1

open Matrix MvPolynomial P0365Subquarter
open scoped BigOperators
noncomputable section

/-- Coefficient vector whose sup norm is the centered height of the factor. -/
def centeredCoefficients {μ : Type*} (F : SourcePolynomial) (R : ℂ) (r q : ℕ)
    (coefficientExponent : μ → Fin 2 →₀ ℕ) : μ → ℂ :=
  fun t => (F.coeff (coefficientExponent t) : ℂ) *
    centeredColumn R r q (coefficientExponent t 0) (coefficientExponent t 1)

private theorem centered_shift_entry {μ κ ν : Type*} [Fintype μ]
    (F : SourcePolynomial) (R : ℂ) (hR : R ≠ 0) (a c r q : ℕ)
    (shifts : κ → Fin 2 →₀ ℕ) (coefficientExponent : μ → Fin 2 →₀ ℕ)
    (columnExponent : ν → Fin 2 →₀ ℕ) (hcoeff : Function.Injective coefficientExponent)
    (hcover : ∀ t ∈ F.support, ∃ j, coefficientExponent j = t) (i : κ) (j : ν) :
    (ambientShiftRows F shifts columnExponent i j : ℂ) *
        centeredColumn R (a+r) (c+q) (columnExponent j 0) (columnExponent j 1) =
      centeredColumn R a c (shifts i 0) (shifts i 1) *
        coefficientShiftRows shifts coefficientExponent columnExponent
          (centeredCoefficients F R r q coefficientExponent) i j := by
  classical
  by_cases he : ∃ t, shifts i + coefficientExponent t = columnExponent j
  · obtain ⟨t, ht⟩ := he
    have hsum : coefficientShiftRows shifts coefficientExponent columnExponent
        (centeredCoefficients F R r q coefficientExponent) i j =
        centeredCoefficients F R r q coefficientExponent t := by
      change (∑ s, if shifts i + coefficientExponent s = columnExponent j then
        centeredCoefficients F R r q coefficientExponent s else 0) = _
      rw [Finset.sum_eq_single t]
      · simp [ht]
      · intro s _ hs
        apply if_neg
        intro hh
        exact hs (hcoeff (add_left_cancel (hh.trans ht.symm)))
      · simp
    have hentry : ambientShiftRows F shifts columnExponent i j = F.coeff (coefficientExponent t) := by
      change (monomial (shifts i) 1 * F).coeff (columnExponent j) = _
      rw [← ht]
      simpa only [one_mul] using
        (MvPolynomial.coeff_monomial_mul (coefficientExponent t) (shifts i) (1:ℤ) F)
    rw [hsum,hentry, ← ht]
    simp only [Finsupp.add_apply, centeredCoefficients]
    rw [add_comm (shifts i 0) (coefficientExponent t 0),
      add_comm (shifts i 1) (coefficientExponent t 1),
      centered_column_product_coordinates R hR a c r q
        (coefficientExponent t 0) (coefficientExponent t 1) (shifts i 0) (shifts i 1)]
    ring
  · have hzero : ambientShiftRows F shifts columnExponent i j = 0 := by
      change (monomial (shifts i) 1 * F).coeff (columnExponent j) = 0
      rw [MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul]
        by_contra hn
        obtain ⟨t, ht⟩ := hcover _ (MvPolynomial.mem_support_iff.mpr hn)
        apply he
        exact ⟨t, by rw [ht, add_comm, tsub_add_cancel_of_le hle]⟩
      · rfl
    have hsum : coefficientShiftRows shifts coefficientExponent columnExponent
        (centeredCoefficients F R r q coefficientExponent) i j = 0 := by
      change (∑ t, if shifts i + coefficientExponent t = columnExponent j then
        centeredCoefficients F R r q coefficientExponent t else 0) = 0
      apply Finset.sum_eq_zero
      intro t _
      exact if_neg (fun ht => he ⟨t, ht⟩)
    simp [hzero, hsum]

private theorem centered_shift_selected_minor {μ κ ν : Type*}
    [Fintype μ] [Fintype κ] [DecidableEq κ]
    (F : SourcePolynomial) (R : ℂ) (hR : R ≠ 0) (a c r q : ℕ)
    (shifts : κ → Fin 2 →₀ ℕ) (coefficientExponent : μ → Fin 2 →₀ ℕ)
    (columnExponent : ν → Fin 2 →₀ ℕ) (hcoeff : Function.Injective coefficientExponent)
    (hcover : ∀ t ∈ F.support, ∃ j, coefficientExponent j = t) (cols : κ → ν) :
    (∏ j, centeredColumn R (a+r) (c+q) (columnExponent (cols j) 0)
      (columnExponent (cols j) 1)) *
        (((ambientShiftRows F shifts columnExponent).submatrix id cols).det : ℂ) =
      (∏ i, centeredColumn R a c (shifts i 0) (shifts i 1)) *
        ((coefficientShiftRows shifts coefficientExponent columnExponent
          (centeredCoefficients F R r q coefficientExponent)).submatrix id cols).det := by
  let M := (ambientShiftRows F shifts columnExponent).submatrix id cols
  let N := (Int.castRingHom ℂ).mapMatrix M
  let P := (coefficientShiftRows shifts coefficientExponent columnExponent
    (centeredCoefficients F R r q coefficientExponent)).submatrix id cols
  let row (i : κ) := centeredColumn R a c (shifts i 0) (shifts i 1)
  let col (j : κ) := centeredColumn R (a+r) (c+q) (columnExponent (cols j) 0)
    (columnExponent (cols j) 1)
  have hM : N * Matrix.diagonal col = Matrix.diagonal row * P := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact centered_shift_entry F R hR a c r q shifts coefficientExponent columnExponent
      hcoeff hcover i (cols j)
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet
  have hcast : (M.det : ℂ) = N.det := by
    change (Int.castRingHom ℂ) M.det = _
    exact RingHom.map_det _ _
  change (∏ j, col j) * (M.det : ℂ) = (∏ i, row i) * P.det
  rw [hcast, mul_comm (∏ j, col j)]
  exact hdet

private theorem coefficient_shift_smul {μ κ ν : Type*} [Fintype μ]
    (shifts : κ → Fin 2 →₀ ℕ) (coefficientExponent : μ → Fin 2 →₀ ℕ)
    (columnExponent : ν → Fin 2 →₀ ℕ) (z : ℂ) (x : μ → ℂ) :
    coefficientShiftRows shifts coefficientExponent columnExponent (z • x) =
      z • coefficientShiftRows shifts coefficientExponent columnExponent x := by
  classical
  ext i j
  change (∑ t, if shifts i + coefficientExponent t = columnExponent j then z * x t else 0) =
    z * ∑ t, if shifts i + coefficientExponent t = columnExponent j then x t else 0
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

/-- The centered shift exterior bound for the same integral coefficient matrix.
The coefficient height is the actual sup norm, and the constant precedes
the choice of the original assigned curve and its scaling parameter. -/
theorem original_centered_shift_minor_lower_bound {μ κ ν : Type*}
    [finCoeff : Fintype μ] [finShift : Fintype κ] [ordShift : LinearOrder κ]
    (shifts : κ → Fin 2 →₀ ℕ)
    (coefficientExponent : μ → Fin 2 →₀ ℕ) (columnExponent : ν → Fin 2 →₀ ℕ)
    (hcoeff : Function.Injective coefficientExponent)
    (B : ℕ) (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (select : μ → κ → ν) (hselect : ∀ t i, columnExponent (select t i) =
      shifts i + coefficientExponent t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : SourcePolynomial) (R : ℂ) (a c r q : ℕ),
      R ≠ 0 →
      (∀ t ∈ F.support, ∃ j, coefficientExponent j = t) →
      (∏ i, centeredColumn R a c (shifts i 0) (shifts i 1)) = 1 →
      0 < ‖centeredCoefficients F R r q coefficientExponent‖ →
      ∃ t, C * ‖centeredCoefficients F R r q coefficientExponent‖ ^ Fintype.card κ ≤
        ‖(∏ j, centeredColumn R (a+r) (c+q) (columnExponent (select t j) 0)
          (columnExponent (select t j) 1)) *
          (((ambientShiftRows F shifts columnExponent).submatrix id (select t)).det : ℂ)‖ := by
  obtain ⟨C, hC, hbound⟩ := normalized_shift_minor_uniform_lower_bound shifts coefficientExponent
    columnExponent hcoeff B horder select hselect
  refine ⟨C, hC, ?_⟩
  intro F R a c r q hR hcover hrows hheight
  let x := centeredCoefficients F R r q coefficientExponent
  let h : ℂ := (‖x‖ : ℂ)
  have hh : h ≠ 0 := by
    change (‖x‖ : ℂ) ≠ 0
    exact_mod_cast hheight.ne'
  have hnorm : ‖h‖ = ‖x‖ := by
    simp only [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  let y := h⁻¹ • x
  have hy : ‖y‖ = 1 := by
    change ‖h⁻¹ • x‖ = 1
    rw [norm_smul, norm_inv, hnorm, inv_mul_cancel₀ hheight.ne']
  obtain ⟨t, ht⟩ := hbound y hy
  refine ⟨t, ?_⟩
  have hs : h • y = x := by
    change h • (h⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hh, one_smul]
  have hmatrix : (coefficientShiftRows shifts coefficientExponent columnExponent x).submatrix
      id (select t) =
      h • (coefficientShiftRows shifts coefficientExponent columnExponent y).submatrix
        id (select t) := by
    rw [← hs, coefficient_shift_smul] <;> rfl
  rw [centered_shift_selected_minor F R hR a c r q shifts coefficientExponent columnExponent
    hcoeff hcover, hrows, one_mul]
  change C * ‖x‖ ^ Fintype.card κ ≤
    ‖((coefficientShiftRows shifts coefficientExponent columnExponent x).submatrix id (select t)).det‖
  rw [hmatrix, Matrix.det_smul, norm_mul, norm_pow, hnorm]
  calc
    C * ‖x‖ ^ Fintype.card κ = ‖x‖ ^ Fintype.card κ * C := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

end
end E365M1
