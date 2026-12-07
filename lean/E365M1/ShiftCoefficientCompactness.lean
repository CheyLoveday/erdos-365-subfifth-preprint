import E365M1.ShiftMinors
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-! Uniform lower bounds for actual translated-column determinants of a
normalized coefficient vector in the fixed factor rectangle. -/
namespace E365M1

open Matrix
open scoped BigOperators
noncomputable section

/-- Matrix of the translations of a fixed vector of bivariate coefficients. -/
def coefficientShiftRows {μ κ ν : Type*} [Fintype μ]
    (shifts : κ → Fin 2 →₀ ℕ)
    (coefficientExponent : μ → Fin 2 →₀ ℕ) (columnExponent : ν → Fin 2 →₀ ℕ)
    (x : μ → ℂ) : Matrix κ ν ℂ := by
  classical
  exact fun i j => ∑ t, if shifts i + coefficientExponent t = columnExponent j then x t else 0

private def coefficientShiftWeight (B : ℕ) (e : Fin 2 →₀ ℕ) : ℕ := e 0 + B * e 1

private theorem coefficient_shift_weight_add (B : ℕ) (e f : Fin 2 →₀ ℕ) :
    coefficientShiftWeight B (e + f) = coefficientShiftWeight B e + coefficientShiftWeight B f := by
  simp only [coefficientShiftWeight, Finsupp.add_apply, Nat.mul_add]
  omega

private theorem coefficient_shift_minor_nonzero {μ κ ν : Type*}
    [Fintype μ] [Fintype κ] [LinearOrder κ]
    (shifts : κ → Fin 2 →₀ ℕ)
    (coefficientExponent : μ → Fin 2 →₀ ℕ) (columnExponent : ν → Fin 2 →₀ ℕ)
    (hcoeff : Function.Injective coefficientExponent)
    (B : ℕ) (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (select : μ → κ → ν) (hselect : ∀ t i, columnExponent (select t i) =
      shifts i + coefficientExponent t)
    (x : μ → ℂ) (hx : x ≠ 0) :
    ∃ t, ((coefficientShiftRows shifts coefficientExponent columnExponent x).submatrix
      id (select t)).det ≠ 0 := by
  classical
  let S : Finset μ := Finset.univ.filter (fun t => x t ≠ 0)
  have hS : S.Nonempty := by
    by_contra hne
    apply hx
    funext t
    by_contra ht
    exact hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image S
    (fun i => coefficientShiftWeight B (coefficientExponent i)) hS
  let M := (coefficientShiftRows shifts coefficientExponent columnExponent x).submatrix id (select t)
  have hdiag (i : κ) : M i i = x t := by
    change (∑ j, if shifts i + coefficientExponent j = columnExponent (select t i) then x j else 0) = _
    rw [hselect]
    have hiff (j : μ) :
        shifts i + coefficientExponent j = shifts i + coefficientExponent t ↔ j = t := by
      constructor
      · intro h
        exact hcoeff (add_left_cancel h)
      · rintro rfl
        rfl
    simp [hiff]
  have htri : M.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change (∑ k, if shifts i + coefficientExponent k = columnExponent (select t j) then x k else 0) = 0
    rw [hselect]
    apply Finset.sum_eq_zero
    intro k _
    split_ifs with he
    · by_contra hnonzero
      have hm := hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonzero⟩)
      have hw := congrArg (coefficientShiftWeight B) he
      simp only [coefficient_shift_weight_add] at hw
      have hs := horder hij
      change coefficientShiftWeight B (shifts i) < coefficientShiftWeight B (shifts j) at hs
      omega
    · rfl
  refine ⟨t, htri.det_ne_zero_iff.mpr ?_⟩
  intro i
  change M i i ≠ 0
  rw [hdiag]
  exact (Finset.mem_filter.mp ht).2

/-- A single constant works for all coefficient vectors with sup norm one.
The chosen translated minor can vary with the vector. -/
theorem normalized_shift_minor_uniform_lower_bound {μ κ ν : Type*}
    [finCoeff : Fintype μ] [finShift : Fintype κ] [ordShift : LinearOrder κ]
    (shifts : κ → Fin 2 →₀ ℕ)
    (coefficientExponent : μ → Fin 2 →₀ ℕ) (columnExponent : ν → Fin 2 →₀ ℕ)
    (hcoeff : Function.Injective coefficientExponent)
    (B : ℕ) (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (select : μ → κ → ν) (hselect : ∀ t i, columnExponent (select t i) =
      shifts i + coefficientExponent t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : μ → ℂ, ‖x‖ = 1 → ∃ t,
      C ≤ ‖((coefficientShiftRows shifts coefficientExponent columnExponent x).submatrix
        id (select t)).det‖ := by
  classical
  let minor (x : μ → ℂ) (t : μ) :=
    (coefficientShiftRows shifts coefficientExponent columnExponent x).submatrix id (select t)
  let f (x : μ → ℂ) : ℝ := ∑ t, ‖(minor x t).det‖
  let K := Metric.sphere (0 : μ → ℂ) 1
  have hK (x : μ → ℂ) : x ∈ K ↔ ‖x‖ = 1 := by
    rw [show K = Metric.sphere (0 : μ → ℂ) 1 from rfl, Metric.mem_sphere, dist_zero_right]
  have hcompact : IsCompact K := isCompact_sphere (0 : μ → ℂ) 1
  have hcont : Continuous f := by
    apply continuous_finsetSum _
    intro t _
    apply Continuous.norm
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    change Continuous (fun x : μ → ℂ =>
      ∑ k, if shifts i + coefficientExponent k = columnExponent (select t j) then x k else 0)
    apply continuous_finsetSum _
    intro k _
    by_cases he : shifts i + coefficientExponent k = columnExponent (select t j)
    · simpa only [if_pos he] using (continuous_apply k : Continuous (fun x : μ → ℂ => x k))
    · simpa only [if_neg he] using (continuous_const : Continuous (fun _ : μ → ℂ => (0 : ℂ)))
  have hnz (x : μ → ℂ) (hx : x ∈ K) : x ≠ 0 := by
    intro he
    have hh := (hK x).mp hx
    rw [he, norm_zero] at hh
    exact zero_ne_one hh
  have hex (x : μ → ℂ) (hx : x ∈ K) : ∃ t, (minor x t).det ≠ 0 :=
    coefficient_shift_minor_nonzero shifts coefficientExponent columnExponent hcoeff B horder
      select hselect x (hnz x hx)
  have hpositive (x : μ → ℂ) (hx : x ∈ K) : 0 < f x := by
    obtain ⟨t, ht⟩ := hex x hx
    have hle : ‖(minor x t).det‖ ≤ ∑ j : μ, ‖(minor x j).det‖ :=
      Finset.single_le_sum (f := fun j : μ => ‖(minor x j).det‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ t)
    exact (norm_pos_iff.mpr ht).trans_le hle
  obtain ⟨D, hD, hsmall⟩ := hcompact.exists_forall_le' hcont.continuousOn hpositive
  refine ⟨D / ((Fintype.card μ : ℝ) + 1), by positivity, ?_⟩
  intro x hx
  have hxK := (hK x).mpr hx
  obtain ⟨t₀, _⟩ := hex x hxK
  obtain ⟨t, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset μ)
    (fun t => ‖(minor x t).det‖) ⟨t₀, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  change D / ((Fintype.card μ : ℝ) + 1) ≤ ‖(minor x t).det‖
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card μ : ℝ) + 1)).mpr
  calc
    D ≤ f x := hsmall x hxK
    _ ≤ ∑ _ : μ, ‖(minor x t).det‖ := Finset.sum_le_sum hmax
    _ = (Fintype.card μ : ℝ) * ‖(minor x t).det‖ := by simp [nsmul_eq_mul]
    _ ≤ ‖(minor x t).det‖ * ((Fintype.card μ : ℝ) + 1) := by
      nlinarith [norm_nonneg (minor x t).det]

end
end E365M1
