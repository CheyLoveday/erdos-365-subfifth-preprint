import E365M1.CompactTiltParameters
import E365M1.ShiftMinors
import Mathlib.Topology.Instances.Matrix

/-! A uniform lower bound for translated maximal minors of the rectangular
shift matrix, measured at the sup norm of its coefficient vector. -/
namespace E365M1
open Metric MvPolynomial Set
open scoped BigOperators
noncomputable section

def polynomialOfShape {r q : ℕ} (v : ShapeIndex r q → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ t, monomial (shapeExponent t) (v t)

private theorem shape_exp_injective {r q : ℕ} : Function.Injective (@shapeExponent r q) := by
  intro a b h
  have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
  exact Prod.ext (Fin.ext (by simpa [shapeExponent] using h0))
    (Fin.ext (by simpa [shapeExponent] using h1))

private theorem coeff_of_shape {r q : ℕ} (v : ShapeIndex r q → ℂ) (t : ShapeIndex r q) :
    (polynomialOfShape v).coeff (shapeExponent t) = v t := by
  classical
  simp [polynomialOfShape, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    shape_exp_injective.eq_iff]

private theorem support_from_shape {r q : ℕ} (v : ShapeIndex r q → ℂ) (e : Fin 2 →₀ ℕ)
    (he : e ∈ (polynomialOfShape v).support) : ∃ t : ShapeIndex r q, shapeExponent t = e := by
  by_contra! hn
  exact (MvPolynomial.mem_support_iff.mp he) (by simp [polynomialOfShape, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, hn])

def shiftExterior {r q l : ℕ} (s : Fin l → Fin 2 →₀ ℕ) (v : ShapeIndex r q → ℂ)
    (t : ShapeIndex r q) : ℂ :=
  (shiftMinor (polynomialOfShape v) s (shapeExponent t)).det

private theorem continuous_shift_exterior {r q l : ℕ} (s : Fin l → Fin 2 →₀ ℕ) :
    Continuous (shiftExterior (r := r) (q := q) s) := by
  classical
  have hc (e : Fin 2 →₀ ℕ) :
      Continuous (fun v : ShapeIndex r q → ℂ => (polynomialOfShape v).coeff e) := by
    simp only [polynomialOfShape, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    apply continuous_finsetSum
    intro t _
    split_ifs
    · exact continuous_apply t
    · exact continuous_const
  apply continuous_pi
  intro t
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [shiftMinor, MvPolynomial.coeff_monomial_mul', one_mul]
  split_ifs
  · exact hc _
  · exact continuous_const

private theorem shift_exterior_nonzero {r q l : ℕ} (s : Fin l → Fin 2 →₀ ℕ) (B : ℕ)
    (hs : StrictMono (fun i => s i 0 + B*s i 1)) (v : ShapeIndex r q → ℂ) (hv : v ≠ 0) :
    shiftExterior s v ≠ 0 := by
  classical
  let F := polynomialOfShape v
  have hF : F ≠ 0 := by
    intro hz
    apply hv
    funext t
    rw [← coeff_of_shape v t]
    change F.coeff _ = 0
    simp [hz]
  let w (e : Fin 2 →₀ ℕ) := e 0 + B*e 1
  have wadd (e f : Fin 2 →₀ ℕ) : w (e+f) = w e + w f := by
    simp only [w, Finsupp.add_apply, Nat.mul_add]; omega
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image F.support w (MvPolynomial.support_nonempty.mpr hF)
  obtain ⟨t,ht⟩ := support_from_shape v e he
  let M := shiftMinor F s e
  have htri : M.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change (monomial (s i) 1 * F).coeff (s j + e) = 0
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hh
    · rw [one_mul]
      by_contra hn
      have hle := hmax _ (MvPolynomial.mem_support_iff.mpr hn)
      have heq := congrArg w (tsub_add_cancel_of_le hh)
      simp only [wadd] at heq
      have hlt : w (s i) < w (s j) := hs hij
      omega
    · rfl
  have hdet : M.det ≠ 0 := htri.det_ne_zero_iff.mpr (fun i => by
    change (monomial (s i) 1 * F).coeff (s i + e) ≠ 0
    simpa only [MvPolynomial.coeff_monomial_mul, one_mul] using MvPolynomial.mem_support_iff.mp he)
  intro hz
  have h := congrFun hz t
  change (shiftMinor F s (shapeExponent t)).det = 0 at h
  rw [ht] at h
  exact hdet h

private theorem shift_exterior_smul {r q l : ℕ} (s : Fin l → Fin 2 →₀ ℕ)
    (v : ShapeIndex r q → ℂ) (z : ℂ) : shiftExterior s (z • v) = z^l • shiftExterior s v := by
  classical
  have hc (e : Fin 2 →₀ ℕ) : (polynomialOfShape (z • v)).coeff e = z*(polynomialOfShape v).coeff e := by
    simp only [polynomialOfShape, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp
  funext t
  have hm : shiftMinor (polynomialOfShape (z • v)) s (shapeExponent t) =
      z • shiftMinor (polynomialOfShape v) s (shapeExponent t) := by
    ext i j
    simp only [shiftMinor, MvPolynomial.coeff_monomial_mul', Matrix.smul_apply, smul_eq_mul, one_mul]
    split_ifs <;> simp [hc]
  change (shiftMinor _ _ _).det = z^l * _
  rw [hm, Matrix.det_smul, Fintype.card_fin]
  rfl

/-- With the same ordered shifts as the integral minors, some translated
minor has size uniformly comparable from below to the coefficient height
raised to the number of shifts. The constant is independent of the factor. -/
theorem uniform_shift_exterior_lower (r q l : ℕ) (s : Fin l → Fin 2 →₀ ℕ) (B : ℕ)
    (hs : StrictMono (fun i => s i 0 + B*s i 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ShapeIndex r q → ℂ, v ≠ 0 →
      δ * ‖v‖^l ≤ ‖shiftExterior s v‖ := by
  classical
  let K := sphere (0 : ShapeIndex r q → ℂ) 1
  by_cases hne : K.Nonempty
  · obtain ⟨c,hc,hmin⟩ := (isCompact_sphere (0 : ShapeIndex r q → ℂ) 1).exists_isMinOn hne
        (continuous_shift_exterior (r := r) (q := q) s).norm.continuousOn
    have hcn : c ≠ 0 := by
      intro hz
      change dist c 0 = 1 at hc
      simp [hz] at hc
    refine ⟨‖shiftExterior s c‖, norm_pos_iff.mpr (shift_exterior_nonzero s B hs c hcn), ?_⟩
    intro v hv
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let z : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
    have hz : ‖z‖ = ‖v‖⁻¹ := by simp [z, abs_of_pos (inv_pos.mpr hvn)]
    have hmem : z • v ∈ K := by
      change dist (z • v) 0 = 1
      rw [dist_zero_right, norm_smul, hz, inv_mul_cancel₀ hvn.ne']
    have hlow := hmin hmem
    change ‖shiftExterior s c‖ ≤ ‖shiftExterior s (z • v)‖ at hlow
    rw [shift_exterior_smul, norm_smul, norm_pow, hz, inv_pow] at hlow
    calc
      _ ≤ ( (‖v‖^l)⁻¹ * ‖shiftExterior s v‖) * ‖v‖^l :=
        mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = _ := by field_simp [hvn.ne']
  · refine ⟨1, zero_lt_one, ?_⟩
    intro v hv
    exfalso
    apply hne
    refine ⟨(‖v‖⁻¹ : ℝ) • v, ?_⟩
    change dist ((‖v‖⁻¹ : ℝ) • v) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

end
end E365M1
