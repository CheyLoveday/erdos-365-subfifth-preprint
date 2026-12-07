import E365M1.UniformReducedChart
import PaperTargets.FactorInventory
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-! The finite subcover in M1.04 is taken on the normalized coefficients
of the actual factor and its positive seed coordinate. -/
namespace E365M1
open Metric Set P0365Subquarter
noncomputable section

abbrev ShapeIndex (r q : ℕ) := Fin (r+1) × Fin (q+1)
abbrev TiltParameters (r q : ℕ) := (ShapeIndex r q → ℂ) × ℝ

def shapeExponent {r q : ℕ} (k : ShapeIndex r q) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k.1.val + Finsupp.single 1 k.2.val

/-- At S = R² s and T = R³ t, these are the actual rescaled coefficients. -/
def scaledShapeCoefficients (r q : ℕ) (F : SourcePolynomial) (R : ℝ)
    (k : ShapeIndex r q) : ℂ :=
  (F.coeff (shapeExponent k) : ℂ) * (R : ℂ)^(2*k.1.val+3*k.2.val)

def sourceTiltParameter (r q : ℕ) (F : SourcePolynomial) (R y : ℝ) : TiltParameters r q :=
  let c := scaledShapeCoefficients r q F R
  ((‖c‖⁻¹ : ℝ) • c, y)

def tiltParameterSet (r q : ℕ) (lo hi : ℝ) : Set (TiltParameters r q) :=
  (sphere (0 : ShapeIndex r q → ℂ) 1) ×ˢ Icc lo hi

/-- Every nonzero integral factor supported in the selected rectangle
gives a point of this fixed compact parameter set, uniformly in the scale. -/
theorem normalized_source_parameter_mem (r q : ℕ) (F : SourcePolynomial) (R y lo hi : ℝ)
    (hF : F ≠ 0) (hshape : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) (hR : 0 < R)
    (hy : y ∈ Icc lo hi) : sourceTiltParameter r q F R y ∈ tiltParameterSet r q lo hi := by
  classical
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hF
  obtain ⟨her, heq⟩ := hshape e he
  let k : ShapeIndex r q := (⟨e 0, Nat.lt_succ_of_le her⟩, ⟨e 1, Nat.lt_succ_of_le heq⟩)
  have hek : shapeExponent k = e := by
    ext j
    fin_cases j <;> simp [k,shapeExponent]
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hn : scaledShapeCoefficients r q F R ≠ 0 := by
    intro h
    have hzero := congrFun h k
    change (F.coeff (shapeExponent k) : ℂ) * (R : ℂ)^_ = 0 at hzero
    rw [hek] at hzero
    exact (mul_ne_zero (by exact_mod_cast (MvPolynomial.mem_support_iff.mp he)) (pow_ne_zero _ hR')) hzero
  refine ⟨?_,hy⟩
  change dist ((‖scaledShapeCoefficients r q F R‖⁻¹ : ℝ) • scaledShapeCoefficients r q F R) 0 = 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

/-- After assigning a positive local chart radius and a Cauchy bound at
each seed, one finite list covers every parameter. Its smaller common
radius works in both complex variables, with a single upper bound. -/
theorem uniform_tilt_parameter_cover (r q : ℕ) (lo hi : ℝ)
    (radius bound : tiltParameterSet r q lo hi → ℝ) (hpos : ∀ c, 0 < radius c) :
    ∃ (centers : Finset (tiltParameterSet r q lo hi)) (δ B : ℝ), 0 < δ ∧ 1 ≤ B ∧
      (∀ c ∈ centers, 2*δ ≤ radius c ∧ bound c ≤ B) ∧
      ∀ p ∈ tiltParameterSet r q lo hi, ∃ c ∈ centers, dist p c.val < radius c / 2 := by
  classical
  let K := tiltParameterSet r q lo hi
  have hK : IsCompact K := (isCompact_sphere _ _).prod isCompact_Icc
  let U (c : K) : Set (TiltParameters r q) := ball c.val (radius c / 2)
  have cover : K ⊆ ⋃ c : K, U c := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩, mem_ball_self (half_pos (hpos _))⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) cover
  let lower := insert 1 (s.image (fun c => radius c / 2))
  let upper := insert 1 (s.image bound)
  have hlow : lower.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hupp : upper.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s, lower.min' hlow, upper.max' hupp, ?_, upper.le_max' 1 (Finset.mem_insert_self _ _), ?_, ?_⟩
  · have hm := lower.min'_mem hlow
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]; norm_num
    · obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h
      rw [← hc]
      exact half_pos (hpos c)
  · intro c hc
    have hd := lower.min'_le (radius c / 2) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))
    exact ⟨by linarith, upper.le_max' (bound c) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))⟩
  · intro p hp
    obtain ⟨c,h⟩ := mem_iUnion.mp (hs hp)
    obtain ⟨hc,hp'⟩ := mem_iUnion.mp h
    exact ⟨c,hc,hp'⟩

end
end E365M1
