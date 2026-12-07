import E365Global.UnimodularLattice
import Mathlib.NumberTheory.Modular

/-! An integral basis with both inverse-lattice lengths at most 2/λ.
Use the existing SL₂(ℤ) fundamental domain, with τ = -z + i s². -/
namespace E365Global
open scoped MatrixGroups
open UpperHalfPlane
noncomputable section

private def period (s z : ℝ) (hs : 0 < s) : ℍ :=
  ⟨⟨-z, s^2⟩, by change 0 < s^2; positivity⟩

private theorem length_eq_norm (s z : ℝ) (hs : 0 < s) (p q : ℤ) :
    inverseLength s z p q = ‖(q : ℂ)*(period s z hs : ℂ)+p‖/s := by
  unfold inverseLength
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (norm_nonneg _) hs.le)).1
  rw [Real.sq_sqrt (by positivity)]
  simp only [div_pow, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, period]
  <;> field_simp <;> ring

/-- In particular the infimum in `shortestLength` is the lattice minimum
from the manuscript. Properness here is on every integral pair. -/
theorem shortestLength_attained (s z : ℝ) (hs : 0 < s) :
    ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ shortestLength s z = inverseLength s z p q := by
  let τ := period s z hs
  let W : Set (Fin 2 → ℤ) := {c | c 1 ≠ 0 ∨ c 0 ≠ 0}
  have hW : W.Nonempty := ⟨![0, 1], Or.inl one_ne_zero⟩
  obtain ⟨c, hc, hmin⟩ := Filter.Tendsto.exists_within_forall_le hW
    (ModularGroup.tendsto_normSq_coprime_pair τ)
  refine ⟨c 1, c 0, hc, le_antisymm ?_ ?_⟩
  · apply csInf_le (s := latticeLengths s z)
    · refine ⟨0, ?_⟩
      rintro _ ⟨_, _, _, rfl⟩
      exact Real.sqrt_nonneg _
    · exact ⟨_, _, hc, rfl⟩
  · apply le_csInf (s := latticeLengths s z) ⟨_, c 1, c 0, hc, rfl⟩
    rintro _ ⟨p, q, hn, rfl⟩
    rw [length_eq_norm s z hs, length_eq_norm s z hs]
    apply div_le_div_of_nonneg_right _ hs.le
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simpa only [← Complex.normSq_eq_norm_sq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, τ] using hmin ![q, p] (show ![q, p] ∈ W from hn)

theorem inverseLattice_basis (s z : ℝ) (hs : 0 < s) :
    ∃ p q a b : ℤ, p*b-a*q = 1 ∧
      inverseLength s z p q * shortestLength s z ≤ 2 ∧
      inverseLength s z a b * shortestLength s z ≤ 2 := by
  let τ := period s z hs
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  let w := g • τ
  let D : ℂ := (g 1 0 : ℂ)*(τ : ℂ)+g 1 1
  let N : ℂ := (g 0 0 : ℂ)*(τ : ℂ)+g 0 1
  let B := inverseLength s z (g 1 1) (g 1 0)
  let A := inverseLength s z (g 0 1) (g 0 0)
  have hdet : g 0 0*g 1 1 - g 0 1*g 1 0 = 1 := by simpa only [Matrix.det_fin_two] using g.det_coe
  have hn : g 1 1 ≠ 0 ∨ g 1 0 ≠ 0 := by
    by_contra! he
    simp [he.1, he.2] at hdet
  have hShortest : shortestLength s z ≤ B := by
    apply csInf_le (s := latticeLengths s z)
    · refine ⟨0, ?_⟩
      rintro _ ⟨_, _, _, rfl⟩
      exact Real.sqrt_nonneg _
    · exact ⟨_, _, hn, rfl⟩
  have hD : D ≠ 0 := by
    simpa only [ModularGroup.denom_apply] using (denom_ne_zero g τ)
  have hB : B = ‖D‖/s := length_eq_norm s z hs _ _
  have hA : A = ‖N‖/s := length_eq_norm s z hs _ _
  have hrep : (w : ℂ) = N/D := by
    simpa [w, D, N, Int.cast_ofNat] using UpperHalfPlane.coe_specialLinearGroup_apply g τ
  have him : w.im = s^2/‖D‖^2 := by
    simpa [w, D, show τ.im = s^2 from rfl, ModularGroup.denom_apply,
      Complex.normSq_eq_norm_sq] using
      ModularGroup.im_smul_eq_div_normSq g τ
  have hB₂ : w.im*(B^2) = 1 := by
    rw [him, hB]
    field_simp [norm_ne_zero_iff.mpr hD, hs.ne'] <;> ring
  have hA' : A = ‖(w : ℂ)‖*B := by
    rw [hA, hB, ← (eq_div_iff hD).mp hrep, norm_mul]
    ring
  have hIm := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
  change 3 ≤ 4*w.im^2 at hIm
  have hw : 1/2 ≤ w.im := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1/2+w.im by linarith [w.im_pos])]
  have hwN : ‖(w : ℂ)‖ ≤ 2*w.im := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith [w.im_pos])).1
    have hre : |w.re| ≤ 1/2 := hg.2
    have hresq := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 hre
    rw [sq_abs] at hresq
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change w.re*w.re+w.im*w.im ≤ _
    nlinarith
  have hBnn : 0 ≤ B := Real.sqrt_nonneg _
  have hAnn : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨g 1 1, g 1 0, g 0 1, g 0 0, by linarith only [hdet], ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hw (sq_nonneg B)
    nlinarith only [mul_le_mul_of_nonneg_left hShortest hBnn, h, hB₂]
  · calc
      A*shortestLength s z ≤ A*B := mul_le_mul_of_nonneg_left hShortest hAnn
      _ = ‖(w : ℂ)‖*B^2 := by rw [hA']; ring
      _ ≤ (2*w.im)*B^2 := mul_le_mul_of_nonneg_right hwN (sq_nonneg B)
      _ = 2 := by linarith only [hB₂]

end
end E365Global
