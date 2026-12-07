import E365Global.OriginalComparison
import E365Global.ShortestVectorTail
import E365M1.SourceWidth

/-! Bound the two evaluation coordinates at the same original grid index.
The bound applies also when the real chart uses the inverse ratios. -/
namespace E365Global

open P0365Subquarter E365M1
noncomputable section

/-- Switch the real chart's ordered coordinates when the box is reversed. -/
def orient {α : Type*} (reverse : Bool) (direct swapped : α) : α :=
  if reverse then swapped else direct

private theorem chart_coordinates (b d u v : ℕ) (R Δ y X : ℝ)
    (hR : 0 < R) (hΔ : 0 < Δ) (hX : 0 < X) :
    let S := ((b : ℝ)/d)/R^2
    let T := ((v : ℝ)/u)/R^3
    let xy := sourceChart (sourcePoint b d u v) R Δ y (R^3*X⁻¹)
    xy 0 = (Real.sqrt S-y)/Δ ∧ xy 1 = (T-(Real.sqrt S)^3)*X := by
  intro S T xy
  have hs : 0 ≤ (b : ℝ)/d := by positivity
  have hS : Real.sqrt S = Real.sqrt ((b : ℝ)/d)/R := by
    dsimp [S]
    rw [Real.sqrt_div hs, Real.sqrt_sq hR.le]
  dsimp only [xy, sourceChart]
  have hb : ((sourcePoint b d u v 0 : ℚ) : ℝ) = (b : ℝ)/d := by simp [sourcePoint]
  have hv : ((sourcePoint b d u v 1 : ℚ) : ℝ) = (v : ℝ)/u := by simp [sourcePoint]
  constructor
  · simp only [Matrix.cons_val_zero, hb, hS]
    field_simp <;> ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hv, hb, hS, T]
    field_simp <;> ring

private theorem grid_seed_square_bounds (M j : ℕ) (hM : 0 < M)
    (hj : j ∈ Finset.range (3*M+1)) : 1/2 ≤ gridLeft M j ∧ gridLeft M j ≤ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hJ : (j : ℝ) ≤ 3*(M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  change _ ≤ 1/2+(j : ℝ)/(2*M) ∧ 1/2+(j : ℝ)/(2*M) ≤ _
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2*M)).mpr
    (show (j : ℝ) ≤ (3/2)*(2*M) by linarith)
  linarith

private theorem root_sub_le_on_grid (M j : ℕ) (hM : 0 < M)
    (hj : j ∈ Finset.range (3*M+1)) (S : ℝ) (hl : gridLeft M j ≤ S) (hu : S ≤ gridRight M j) :
    let y := Real.sqrt (gridLeft M j)
    let t := Real.sqrt S
    1/2 ≤ y ∧ y ≤ 2 ∧ y ≤ t ∧ t-y ≤ 2/(M : ℝ) := by
  intro y t
  obtain ⟨hlo,hhi⟩ := grid_seed_square_bounds M j hM hj
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hy2 : y^2 = gridLeft M j := Real.sq_sqrt (by linarith)
  have ht2 : t^2 = S := Real.sq_sqrt (by linarith)
  have hy₁ : 1/2 ≤ y := (sq_le_sq₀ (by norm_num) hy0).1 (by rw [hy2]; linarith)
  have hy₂ : y ≤ 2 := (sq_le_sq₀ hy0 (by norm_num)).1 (by rw [hy2]; linarith)
  have hyt : y ≤ t := Real.sqrt_le_sqrt hl
  refine ⟨hy₁,hy₂,hyt,?_⟩
  have hprod := mul_nonneg (sub_nonneg.mpr hyt) (show 0 ≤ t+y-1 by linarith)
  change S ≤ gridLeft M j*(1+1/(M : ℝ)) at hu
  rw [mul_add, mul_one, mul_one_div] at hu
  have hbound := div_le_div_of_nonneg_right hhi hM'.le
  nlinarith only [hprod,hu,hbound,hy2,ht2]

/-- The chart bound on an actual original interval in a genuine box, keeping
the seed index fixed in both orientations. -/
theorem original_grid_chart_bounds (X B E R Δ : ℝ) (M j n b d u v : ℕ)
    (hX : 0 < X) (hB : 0 < B) (hE : 0 < E) (hR : 0 < R) (hR2 : R^2 = B/E)
    (hΔ : 0 < Δ) (hM : 0 < M) (hmesh : 1 ≤ (M : ℝ)*Δ)
    (hj : j ∈ Finset.range (3*M+1)) (hs : PairSource n b d u v)
    (hbox : actualRealBox X B E n b d)
    (hI : actualDirectInterval ((B/E)*gridLeft M j) M b d) (reverse : Bool) :
    let R' := orient reverse R R⁻¹
    let y := angularSeed M j reverse
    let xy := sourceChart
      (sourcePoint (orient reverse b d) (orient reverse d b)
        (orient reverse u v) (orient reverse v u)) R' Δ y (R'^3*X⁻¹)
    |y| ≤ 2 ∧ |xy 0| ≤ 8 ∧ |xy 1| ≤ 64 := by
  let S := ((b : ℝ)/d)/R^2
  let y := Real.sqrt (gridLeft M j)
  let t := Real.sqrt S
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : 0 < (b : ℝ) := by exact_mod_cast hs.1
  have hd : 0 < (d : ℝ) := by exact_mod_cast hs.2.1
  have hl : gridLeft M j ≤ S := by
    apply (le_div_iff₀ (pow_pos hR 2)).mpr
    simpa only [hR2,mul_comm] using hI.1
  have hhi : S ≤ gridRight M j := by
    apply (div_le_iff₀ (pow_pos hR 2)).mpr
    simpa only [gridRight,hR2,mul_assoc,mul_comm,mul_left_comm] using hI.2
  obtain ⟨hy₁,hy₂,hyt,hty⟩ := root_sub_le_on_grid M j hM hj S hl hhi
  have h2Δ : 2/(M : ℝ) ≤ 2*Δ := by
    apply (div_le_iff₀ hM').2
    nlinarith only [hmesh]
  have hy : 0 < y := by linarith
  have ht : 0 < t := hy.trans_le hyt
  cases reverse with
  | false =>
    intro R' y' xy
    change |y| ≤ 2 ∧ |xy 0| ≤ 8 ∧ |xy 1| ≤ 64
    obtain ⟨hc0,hc1⟩ := chart_coordinates b d u v R Δ y X hR hΔ hX
    have hnormal' := source_normal_width n b d u v 1 (Or.inl ⟨rfl,hs⟩)
      hX hbox.1 hB hE hR hR2 hbox.2.2.1 hbox.2.2.2.1 hbox.2.2.2.2.1 hbox.2.2.2.2.2
    rw [show xy 0 = (t-y)/Δ from hc0, show xy 1 = _ from hc1]
    refine ⟨by rwa [abs_of_pos hy], ?_, ?_⟩
    · rw [abs_div, abs_of_pos hΔ, abs_of_nonneg (sub_nonneg.mpr hyt)]
      exact (div_le_iff₀ hΔ).2 (by linarith only [hty.trans h2Δ,hΔ])
    · rw [abs_mul, abs_of_pos hX]
      exact (le_div_iff₀ hX).mp hnormal'
  | true =>
    intro R' y' xy
    have hR' : 0 < R⁻¹ := inv_pos.mpr hR
    have hR2' : (R⁻¹)^2 = E/B := by rw [inv_pow,hR2]; simp
    obtain ⟨hc0,hc1⟩ := chart_coordinates d b v u R⁻¹ Δ (1/y) X hR' hΔ hX
    have hnormal' := source_normal_width n d b v u (-1) (Or.inr ⟨rfl,hs⟩)
      hX hbox.1 hE hB hR' hR2' hbox.2.2.2.2.1 hbox.2.2.2.2.2 hbox.2.2.1 hbox.2.2.2.1
    have ht2 : t^2 = S := Real.sq_sqrt (by dsimp [S]; positivity)
    have hsqrt : Real.sqrt (((d : ℝ)/b)/(R⁻¹)^2) = 1/t := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
      rw [Real.sq_sqrt (by positivity), div_pow, one_pow, ht2]
      dsimp [S]
      field_simp
    have hdy : |1/t-1/y| ≤ 8*Δ := by
      have hinv : 1/t ≤ 1/y := one_div_le_one_div_of_le hy hyt
      rw [abs_of_nonpos (sub_nonpos.mpr hinv), neg_sub,
        show 1/y-1/t = (t-y)/(t*y) by field_simp <;> ring]
      apply (div_le_iff₀ (mul_pos ht hy)).2
      have htyquarter : 1/4 ≤ t*y := by
        convert mul_le_mul (show 1/2 ≤ t from hy₁.trans hyt) hy₁
          (by norm_num : (0 : ℝ) ≤ 1/2) ht.le using 1 <;> norm_num
      have hδ := mul_le_mul_of_nonneg_left htyquarter (show 0 ≤ 8*Δ by positivity)
      nlinarith only [hty.trans h2Δ,hδ]
    change |1/y| ≤ 2 ∧ |xy 0| ≤ 8 ∧ |xy 1| ≤ 64
    rw [show xy 0 = (1/t-1/y)/Δ from hc0.trans (by rw [hsqrt]),
      show xy 1 = _ from hc1]
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]
      exact (div_le_iff₀ hy).2 (by linarith only [hy₁])
    · rw [abs_div, abs_of_pos hΔ]
      exact (div_le_iff₀ hΔ).2 hdy
    · rw [abs_mul, abs_of_pos hX]
      exact (le_div_iff₀ hX).mp hnormal'

/-- All columns of the evaluation matrix admit a common norm bound. -/
theorem chart_row_entry_bound {ι : Type*} (a c : ℕ) (b d u v : ι → ℕ) (R Δ y h : ℝ)
    (hb : ∀ i, |sourceChart (sourcePoint (b i) (d i) (u i) (v i)) R Δ y h 0| ≤ 8)
    (hd : ∀ i, |sourceChart (sourcePoint (b i) (d i) (u i) (v i)) R Δ y h 1| ≤ 64) :
    ∀ i e, ‖chartRows a c b d u v R Δ y h i e‖ ≤ (8 : ℝ)^a * 64^c := by
  intro i e
  simp only [chartRows, Matrix.of_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_pow]
  apply mul_le_mul
  · exact (pow_le_pow_left₀ (abs_nonneg _) (hb i) _).trans
      (pow_le_pow_right₀ (by norm_num) e.2.isLt.le)
  · exact (pow_le_pow_left₀ (abs_nonneg _) (hd i) _).trans
      (pow_le_pow_right₀ (by norm_num) e.1.isLt.le)
  · positivity
  · positivity

end
end E365Global
