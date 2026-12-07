import E365Global.ExactMargins
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace E365Global

noncomputable section

def mesh (ψ : ℝ) : ℝ := (9 / 8) * ψ * (1 - 3 * ψ / 2)

def rankPairs (r q : ℕ) : ℝ := (rank r q : ℝ) * ((rank r q : ℝ) - 1) / 2

def ambientNumerator (r q : ℕ) (ψ root : ℝ) : ℝ :=
  let a : ℝ := (rectangle r q).1
  let c : ℝ := (rectangle r q).2
  let h : ℝ := rank r q
  h * (a * ψ + c * (1 - 3 * ψ / 2)) / 2 - h * (root - 1 - mesh ψ) +
    (2 * r + 3 * q : ℝ) * mesh ψ * shifts r q / 2

/-- The exponent envelope from (4) using the triangular lower bound on W. -/
def ambientBudget (r q : ℕ) (ψ : ℝ) : ℝ :=
  mesh ψ + max 0
    (ambientNumerator r q ψ (Real.sqrt (2 * mesh ψ * shifts r q)) / rankPairs r q)

theorem mesh_bounds (ψ : ℝ) (hlo : 51 / 200 ≤ ψ) (hhi : ψ ≤ 463 / 1000) :
    79 / 500 ≤ mesh ψ ∧ mesh ψ ≤ 3 / 16 := by
  constructor
  · have h := mul_nonneg (show 0 ≤ ψ - (2 / 3 - 463 / 1000) by linarith)
      (show 0 ≤ 463 / 1000 - ψ by linarith)
    dsimp [mesh]
    nlinarith only [h]
  · dsimp [mesh]
    nlinarith only [sq_nonneg (ψ - 1 / 3)]

private theorem affine_root_lower (k μ A B : ℝ) (hk : 0 ≤ k)
    (hlo : 79 / 500 ≤ μ) (hhi : μ ≤ 3 / 16)
    (hA : A ^ 2 ≤ 2 * k * (3 / 16))
    (hB : (A - B * (3 / 16 - 79 / 500)) ^ 2 ≤ 2 * k * (79 / 500)) :
    A - B * (3 / 16 - μ) ≤ Real.sqrt (2 * μ * k) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hB)
  have h₂ := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hA)
  have h₃ : 0 ≤ (3 / 16 - 79 / 500 : ℝ) * B ^ 2 *
      (μ - 79 / 500) * (3 / 16 - μ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B))
      (sub_nonneg.mpr hlo)) (sub_nonneg.mpr hhi)
  have hpoly : 0 ≤ 2 * μ * k - (A - B * (3 / 16 - μ)) ^ 2 := by
    linear_combination (2000 / 59) * (h₁ + h₂ + h₃)
  have hμ : 0 ≤ μ := by linarith only [hlo]
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * μ * k)
  by_contra! hbad
  have hprod := mul_pos (sub_pos.mpr hbad)
    (show 0 < A - B * (3 / 16 - μ) + Real.sqrt (2 * μ * k) by
      linarith only [hbad, Real.sqrt_nonneg (2 * μ * k)])
  nlinarith only [hpoly, hsq, hprod]

private theorem budget_from_quadratic {r q : ℕ} (ψ A B : ℝ)
    (hlo : 79 / 500 ≤ mesh ψ) (hhi : mesh ψ ≤ 3 / 16)
    (hrank : 1 < (rank r q : ℝ))
    (hA : A ^ 2 ≤ 2 * (shifts r q : ℝ) * (3 / 16))
    (hB : (A - B * (3 / 16 - 79 / 500)) ^ 2 ≤ 2 * (shifts r q : ℝ) * (79 / 500))
    (hbudget : ambientNumerator r q ψ (A - B * (3 / 16 - mesh ψ)) <
      rankPairs r q * (1993 / 10000 - mesh ψ)) :
    ambientBudget r q ψ < 1993 / 10000 := by
  have hroot := affine_root_lower (shifts r q) (mesh ψ) A B (by positivity) hlo hhi hA hB
  have hcompare := mul_nonneg (show (0 : ℝ) ≤ rank r q by positivity)
    (sub_nonneg.mpr hroot)
  have hcompare' : ambientNumerator r q ψ (Real.sqrt (2 * mesh ψ * shifts r q)) ≤
      ambientNumerator r q ψ (A - B * (3 / 16 - mesh ψ)) := by
    dsimp [ambientNumerator]
    nlinarith only [hcompare]
  have hpairs : 0 < rankPairs r q := by
    have ha : (0 : ℝ) < rank r q := by linarith only [hrank]
    have hb : (0 : ℝ) < (rank r q : ℝ) - 1 := by linarith only [hrank]
    unfold rankPairs
    positivity
  have hm : mesh ψ < 1993 / 10000 := by linarith only [hhi]
  have hquotient : ambientNumerator r q ψ (Real.sqrt (2 * mesh ψ * shifts r q)) /
      rankPairs r q < 1993 / 10000 - mesh ψ := by
    apply (div_lt_iff₀ hpairs).2
    simpa only [mul_comm (rankPairs r q)] using lt_of_le_of_lt hcompare' hbudget
  unfold ambientBudget
  have hn := max_lt (show 0 < 1993 / 10000 - mesh ψ by linarith only [hm]) hquotient
  linarith only [hn]

/-- Uniform numerical bound for every residual shape, on the closed full profile. -/
theorem all_ambient_budgets (ψ : ℝ) (hlo : 51 / 200 ≤ ψ) (hhi : ψ ≤ 463 / 1000) :
    ∀ p ∈ shapes, ambientBudget p.1 p.2 ψ < 1993 / 10000 := by
  obtain ⟨hmlo, hmhi⟩ := mesh_bounds ψ hlo hhi
  intro p hp
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply budget_from_quadratic ψ (22154 / 25) 2465 hmlo hmhi <;>
      norm_num [ambientNumerator, rankPairs, mesh, rank, shifts, rectangle]
    nlinarith only [sq_nonneg (ψ - 46802959 / 127825965)]
  · apply budget_from_quadratic ψ (766999 / 1000) 2133 hmlo hmhi <;>
      norm_num [ambientNumerator, rankPairs, mesh, rank, shifts, rectangle]
    nlinarith only [sq_nonneg (ψ - 1 / 3)]
  · apply budget_from_quadratic ψ (191781 / 250) 2134 hmlo hmhi <;>
      norm_num [ambientNumerator, rankPairs, mesh, rank, shifts, rectangle]
    nlinarith only [sq_nonneg (ψ - 1 / 3)]
  · apply budget_from_quadratic ψ (766749 / 1000) 2133 hmlo hmhi <;>
      norm_num [ambientNumerator, rankPairs, mesh, rank, shifts, rectangle]
    nlinarith only [sq_nonneg (ψ - 1 / 3)]
  · apply budget_from_quadratic ψ (383437 / 500) 2133 hmlo hmhi <;>
      norm_num [ambientNumerator, rankPairs, mesh, rank, shifts, rectangle]
    nlinarith only [sq_nonneg (ψ - 1 / 3)]
  · apply budget_from_quadratic ψ (1533 / 2) 2132 hmlo hmhi <;>
      norm_num [ambientNumerator, rankPairs, mesh, rank, shifts, rectangle]
    nlinarith only [sq_nonneg (ψ - 1 / 3)]
  · apply budget_from_quadratic ψ (95828 / 125) 2132 hmlo hmhi <;>
      norm_num [ambientNumerator, rankPairs, mesh, rank, shifts, rectangle]
    nlinarith only [sq_nonneg (ψ - 1 / 3)]
  · apply budget_from_quadratic ψ (766249 / 1000) 2131 hmlo hmhi <;>
      norm_num [ambientNumerator, rankPairs, mesh, rank, shifts, rectangle]
    nlinarith only [sq_nonneg (ψ - 1 / 3)]

private theorem least_weight_cap (m : ℝ) (hm : 0 ≤ m) (u v l i j : ℕ)
    (hl : l ≤ (u+1)*(v+1))
    (h : ∀ S : Finset (ℕ × ℕ), (∀ z ∈ S, (z.1 : ℝ)*m+z.2 < (i : ℝ)*m+j) → S.card < l) :
    (i : ℝ)*m+j ≤ (u : ℝ)*m+v := by
  let S := (Finset.range (u+1)).product (Finset.range (v+1))
  have hS : S.card = (u+1)*(v+1) := by simp [S]
  by_contra! hw
  have hcard := h S (by
    intro z hz
    have hz' : z.1 ∈ Finset.range (u+1) ∧ z.2 ∈ Finset.range (v+1) :=
      Finset.mem_product.mp hz
    obtain ⟨hu,hv⟩ := hz'
    have hu' : (z.1 : ℝ) ≤ u := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    have hv' : (z.2 : ℝ) ≤ v := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hv)
    exact (add_le_add (mul_le_mul_of_nonneg_right hu' hm) hv').trans_lt hw)
  omega

/-- A single finite coefficient rectangle contains every translated mode
of each least-weight shift, including ties at the last selected weight.
Its axes are tangent first and normal second. -/
theorem least_shift_rectangle (ψ : ℝ) (hlo : 51/200 ≤ ψ) (hhi : ψ ≤ 463/1000)
    (r q : ℕ) (hp : (r,q) ∈ shapes) (i j : ℕ)
    (hleast : ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, (z.1 : ℝ)*mesh ψ+z.2 < (i : ℝ)*mesh ψ+j) → T.card < shifts r q) :
    i+(2*r+3*q) < 7349 ∧ j+q < 1282 ∧
    2*(rectangle r q).1+3*(rectangle r q).2 < 7349 ∧ (rectangle r q).2 < 1282 := by
  have hs : shifts r q ≤ 4096*512 ∧ 2*r+3*q ≤ 19 ∧ q ≤ 3 ∧
      2*(rectangle r q).1+3*(rectangle r q).2 < 7349 ∧ (rectangle r q).2 < 1282 := by
    simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h <;> cases h <;> norm_num [shifts, rectangle]
  obtain ⟨hmlo, hmhi⟩ := mesh_bounds ψ hlo hhi
  have hm : 0 ≤ mesh ψ := by linarith
  have hw := least_weight_cap (mesh ψ) hm 4095 511 (shifts r q) i j hs.1 hleast
  norm_num only [Nat.cast_ofNat] at hw
  have hi : i < 7330 := by
    by_contra! hi
    have hmul := mul_le_mul_of_nonneg_right (show (7330 : ℝ) ≤ i by exact_mod_cast hi) hm
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hj : j < 1279 := by
    by_contra! hj
    have hj' : (1279 : ℝ) ≤ j := by exact_mod_cast hj
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hm]
  exact ⟨by omega, by omega, hs.2.2.2⟩

#print axioms least_shift_rectangle

end

end E365Global
