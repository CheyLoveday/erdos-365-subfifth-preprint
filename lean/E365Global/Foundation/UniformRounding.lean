import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite integer count can absorb an arbitrarily small positive error.
This is the final arithmetic step in Stewart's coefficient-uniform consequence.
The input inequalities must still be proved by the preceding theory.
-/

namespace StewartFoundation

/-- A family of reciprocal error bounds yields an exact natural-number bound. -/
theorem nat_le_of_forall_pos_div_bound {N B : ℕ} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ ε : ℝ, 0 < ε → (N : ℝ) ≤ B + B / (c * ε)) : N ≤ B := by
  -- Choose the error parameter so its denominator is B + 1.
  have hε : 0 < ((B : ℝ) + 1) / c := div_pos (by positivity) hc
  have h := hbound (((B : ℝ) + 1) / c) hε
  have hden : c * (((B : ℝ) + 1) / c) = (B : ℝ) + 1 := by
    field_simp
  rw [hden] at h
  -- The remaining error is strictly below one.
  have herr : (B : ℝ) / ((B : ℝ) + 1) < 1 := by
    apply (div_lt_one (by positivity)).2
    linarith
  have hlt : (N : ℝ) < (B : ℝ) + 1 := by linarith
  -- A natural number below B + 1 is at most B.
  have hn : N < B + 1 := by exact_mod_cast hlt
  omega

/-- The epsilon factor in Stewart's bound can be removed after finiteness is known. -/
theorem nat_le_of_stewart_epsilon_bounds {N B r : ℕ} (hr : 0 < r)
    (hbound : ∀ ε : ℝ, 0 < ε →
      (N : ℝ) ≤ B * (1 + 1 / (8 * ε * r))) : N ≤ B := by
  -- Rewrite the source-shaped factor as an additive reciprocal error.
  apply nat_le_of_forall_pos_div_bound (c := 8 * (r : ℝ)) (by positivity)
  intro ε hε
  have h := hbound ε hε
  convert h using 1
  ring

end StewartFoundation
