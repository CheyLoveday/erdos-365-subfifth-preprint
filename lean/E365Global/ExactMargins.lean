import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

namespace E365Global

def shapes : List (ℕ × ℕ) := [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3), (5, 2), (5, 3)]

def rectangle (r q : ℕ) : ℕ × ℕ :=
  if r = 2 ∧ q = 2 then (2048, 1024) else (1536, 1024)

def shifts (r q : ℕ) : ℕ :=
  let (a, c) := rectangle r q
  (a + 1 - r) * (c + 1 - q)

def rank (r q : ℕ) : ℕ :=
  let (a, c) := rectangle r q
  (a + 1) * (c + 1) - shifts r q

def moment (r q : ℕ) : ℚ :=
  let h := rank r q
  (2 * ((2 * r + 3 * q) * shifts r q) : ℚ) / (↑h * (↑h - 1))

theorem all_moments_integrable :
    ∀ p ∈ shapes, 0 < moment p.1 p.2 ∧ moment p.1 p.2 < 2 := by
  intro p hp
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [moment, rank, shifts, rectangle]

theorem combined_exponent_margin :
    (1993 / 10000 : ℚ) < 792193 / 3973536 ∧
      (792193 / 3973536 : ℚ) < 997 / 5000 ∧ (997 / 5000 : ℚ) < 1 / 5 := by
  norm_num

end E365Global
