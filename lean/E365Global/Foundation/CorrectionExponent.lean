import Mathlib.Data.List.Range

namespace StewartFoundation

/-- Stewart's correction exponent, using natural division for the rational floors. -/
def correctionExponent (r k ell : ℕ) : ℕ :=
  (List.range (r - 1)).foldl
    (fun z j => min z ((ell + j * (j + 1) * k) / ((j + 1) * (j + 2))))
    ((r - 1) * k / r)

private theorem fold_min_le (xs : List ℕ) (f : ℕ → ℕ) (a : ℕ) :
    xs.foldl (fun z j => min z (f j)) a ≤ a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons j xs ih => exact (ih _).trans (min_le_left _ _)

private theorem fold_min_le_member (xs : List ℕ) (f : ℕ → ℕ) (a j : ℕ)
    (hj : j ∈ xs) : xs.foldl (fun z i => min z (f i)) a ≤ f j := by
  induction xs generalizing a with
  | nil => simp at hj
  | cons i xs ih =>
    rcases List.mem_cons.mp hj with h | h
    · subst i
      exact (fold_min_le xs f _).trans (min_le_right _ _)
    · exact ih _ h

/-- The initial term is an upper bound for the finite minimum. -/
theorem correctionExponent_le_base (r k ell : ℕ) :
    correctionExponent r k ell ≤ (r - 1) * k / r :=
  fold_min_le _ _ _

/-- Each listed term is also an upper bound for the finite minimum. -/
theorem correctionExponent_le_term (r k ell j : ℕ) (hj : j < r - 1) :
    correctionExponent r k ell ≤ (ell + j * (j + 1) * k) / ((j + 1) * (j + 2)) :=
  fold_min_le_member _ _ _ j (List.mem_range.mpr hj)

/-- The `j=0` term gives the discriminant-valuation bound. -/
theorem correctionExponent_le_half {r : ℕ} (hr : 2 ≤ r) (k ell : ℕ) :
    correctionExponent r k ell ≤ ell / 2 := by
  simpa using correctionExponent_le_term r k ell 0 (by omega)

/-- The last listed term gives the second source correction-factor bound, without roots. -/
theorem correctionExponent_mul_degree_le {r : ℕ} (hr : 2 ≤ r) (k ell : ℕ) :
    correctionExponent r k ell * (r * (r - 1)) ≤
      ell + (r - 2) * (r - 1) * k := by
  -- Choose j=r-2; the denominator becomes (r-1)*r.
  have h := correctionExponent_le_term r k ell (r - 2) (by omega)
  have hj1 : r - 2 + 1 = r - 1 := by omega
  have hj2 : r - 2 + 2 = r := by omega
  rw [hj1, hj2] at h
  have hd : 0 < (r - 1) * r := Nat.mul_pos (by omega) (by omega)
  simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp h

/-- Primes outside a modulus have exponent zero. -/
theorem correctionExponent_zero_k (r ell : ℕ) : correctionExponent r 0 ell = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using correctionExponent_le_base r 0 ell

/-- Primes not dividing the discriminant need no correction. -/
theorem correctionExponent_zero_ell {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    correctionExponent r k 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using correctionExponent_le_half hr k 0

/-- A positive prime-power level always retains a positive residue-class modulus. -/
theorem correctionExponent_lt_k {r k : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (ell : ℕ) :
    correctionExponent r k ell < k := by
  apply lt_of_le_of_lt (correctionExponent_le_base r k ell)
  have hr0 : 0 < r := by omega
  apply (Nat.div_lt_iff_lt_mul hr0).2
  simpa [Nat.mul_comm] using
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hr0 (by decide : 0 < 1)) hk

/-- At degree two the finite minimum has one correction term. -/
theorem correctionExponent_two (k ell : ℕ) :
    correctionExponent 2 k ell = min (k / 2) (ell / 2) := by
  simp [correctionExponent, List.range_succ]

end StewartFoundation
