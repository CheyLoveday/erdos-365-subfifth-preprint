import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Coprime.Lemmas

namespace StewartFoundation

/-- Ordered, signed primitive integer pairs representing a fixed integer. -/
def primitiveSolutions (F : ℤ × ℤ → ℤ) (h : ℤ) : Set (ℤ × ℤ) :=
  {v | IsCoprime v.1 v.2 ∧ F v = h}

/-- Pulling a form back by a coprimality-preserving equivalence pulls its solutions back. -/
theorem primitiveSolutions_comp (F : ℤ × ℤ → ℤ) (h : ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (he : ∀ v, IsCoprime (e v).1 (e v).2 ↔ IsCoprime v.1 v.2) :
    primitiveSolutions (F ∘ e) h = e ⁻¹' primitiveSolutions F h := by
  -- The value condition is unchanged; use the stated coprimality equivalence.
  ext v
  simp only [primitiveSolutions, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply]
  rw [he v]

/-- The coordinate map sends solutions of `F ∘ e = h` to solutions of `F = h`. -/
def primitiveSolutionsEquiv (F : ℤ × ℤ → ℤ) (h : ℤ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (he : ∀ v, IsCoprime (e v).1 (e v).2 ↔ IsCoprime v.1 v.2) :
    primitiveSolutions (F ∘ e) h ≃ primitiveSolutions F h :=
  e.subtypeEquiv fun v => by
    -- Check membership, then restrict the ambient equivalence.
    simp only [primitiveSolutions, Set.mem_ofPred_eq, Function.comp_apply]
    rw [he v]

/-- Finiteness is preserved under this coordinate change. -/
theorem primitiveSolutions_finite_iff (F : ℤ × ℤ → ℤ) (h : ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (he : ∀ v, IsCoprime (e v).1 (e v).2 ↔ IsCoprime v.1 v.2) :
    (primitiveSolutions (F ∘ e) h).Finite ↔ (primitiveSolutions F h).Finite := by
  rw [primitiveSolutions_comp F h e he]
  exact ⟨fun h => h.of_preimage e.surjective, fun h => h.preimage e.injective.injOn⟩

/-- Natural cardinality is preserved; finiteness must still be proved separately. -/
theorem primitiveSolutions_ncard_eq (F : ℤ × ℤ → ℤ) (h : ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (he : ∀ v, IsCoprime (e v).1 (e v).2 ↔ IsCoprime v.1 v.2) :
    (primitiveSolutions (F ∘ e) h).ncard = (primitiveSolutions F h).ncard :=
  Set.ncard_congr' (primitiveSolutionsEquiv F h e he)

/-- Extended cardinality preserves the infinite case as well as finite counts. -/
theorem primitiveSolutions_encard_eq (F : ℤ × ℤ → ℤ) (h : ℤ)
    (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (he : ∀ v, IsCoprime (e v).1 (e v).2 ↔ IsCoprime v.1 v.2) :
    (primitiveSolutions (F ∘ e) h).encard = (primitiveSolutions F h).encard :=
  Set.encard_congr (primitiveSolutionsEquiv F h e he)

/-- Negating a form negates its right-hand side, even in even degree. -/
theorem primitiveSolutions_neg (F : ℤ × ℤ → ℤ) (h : ℤ) :
    primitiveSolutions (fun v => -F v) h = primitiveSolutions F (-h) := by
  -- Keep the primitive-pair condition; move the minus sign across the equality.
  ext v
  simp only [primitiveSolutions, Set.mem_ofPred_eq, neg_eq_iff_eq_neg]

end StewartFoundation
