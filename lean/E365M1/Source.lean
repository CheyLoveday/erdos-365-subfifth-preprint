import PaperProofs.CanonicalSource
import Mathlib.Tactic.FieldSimp

/-! Source orientation for M1.01. The start remains the smaller endpoint. -/

namespace E365M1

open P0365Subquarter

def OrientedSource (n b d u v : ℕ) (η : ℤ) : Prop :=
  (η = 1 ∧ PairSource n b d u v) ∨ (η = -1 ∧ PairSource n d b v u)

theorem oriented_swap_iff (n b d u v : ℕ) (η : ℤ) :
    OrientedSource n d b v u (-η) ↔ OrientedSource n b d u v η := by
  unfold OrientedSource
  constructor
  · rintro (⟨hs, hp⟩ | ⟨hs, hp⟩)
    · exact Or.inr ⟨by omega, hp⟩
    · exact Or.inl ⟨by omega, hp⟩
  · rintro (⟨hs, hp⟩ | ⟨hs, hp⟩)
    · exact Or.inr ⟨by omega, hp⟩
    · exact Or.inl ⟨by omega, hp⟩

theorem oriented_start_gap (n b d u v : ℕ) (η : ℤ)
    (h : OrientedSource n b d u v η) :
    n = min (b ^ 3 * u ^ 2) (d ^ 3 * v ^ 2) ∧
      (d : ℤ) ^ 3 * (v : ℤ) ^ 2 - (b : ℤ) ^ 3 * (u : ℤ) ^ 2 = η := by
  rcases h with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · obtain ⟨_, hnext, hgap⟩ := additive_and_integer_source n b d u v hp
    refine ⟨?_, hgap⟩
    have hn := hp.2.2.2.2.2.2.1
    omega
  · obtain ⟨_, hnext, hgap⟩ := additive_and_integer_source n d b v u hp
    refine ⟨?_, by linarith⟩
    have hn := hp.2.2.2.2.2.2.1
    omega

theorem oriented_coprime (n b d u v : ℕ) (η : ℤ)
    (h : OrientedSource n b d u v η) : Nat.Coprime (b * u) (d * v) := by
  rcases h with ⟨_, hp⟩ | ⟨_, hp⟩
  · exact cross_endpoint_coprime n b d u v hp
  · exact (cross_endpoint_coprime n d b v u hp).symm

/-- The same signed normal error holds after swapping both ratios. -/
theorem oriented_ratio_error (n b d u v : ℕ) (η : ℤ)
    (h : OrientedSource n b d u v η) :
    ((v : ℚ) / u) ^ 2 - ((b : ℚ) / d) ^ 3 = (η : ℚ) / ((d : ℚ) ^ 3 * u ^ 2) := by
  have hd : 0 < d := h.elim (fun hp => hp.2.2.1) (fun hp => hp.2.1)
  have hu : 0 < u := h.elim (fun hp => hp.2.2.2.1) (fun hp => hp.2.2.2.2.1)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hsigned : (d : ℚ) ^ 3 * (v : ℚ) ^ 2 - (b : ℚ) ^ 3 * (u : ℚ) ^ 2 = (η : ℚ) := by
    exact_mod_cast (oriented_start_gap n b d u v η h).2
  field_simp
  nlinarith only [hsigned]

theorem oriented_tuple_recovers_start {n m b d u v : ℕ} {η ζ : ℤ}
    (hn : OrientedSource n b d u v η) (hm : OrientedSource m b d u v ζ) : n = m := by
  rw [(oriented_start_gap n b d u v η hn).1, (oriented_start_gap m b d u v ζ hm).1]

end E365M1
