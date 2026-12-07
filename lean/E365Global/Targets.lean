import PaperTargets.CanonicalSource
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! M1 target statements. The counting objects come from the frozen published project. -/

namespace E365Global

open P0365Subquarter
noncomputable section

def exponent : ℝ := 792193 / 3973536

/-- The M1.09 real cutoff, including starts whose successor exceeds the cutoff. -/
def RealCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 1 ≤ X → (PairCount (Nat.floor X) : ℝ) ≤ C * X ^ (exponent + ε)

/-- Exact finite-source box interface. All constants precede the varying box
and the finite population. This is the principal unproved input to aggregation. -/
def BoxCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ K : ℝ, 32 ≤ X₀ ∧ 0 < K ∧
    ∀ X B E : ℝ, X₀ ≤ X → 0 < B → 0 < E →
      ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
        (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
        (∀ n ∈ S, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X ∧
          B ≤ (b n : ℝ) ∧ (b n : ℝ) ≤ 2 * B ∧
          E ≤ (d n : ℝ) ∧ (d n : ℝ) ≤ 2 * E) →
        (S.card : ℝ) ≤ K * X ^ (exponent + ε)

def ShellCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ K : ℝ, 32 ≤ X₀ ∧ 0 < K ∧
    ∀ X : ℝ, X₀ ≤ X →
      ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
        (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
        (∀ n ∈ S, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X) →
        (S.card : ℝ) ≤ K * X ^ (exponent + ε)

def NaturalCount : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → (PairCount N : ℝ) ≤ C * (N : ℝ) ^ (exponent + ε)

end
end E365Global
