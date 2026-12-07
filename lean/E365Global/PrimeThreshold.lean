import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed determinant constants are absorbed by a single cutoff for all
primes above the given interval scale. -/

namespace E365Global
noncomputable section

theorem prime_power_above_scaled_threshold (C γ : ℝ) (hC : 0 < C) (hγ : 0 < γ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ (N : ℕ) (X e len k p : ℝ), 0 < N → X₀ ≤ X → 0 < len →
        X^γ * max 1 (X^(max 0 (e/(N : ℝ))) * len^(-k/(N : ℝ))) ≤ p →
        C * (X^e * len^(-k)) < p^N := by
  let X₀ := (C+1)^γ⁻¹
  have h₀ : 1 ≤ X₀ := Real.one_le_rpow (by linarith) (inv_nonneg.mpr hγ.le)
  refine ⟨X₀, h₀, ?_⟩
  intro N X e len k p hN hX hlen hp
  have hX₁ := h₀.trans hX
  have hXp : 0 < X := zero_lt_one.trans_le hX₁
  have hγX : C+1 ≤ X^γ := by
    have h := Real.rpow_le_rpow (zero_le_one.trans h₀) hX hγ.le
    simpa only [X₀, Real.rpow_inv_rpow (by positivity : 0 ≤ C+1) hγ.ne'] using h
  have hγ₁ : 1 ≤ X^γ := by linarith
  have hγN : X^γ ≤ (X^γ)^N := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
    rw [pow_succ]
    exact le_mul_of_one_le_left (zero_le_one.trans hγ₁) (one_le_pow₀ hγ₁)
  let g := X^(e/(N : ℝ))*len^(-k/(N : ℝ))
  have hg : 0 < g := mul_pos (Real.rpow_pos_of_pos hXp _) (Real.rpow_pos_of_pos hlen _)
  have hgN : g^N = X^e*len^(-k) := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [show g = X^(e/(N : ℝ))*len^(-k/(N : ℝ)) from rfl, mul_pow,
      ← Real.rpow_mul_natCast hXp.le, ← Real.rpow_mul_natCast hlen.le]
    rw [div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]
  have hgp : X^γ*g ≤ p := by
    apply le_trans _ hp
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hXp.le _)
    apply le_trans _ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hX₁ (le_max_right _ _)) (Real.rpow_nonneg hlen.le _)
  calc
    C * (X^e*len^(-k)) = C*g^N := by rw [hgN]
    _ < (X^γ)^N*g^N :=
      mul_lt_mul_of_pos_right (by linarith only [hγX,hγN]) (pow_pos hg _)
    _ = (X^γ*g)^N := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hgp _

end
end E365Global
