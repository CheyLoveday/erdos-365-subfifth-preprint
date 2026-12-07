import E365Global.PrimeThreshold

/-! Scalar cancellation of the actual selected shift weight. -/
namespace E365Global
noncomputable section

theorem scaled_minor_ratio (d l : ℕ) (X m len H C c₀ cD S W : ℝ)
    (hX : 0 < X) (hlen : 0 < len) (hH : 0 < H) (hc₀ : 0 < c₀) (hcD : 0 < cD) :
    let t := X^(-m)
    let K := c₀*(((Real.sqrt t*len)^d/cD)^l)*X^(-S)/H^l
    let loss : ℝ := (d*l : ℕ)
    C*X^(-(S+W))/K =
      (C*cD^l/c₀)*H^l*(X^(-W+m*loss/2)*len^(-loss)) := by
  intro t K loss
  have hT : 0 < t := Real.rpow_pos_of_pos hX _
  have h₁ : (Real.sqrt t)^(d*l) = X^(-(m*loss/2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hT.le]
    change (X^(-m))^((1/2 : ℝ)*(d*l : ℕ)) = _
    rw [← Real.rpow_mul hX.le]
    congr 1
    dsimp [loss]
    ring
  have hden : ((Real.sqrt t*len)^d/cD)^l =
      (X^(-(m*loss/2))*len^(d*l))/cD^l := by
    rw [div_pow, ← pow_mul, mul_pow, h₁]
  have hnum : X^(-(S+W)) = X^(-S)*X^(-(m*loss/2))*X^(-W+m*loss/2) := by
    rw [← Real.rpow_add hX, ← Real.rpow_add hX]
    congr 1
    ring
  have hneg : len^(-loss) = (len^(d*l))⁻¹ := by
    rw [Real.rpow_neg hlen.le]
    exact congrArg Inv.inv (Real.rpow_natCast len (d*l))
  have hXp : ∀ a : ℝ, X^a ≠ 0 := fun a => (Real.rpow_pos_of_pos hX a).ne'
  rw [show K = c₀*(((Real.sqrt t*len)^d/cD)^l)*X^(-S)/H^l from rfl, hden, hnum, hneg]
  field_simp [hc₀.ne', hcD.ne', hlen.ne', hH.ne', hXp]
  <;> ring

end
end E365Global
