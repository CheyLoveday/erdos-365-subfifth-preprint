import E365Global.BoxLattice
import E365Global.ProfileBudget

/-! Sum the prime-scale counts of assigned factors over all original seeds of
one shape. The finite factor budget and the box error are paid explicitly. -/
namespace E365Global
open P0365Subquarter
noncomputable section

def intervalPrimeScale (X ψ γ : ℝ) (p : ℕ × ℕ) (length : ℝ) : ℝ :=
  X^γ * max 1 (X^(ambientBudget p.1 p.2 ψ-mesh ψ)*length^(-(moment p.1 p.2 : ℝ)))

theorem interval_prime_scale_floor (X ψ γ : ℝ) (hX : 0 < X) (p : ℕ × ℕ) (length : ℝ) :
    X^γ ≤ intervalPrimeScale X ψ γ p length := by
  simpa only [intervalPrimeScale,mul_one] using
    mul_le_mul_of_nonneg_left (le_max_left 1 (X^(ambientBudget p.1 p.2 ψ-mesh ψ)*
      length^(-(moment p.1 p.2 : ℝ)))) (Real.rpow_nonneg hX.le γ)

/-- Uniform over every occupied box in the middle profile, either orientation
and the same original seed for each occurrence. Only the per-factor count at
the specified prime scale is a quantitative premise. -/
theorem shape_box_of_factor_counts (X B E ψ δ γ A : ℝ) (D : ℕ)
    (hX : (2 : ℝ)^(100 : ℕ) ≤ X) (hB : 0 < B) (hE : 0 < E) (hBE : B*E = X^ψ)
    (hl : 51/200 ≤ ψ) (hh : ψ ≤ 463/1000) (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (n b d u v : ℕ) (hs : PairSource n b d u v) (hb : actualRealBox X B E n b d)
    (reverse : Bool) (p : ℕ × ℕ) (hp : p ∈ shapes)
    (S : Finset ℕ) (factors : ℕ → Finset SourcePolynomial) (starts : ℕ → SourcePolynomial → Finset ℕ) :
    let M := roundedHeight X ψ δ
    let R := boxRootRatio B E
    let Δ := X^(-profileM0 ψ)
    (∀ j ∈ Finset.range (3*M+1), (factors j).card ≤ D) →
    (∀ k ∈ S, ∃ j ∈ Finset.range (3*M+1), ∃ F ∈ factors j, k ∈ starts j F) →
    (∀ j ∈ Finset.range (3*M+1), ∀ F ∈ factors j, ((starts j F).card : ℝ) ≤
      A*intervalPrimeScale X ψ γ p (shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse))) →
    (S.card : ℝ) ≤ 2*(D : ℝ)*A*(4+|momentConstant (moment p.1 p.2 : ℝ)|)*
      X^(1993/10000+δ*(3/16)+γ) := by
  classical
  intro M R Δ hcard hcover hcount
  let α : ℝ := moment p.1 p.2
  let L := fun j => shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse)
  let T := X^(ambientBudget p.1 p.2 ψ-mesh ψ)
  let A' := (D : ℝ)*A*X^γ
  have hx₁ : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ 2^(100 : ℕ)).trans hX
  have hx : 0 < X := zero_lt_one.trans_le hx₁
  have hT : 1 ≤ T := Real.one_le_rpow hx₁ (by
    unfold ambientBudget
    linarith [le_max_left (0 : ℝ) (ambientNumerator p.1 p.2 ψ
      (Real.sqrt (2 * mesh ψ * shifts p.1 p.2)) / rankPairs p.1 p.2)])
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  have ⟨hR,hsmall,hM,hmesh⟩ := occupied_box_lattice_parameters X B E ψ δ hX hB hE hBE hl hh hδ n b d u v hs hb
  have hΔ : 0 < Δ := Real.rpow_pos_of_pos hx _
  have hunit : 0 < Real.sqrt (R*Δ) := Real.sqrt_pos.2 (mul_pos (zero_lt_one.trans_le hR) hΔ)
  have hL (j : ℕ) : 0 ≤ L j := hunit.le.trans
    (scale_le_shortestLength _ _ hunit (by simpa using Real.sqrt_le_sqrt hsmall))
  obtain ⟨hαq,hα₂q⟩ := all_moments_integrable p hp
  have hα : 0 < α := by
    simpa only [Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).2 hαq
  have hα₂ : α < 2 := by
    simpa only [Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 hα₂q
  let U := fun j => (factors j).biUnion (starts j)
  have hU (j) (hj : j ∈ Finset.range (3*M+1)) :
      ((U j).card : ℝ) ≤ A'*(1+T*(L j)^(-α)) := by
    have hsum : ((U j).card : ℝ) ≤ ∑ F ∈ factors j, ((starts j F).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := factors j) (t := starts j))
    have hscale : intervalPrimeScale X ψ γ p (L j) ≤ X^γ*(1+T*(L j)^(-α)) := by
      have hx' : 0 ≤ T*(L j)^(-α) := mul_nonneg (zero_le_one.trans hT) (Real.rpow_nonneg (hL j) _)
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (Real.rpow_nonneg hx.le _)
    calc
      _ ≤ ∑ F ∈ factors j, A*intervalPrimeScale X ψ γ p (L j) := hsum.trans (Finset.sum_le_sum (hcount j hj))
      _ = ((factors j).card : ℝ)*(A*intervalPrimeScale X ψ γ p (L j)) := by simp
      _ ≤ (D : ℝ)*(A*intervalPrimeScale X ψ γ p (L j)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard j hj)
          (mul_nonneg hA (by unfold intervalPrimeScale; positivity))
      _ ≤ A'*(1+T*(L j)^(-α)) := by
        calc
          _ = (D : ℝ)*A*intervalPrimeScale X ψ γ p (L j) := (mul_assoc _ _ _).symm
          _ ≤ (D : ℝ)*A*(X^γ*(1+T*(L j)^(-α))) :=
            mul_le_mul_of_nonneg_left hscale (mul_nonneg (Nat.cast_nonneg D) hA)
          _ = _ := by dsimp [A']; ring
  have hcoverU (k) (hk : k∈S) : ∃ j ∈ Finset.range (3*M+1), k ∈ U j := by
    obtain ⟨j,hj,F,hF,hkF⟩ := hcover k hk
    exact ⟨j,hj,Finset.mem_biUnion.mpr ⟨F,hF,hkF⟩⟩
  have hpop := count_of_interval_bounds M hM reverse R Δ α A' T hR hΔ
    hsmall hmesh hα hα₂ hA' (zero_le_one.trans hT) S U hcoverU hU
  have hms : profileM0 ψ = mesh ψ := by unfold profileM0 mesh; ring
  have hMupper : (M : ℝ) ≤ 2*X^((1+δ)*mesh ψ) := by
    simpa only [hms] using (rounded_height_bounds X ψ δ hx₁ (by linarith) (by linarith) hδ).2.2
  let Q := 4+|momentConstant α|
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hQbound : 4+T*momentConstant α ≤ T*Q := by
    have hm := mul_le_mul_of_nonneg_left (le_abs_self (momentConstant α)) (zero_le_one.trans hT)
    dsimp [Q]
    linarith
  have hbudget : (1+δ)*mesh ψ+(ambientBudget p.1 p.2 ψ-mesh ψ)+γ ≤
      1993/10000+δ*(3/16)+γ := by
    have hm : mesh ψ ≤ 3/16 := by unfold mesh; nlinarith only [sq_nonneg (ψ-1/3)]
    have hd := mul_le_mul_of_nonneg_left hm hδ
    linarith [all_ambient_budgets ψ hl hh p hp]
  calc
    _ ≤ A'*(M : ℝ)*(T*Q) := hpop.trans (mul_le_mul_of_nonneg_left hQbound (by positivity))
    _ ≤ A'*(2*X^((1+δ)*mesh ψ))*(T*Q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMupper hA') (mul_nonneg (zero_le_one.trans hT) hQ)
    _ = 2*(D : ℝ)*A*Q*X^((1+δ)*mesh ψ+(ambientBudget p.1 p.2 ψ-mesh ψ)+γ) := by
      rw [Real.rpow_add hx,Real.rpow_add hx]
      dsimp [A',T]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ hbudget) (by positivity)

end
end E365Global
