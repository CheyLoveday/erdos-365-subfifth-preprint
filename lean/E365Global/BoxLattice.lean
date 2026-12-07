import E365Global.DiscreteNegativeMoment
import E365Global.ExactMargins
import PaperProofs.CanonicalSource
import PaperProofs.RoundedProfiles

/-! Discharge the grid and skew hypotheses from a genuine occupied residual
box. The finite initial cutoff is independent of the box and its source. -/
namespace E365Global
open P0365Subquarter
noncomputable section

def boxRootRatio (B E : ℝ) := Real.sqrt (max (B/E) (E/B))

private theorem root_ratio_formula (B E Y : ℝ) (hB : 0 < B) (hE : 0 < E)
    (hY : 0 < Y) (hY₂ : Y^2 = B*E) :
    boxRootRatio B E = max B E/Y := by
  have hr : 0 ≤ max (B/E) (E/B) := (div_nonneg hB.le hE.le).trans (le_max_left _ _)
  have hmax : 0 ≤ max B E := hB.le.trans (le_max_left _ _)
  unfold boxRootRatio
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hmax hY.le)).1
  rw [Real.sq_sqrt hr, div_pow, hY₂]
  rcases le_total B E with h | h
  · have he : B/E ≤ E/B := (div_le_div_iff₀ hE hB).2 (mul_self_le_mul_self hB.le h)
    rw [max_eq_right he, max_eq_right h]
    field_simp <;> ring
  · have he : E/B ≤ B/E := (div_le_div_iff₀ hB hE).2 (mul_self_le_mul_self hE.le h)
    rw [max_eq_left he, max_eq_left h]
    field_simp <;> ring

theorem occupied_box_lattice_parameters (X B E ψ δ : ℝ) (hX : (2 : ℝ)^(100 : ℕ) ≤ X)
    (hB : 0 < B) (hE : 0 < E) (hBE : B*E = X^ψ)
    (hl : 51/200 ≤ ψ) (hh : ψ ≤ 463/1000) (hδ : 0 ≤ δ)
    (n b d u v : ℕ) (hs : PairSource n b d u v) (hbox : actualRealBox X B E n b d) :
    1 ≤ boxRootRatio B E ∧ boxRootRatio B E * X^(-profileM0 ψ) ≤ 1 ∧
    0 < roundedHeight X ψ δ ∧ 1 ≤ (roundedHeight X ψ δ : ℝ)*X^(-profileM0 ψ) := by
  have hx₁ : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ 2^(100 : ℕ)).trans hX
  have hx : 0 < X := zero_lt_one.trans_le hx₁
  let Y := X^(ψ/2)
  have hY : 0 < Y := Real.rpow_pos_of_pos hx _
  have hY₂ : Y^2 = B*E := by
    rw [hBE, show Y^2 = X^((ψ/2)*(2 : ℕ)) from (Real.rpow_mul_natCast hx.le _ 2).symm]
    congr 1
    ring
  have hR := root_ratio_formula B E Y hB hE hY hY₂
  have hone : 1 ≤ boxRootRatio B E := by
    have hm : 1 ≤ max (B/E) (E/B) := by
      rcases le_total B E with h | h
      · exact ((one_le_div hB).2 h).trans (le_max_right _ _)
      · exact ((one_le_div hE).2 h).trans (le_max_left _ _)
    simpa only [boxRootRatio, Real.sqrt_one] using Real.sqrt_le_sqrt hm
  obtain ⟨_, hn, hBb, hbB, hEd, hdE⟩ := hbox
  obtain ⟨hb, _, hd, _⟩ := source_bounds n b d u v hs
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from hs.1)
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hs.2.1)
  have hB₂ : 1/2 ≤ B := by linarith
  have hE₂ : 1/2 ≤ E := by linarith
  have hp : max B E ≤ 2*Y^2 := by
    rw [hY₂]
    apply max_le <;> nlinarith [mul_le_mul_of_nonneg_left hE₂ hB.le,
      mul_le_mul_of_nonneg_right hB₂ hE.le]
  let U := X^(1/3 : ℝ)
  have hU : 0 < U := Real.rpow_pos_of_pos hx _
  have hU₃ : U^3 = X := by
    rw [show U^3 = X^((1/3 : ℝ)*(3 : ℕ)) from (Real.rpow_mul_natCast hx.le _ 3).symm]
    norm_num
  have hb' : (b : ℝ)^3 ≤ n := by exact_mod_cast hb
  have hd' : (d : ℝ)^3 ≤ (n : ℝ)+1 := by exact_mod_cast hd
  have htop (a : ℝ) (ha : 0 ≤ a) (ha₃ : a^3 ≤ 3*X) : a ≤ 2*U := by
    apply (pow_le_pow_iff_left₀ ha (by positivity) (by decide : (3 : ℕ) ≠ 0)).1
    nlinarith only [ha₃, hU₃, hx.le]
  have hupp := max_le (hBb.trans (htop _ (Nat.cast_nonneg b) (by linarith)))
    (hEd.trans (htop _ (Nat.cast_nonneg d) (by linarith)))
  have hκ : (2 : ℝ) ≤ X^(1/100 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ)^(100 : ℕ)) hX
      (by norm_num : (0 : ℝ) ≤ 1/100)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
    norm_num at h
    exact h
  have pay (e : ℝ) (he : e + 1/100 ≤ profileM0 ψ) :
      2*X^e ≤ X^profileM0 ψ := by
    calc
      2*X^e ≤ X^(1/100 : ℝ)*X^e := mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg hx.le _)
      _ = X^((1/100 : ℝ)+e) := (Real.rpow_add hx ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  have hratio : boxRootRatio B E ≤ X^profileM0 ψ := by
    rw [hR]
    by_cases hc : ψ ≤ 1/3
    · have hsave : ψ/2+1/100 ≤ profileM0 ψ := by
        unfold profileM0
        nlinarith only [hl, mul_nonneg (show 0 ≤ ψ by linarith)
          (show 0 ≤ 1/3-ψ by linarith)]
      exact ((div_le_iff₀ hY).2 (by nlinarith only [hp] : max B E ≤ (2*Y)*Y)).trans
        (pay _ hsave)
    · have hsave : 1/3-ψ/2+1/100 ≤ profileM0 ψ := by
        unfold profileM0
        nlinarith only [hh, mul_nonneg (show 0 ≤ ψ-1/3 by linarith)
          (show 0 ≤ 2/3-ψ by linarith)]
      calc
        max B E/Y ≤ (2*U)/Y := div_le_div_of_nonneg_right hupp hY.le
        _ = 2*X^(1/3-ψ/2) := by rw [Real.rpow_sub hx]; dsimp [U, Y]; ring
        _ ≤ _ := pay _ hsave
  have hψ₀ : 0 ≤ ψ := by linarith
  have hψ₂ : ψ ≤ 2/3 := by linarith
  have hmm := (profile_bounds ψ hψ₀ hψ₂).1
  have hheight := rounded_height_bounds X ψ δ hx₁ hψ₀ hψ₂ hδ
  have hbase : X^profileM0 ψ ≤ (roundedHeight X ψ δ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx₁ (by nlinarith only [mul_nonneg hδ hmm])).trans hheight.2.1
  have hpow := Real.rpow_pos_of_pos hx (profileM0 ψ)
  simp only [Real.rpow_neg hx.le, ← div_eq_mul_inv]
  refine ⟨hone, (div_le_one hpow).2 hratio, ?_, (one_le_div hpow).2 hbase⟩
  exact_mod_cast (zero_lt_one.trans_le hheight.1 : (0 : ℝ) < roundedHeight X ψ δ)

/-- The all-index negative moment, specialized to the actual rounded height,
actual dyadic box and each of the eight certified shape exponents. -/
theorem occupied_box_moments (X B E ψ δ : ℝ) (hX : (2 : ℝ)^(100 : ℕ) ≤ X)
    (hB : 0 < B) (hE : 0 < E) (hBE : B*E = X^ψ)
    (hl : 51/200 ≤ ψ) (hh : ψ ≤ 463/1000) (hδ : 0 ≤ δ)
    (n b d u v : ℕ) (hs : PairSource n b d u v) (hbox : actualRealBox X B E n b d)
    (reverse : Bool) (p : ℕ × ℕ) (hp : p ∈ shapes) :
    let M := roundedHeight X ψ δ
    let R := boxRootRatio B E
    let Δ := X^(-profileM0 ψ)
    let α : ℝ := moment p.1 p.2
    ∑ j ∈ Finset.range (3*M+1),
      (shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse))^(-α) ≤ momentConstant α*M := by
  obtain ⟨hR, hsmall, hM, hmesh⟩ := occupied_box_lattice_parameters X B E ψ δ hX hB hE hBE
    hl hh hδ n b d u v hs hbox
  obtain ⟨ha, hb⟩ := all_moments_integrable p hp
  have hx : 0 < X := (by norm_num : (0 : ℝ) < 2^(100 : ℕ)).trans_le hX
  apply shortestVector_negativeMoment _ hM reverse _ _ _ hR (Real.rpow_pos_of_pos hx _) hsmall hmesh
  · exact_mod_cast ha
  · exact_mod_cast hb

end
end E365Global
