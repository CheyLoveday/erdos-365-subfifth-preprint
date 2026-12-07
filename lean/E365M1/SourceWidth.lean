import E365M1.Scaling
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! M1.01: the normal coordinate on an actual dyadic kernel box is (O(x^{-1})). -/

namespace E365M1

theorem source_normal_width (n b d u v : ℕ) (η : ℤ)
    (hs : OrientedSource n b d u v η) {x B E R : ℝ} (hx : 0 < x) (hn : x ≤ n)
    (hB : 0 < B) (hE : 0 < E) (hR : 0 < R) (hscale : R ^ 2 = B / E)
    (hb₁ : B ≤ b) (hb₂ : (b : ℝ) ≤ 2 * B) (hd₁ : E ≤ d) (hd₂ : (d : ℝ) ≤ 2 * E) :
    |((v : ℝ) / u) / R ^ 3 - (Real.sqrt (((b : ℝ) / d) / R ^ 2)) ^ 3| ≤ 64 / x := by
  let S : ℝ := ((b : ℝ) / d) / R ^ 2
  let T : ℝ := ((v : ℝ) / u) / R ^ 3
  let w := Real.sqrt S
  let L : ℝ := (b : ℝ) ^ 3 * (u : ℝ) ^ 2
  change |T - w ^ 3| ≤ 64 / x
  have hd : 0 < (d : ℝ) := hE.trans_le hd₁
  have hb : 0 < (b : ℝ) := hB.trans_le hb₁
  have hu₀ : 0 < u := hs.elim (fun p => p.2.2.2.1) (fun p => p.2.2.2.2.1)
  have hu : 0 < (u : ℝ) := by exact_mod_cast hu₀
  have hL : 0 < L := by dsimp [L]; positivity
  have hnL : (n : ℝ) ≤ L := by
    have hstart := (oriented_start_gap n b d u v η hs).1
    have : n ≤ b ^ 3 * u ^ 2 := hstart.trans_le (min_le_left _ _)
    dsimp [L]
    exact_mod_cast this
  have hSL : S = ((b : ℝ) * E) / ((d : ℝ) * B) := by
    dsimp [S]
    rw [hscale]
    field_simp
  have hlo : 1 / 2 ≤ S := by
    rw [hSL, le_div_iff₀ (mul_pos hd hB)]
    have h₁ := mul_le_mul_of_nonneg_right hd₂ hB.le
    have h₂ := mul_le_mul_of_nonneg_right hb₁ hE.le
    nlinarith
  have hhi : S ≤ 2 := by
    rw [hSL, div_le_iff₀ (mul_pos hd hB)]
    have h₁ := mul_le_mul_of_nonneg_right hd₁ hB.le
    have h₂ := mul_le_mul_of_nonneg_right hb₂ hE.le
    nlinarith
  have hF : (η : ℝ) / ((d : ℝ) ^ 3 * u ^ 2 * R ^ 6) = (η : ℝ) * S ^ 3 / L := by
    dsimp [S, L]
    field_simp
  have hg : T ^ 2 - S ^ 3 = (η : ℝ) * S ^ 3 / L :=
    (normalized_ratio_error n b d u v η hs hR).trans hF
  have heta : |(η : ℝ)| = 1 := by
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hS₀ : 0 ≤ S := by linarith
  have habs : |T ^ 2 - S ^ 3| ≤ 8 / x := by
    rw [hg, abs_div, abs_mul, heta, one_mul, abs_of_nonneg (pow_nonneg hS₀ _), abs_of_pos hL]
    calc
      S ^ 3 / L ≤ (2 : ℝ) ^ 3 / L :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hS₀ hhi 3) hL.le
      _ = 8 / L := by norm_num
      _ ≤ 8 / x := div_le_div_of_nonneg_left (by norm_num) hx (hn.trans hnL)
  have hwsq : w ^ 2 = S := Real.sq_sqrt hS₀
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hw : 1 / 2 ≤ w := by
    by_contra! hsmall
    have := mul_nonneg (sub_nonneg.mpr hsmall.le) (show 0 ≤ (1 : ℝ) / 2 + w by positivity)
    nlinarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hden : 1 / 8 ≤ T + w ^ 3 := by
    have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hw 3
    linarith
  have hprod : (T - w ^ 3) * (T + w ^ 3) = T ^ 2 - S ^ 3 := by
    rw [← hwsq]
    ring
  have hsmall := mul_le_mul_of_nonneg_left hden (abs_nonneg (T - w ^ 3))
  have hbig : |T - w ^ 3| * (T + w ^ 3) ≤ 8 / x := by
    rw [← abs_of_nonneg (show 0 ≤ T + w ^ 3 by positivity), ← abs_mul, hprod]
    exact habs
  calc
    |T - w ^ 3| = 8 * (|T - w ^ 3| * (1 / 8)) := by ring
    _ ≤ 8 * (8 / x) := mul_le_mul_of_nonneg_left (hsmall.trans hbig) (by norm_num)
    _ = 64 / x := by ring

end E365M1
