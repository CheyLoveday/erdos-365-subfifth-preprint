import E365M1.Source
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Centering the signed source equation by the positive square-root scale. -/

namespace E365M1

theorem normalized_ratio_error (n b d u v : ℕ) (η : ℤ)
    (h : OrientedSource n b d u v η) {R : ℝ} (hR : 0 < R) :
    (((v : ℝ) / u) / R ^ 3) ^ 2 - (((b : ℝ) / d) / R ^ 2) ^ 3 =
      (η : ℝ) / ((d : ℝ) ^ 3 * u ^ 2 * R ^ 6) := by
  have hd : 0 < d := h.elim (fun hp => hp.2.2.1) (fun hp => hp.2.1)
  have hu : 0 < u := h.elim (fun hp => hp.2.2.2.1) (fun hp => hp.2.2.2.2.1)
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hur : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hgap : (d : ℝ) ^ 3 * (v : ℝ) ^ 2 - (b : ℝ) ^ 3 * (u : ℝ) ^ 2 = (η : ℝ) := by
    exact_mod_cast (oriented_start_gap n b d u v η h).2
  field_simp
  linear_combination hgap

end E365M1
