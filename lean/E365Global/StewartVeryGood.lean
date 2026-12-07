import E365Global.StewartLargeCount
import E365Global.Foundation.StewartParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Stewart's conversion between closest-root errors and the two-rational
approximation theorem, in logarithmic coordinates (71)–(72). -/
namespace E365Global.Stewart
open StewartFoundation
noncomputable section
set_option autoImplicit false

/-- The actual error estimate puts a sufficiently high rational point within
the strict "very good" threshold used by the quantitative approximation theorem. -/
theorem very_good_of_height (M y H A err : ℝ) (d e : ℕ) (hd : 3 ≤ e) (he : e ≤ d)
    (hM : 1 < M) (hy : 0 < y) (hH : 0 < H) (hsize : H ≤ 2*M*y)
    (hA : A+Real.log 2 ≤ 133*Real.log M)
    (hcut : 1794 ≤ normalizedHeight M y) (herr : err ≤ (M^(d-2)/2)/y^d) :
    err < Real.exp (-(stewartLambda e)*(A+Real.log H)) := by
  let L := Real.log M
  let δ := normalizedHeight M y
  have hL : 0 < L := Real.log_pos hM
  have hMp : 0 < M := by linarith
  have hylog : Real.log y = (δ+1)*L := by
    dsimp [L,δ,normalizedHeight]
    field_simp [ne_of_gt (Real.log_pos hM)] <;> ring
  have hHlog := Real.log_le_log hH hsize
  rw [Real.log_mul (by positivity) hy.ne',Real.log_mul (by norm_num) hMp.ne'] at hHlog
  have hupp : A+Real.log H ≤ (135+δ)*L := by
    change A+Real.log 2 ≤ 133*L at hA
    change Real.log H ≤ Real.log 2 + L + Real.log y at hHlog
    linarith only [hA,hHlog,hylog]
  have hdeg : stewartLambda e ≤ (93/100)*(d:ℝ) := by
    have he' : (e:ℝ) ≤ d := by exact_mod_cast he
    linarith [stewartLambda_lt hd]
  have hδ : 1794 ≤ δ := hcut
  have hpos : 0 ≤ (135+δ)*L := by positivity
  have hscale : stewartLambda e*(A+Real.log H) ≤ (d:ℝ)*δ*L := by
    calc
      _ ≤ stewartLambda e*((135+δ)*L) := mul_le_mul_of_nonneg_left hupp (stewartLambda_pos _).le
      _ ≤ (93/100)*(d:ℝ)*((135+δ)*L) := mul_le_mul_of_nonneg_right hdeg hpos
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (stewart_threshold_absorbs_offset hδ) (Nat.cast_nonneg d : (0:ℝ) ≤ d)) hL.le
        linarith only [h]
  have hratio : 0 < (M^(d-2)/2)/y^d := by positivity
  apply lt_of_le_of_lt herr
  rw [← Real.log_lt_log_iff hratio (Real.exp_pos _),Real.log_exp]
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by norm_num),
    Real.log_pow,Real.log_pow,Nat.cast_sub (by omega : 2 ≤ d),Nat.cast_two,hylog]
  change ((d:ℝ)-2)*L-Real.log 2-d*((δ+1)*L) < _
  linarith only [hscale,hL,Real.log_pos (by norm_num : (1:ℝ)<2)]

/-- A two-approximation comparison at Bombieri–Schmidt's parameter gamma gives
the explicit log-height span for the pair used in the large-height count. -/
theorem log_span_of_very_good (M y Y H H' A : ℝ) (d e : ℕ) (hd : 3 ≤ e) (he : e ≤ d)
    (hM : 1 < M) (hy : 1 ≤ y) (hY : 0 < Y) (hH : y ≤ H) (hH' : Y ≤ H')
    (hc : H ≤ 2*M*y) (hA : 0 ≤ A) (hcA : A+Real.log 2 ≤ 133*Real.log M)
    (hsiegel : A+Real.log H' ≤ (stewartGamma e)⁻¹*(A+Real.log H)) :
    Real.log Y ≤ 172*((d:ℝ)-1)^2*(134*Real.log M+Real.log y) := by
  have he' : (e:ℝ) ≤ d := by exact_mod_cast he
  have h3 : (3:ℝ) ≤ e := by exact_mod_cast hd
  have hy0 : 0 < y := by linarith
  have hh := Real.log_le_log (lt_of_lt_of_le hy0 hH) hc
  rw [Real.log_mul (by positivity) hy0.ne',Real.log_mul (by norm_num) (by linarith : M ≠ 0)] at hh
  have hup : A+Real.log H ≤ 134*Real.log M+Real.log y := by linarith
  have hgam : (stewartGamma e)⁻¹ ≤ 172*((d:ℝ)-1)^2 := by
    have hsq := sq_le_sq' (by linarith : -((d:ℝ)-1) ≤ (e:ℝ)-1) (by linarith : (e:ℝ)-1 ≤ (d:ℝ)-1)
    linarith [stewartGamma_inv_lt hd]
  calc
    Real.log Y ≤ Real.log H' := Real.log_le_log hY hH'
    _ ≤ A+Real.log H' := by linarith
    _ ≤ (stewartGamma e)⁻¹*(A+Real.log H) := hsiegel
    _ ≤ 172*((d:ℝ)-1)^2*(A+Real.log H) := mul_le_mul_of_nonneg_right hgam
      (add_nonneg hA (Real.log_nonneg (hy.trans hH)))
    _ ≤ _ := mul_le_mul_of_nonneg_left hup (by positivity)

end
end E365Global.Stewart
