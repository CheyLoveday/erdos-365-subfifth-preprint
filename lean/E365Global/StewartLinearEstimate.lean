import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The logarithmic degree margins force the rational numerator below one.
The two terms are bounded separately, including the height of the form. -/
namespace E365Global.Stewart
noncomputable section
set_option autoImplicit false

theorem linear_height_estimate (d m k j : ℕ) (M q Q u v : ℝ)
    (hM : 16 ≤ M) (hq : 1 < q) (hQ : 1 < Q)
    (hcut : 1795*Real.log M ≤ Real.log q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hupp : u ≤ M^d/q^d) (hvpp : v ≤ M^d/Q^d) (hk : k ≤ m)
    (hfirst : (m:ℝ)+Real.log Q/Real.log q+(25*(d:ℝ)+8)*(m+1)/1795 < d*((k-j:ℕ):ℝ))
    (hsecond : (m:ℝ)+Real.log Q/Real.log q+(25*(d:ℝ)+8)*(m+1)/1795 < d*(Real.log Q/Real.log q)) :
    M^((24*d+6)*(m+1))*(u^(k-j)+v)*(q^m*Q) < 1 := by
  let a := k-j
  let D := (25*d+8)*(m+1)
  let U := M^((24*d+6)*(m+1))
  let L := Real.log Q/Real.log q
  have hM0 : 0 < M := by linarith
  have hq0 : 0 < q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hlog := Real.log_pos hq
  have hL : L*Real.log q = Real.log Q := div_mul_cancel₀ _ hlog.ne'
  have hD : (D:ℝ)=(25*(d:ℝ)+8)*(m+1) := by dsimp [D]; push_cast; ring
  have hc : (D:ℝ)*Real.log M ≤ ((D:ℝ)/1795)*Real.log q := by
    have h := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg D : 0 ≤ (D:ℝ))
    linarith only [h]
  have h₁ : M^D*(q^m*Q) < (q^d)^a := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hQ0.ne',
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
    have hh := mul_lt_mul_of_pos_right hfirst hlog
    change ((m:ℝ)+L+(25*(d:ℝ)+8)*(m+1)/1795)*Real.log q < (d:ℝ)*(a:ℝ)*Real.log q at hh
    rw [← hD] at hh
    linarith only [hc,hh,hL]
  have h₂ : M^D*(q^m*Q) < Q^d := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hQ0.ne',
      Real.log_pow,Real.log_pow,Real.log_pow]
    have hh := mul_lt_mul_of_pos_right hsecond hlog
    change ((m:ℝ)+L+(25*(d:ℝ)+8)*(m+1)/1795)*Real.log q < (d:ℝ)*L*Real.log q at hh
    rw [← hD] at hh
    nlinarith only [hc,hh,hL,congrArg ((d:ℝ)*·) hL]
  have scale (r : ℕ) (hr : r≤m+1) : 2*U*(M^d)^r ≤ M^D := by
    dsimp [U,D]
    calc
      _ ≤ M*M^((24*d+6)*(m+1))*(M^d)^r := by gcongr; linarith
      _ = M^(1+((24*d+6)*(m+1))+d*r) := by simp only [pow_add,pow_one,pow_mul]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by linarith)
        nlinarith only [Nat.mul_le_mul_left d hr]
  have hU : 0 ≤ U := pow_nonneg hM0.le _
  have hY : 0 < q^m*Q := by positivity
  have t₁ : 2*U*u^a*(q^m*Q) < 1 := by
    calc
      _ ≤ 2*U*(M^d/q^d)^a*(q^m*Q) := by gcongr
      _ = ((2*U*(M^d)^a)*(q^m*Q))/(q^d)^a := by rw [div_pow]; ring
      _ < 1 := (div_lt_one (by positivity)).mpr ((mul_le_mul_of_nonneg_right (scale a (by dsimp [a]; omega)) hY.le).trans_lt h₁)
  have t₂ : 2*U*v*(q^m*Q) < 1 := by
    calc
      _ ≤ 2*U*(M^d/Q^d)*(q^m*Q) := by gcongr
      _ = ((2*U*M^d)*(q^m*Q))/Q^d := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr ((mul_le_mul_of_nonneg_right (by simpa using scale 1 (by omega)) hY.le).trans_lt h₂)
  change U*(u^a+v)*(q^m*Q)<1
  linarith only [t₁,t₂]

end
end E365Global.Stewart
