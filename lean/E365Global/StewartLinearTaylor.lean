import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Two explicit Taylor bounds for the same divided derivative.
At the algebraic point the first k coefficients vanish. At the second
rational argument the dependence is linear and its error is first order. -/
namespace E365Global.Stewart
open Polynomial
noncomputable section
set_option autoImplicit false

private theorem choose_bound {n j m : ℕ} (hn : n ≤ m) : (n.choose j:ℝ) ≤ (2:ℝ)^m :=
  (show (n.choose j:ℝ) ≤ (2:ℝ)^n from by exact_mod_cast Nat.choose_le_two_pow n j).trans
    (pow_le_pow_right₀ (by norm_num) hn)

private theorem disk_jet (Q : ℂ[X]) (m j : ℕ) (C₀ M : ℝ) (z : ℂ)
    (hd : Q.natDegree ≤ m) (hC : 0 ≤ C₀) (hc : ∀ n, ‖Q.coeff n‖ ≤ C₀)
    (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) :
    ‖(hasseDeriv j Q).eval z‖ ≤ (m+1:ℝ)*((2:ℝ)^m*C₀*M^m) := by
  have hdeg := ((natDegree_hasseDeriv_le Q j).trans (Nat.sub_le _ _)).trans hd
  rw [eval_eq_sum_range' (by omega : (hasseDeriv j Q).natDegree < m+1)]
  calc
    _ ≤ ∑ _i ∈ Finset.range (m+1), (2:ℝ)^m*C₀*M^m := by
      apply norm_sum_le_of_le
      intro i hi
      have hi' : i ≤ m := by simpa using Finset.mem_range.mp hi
      rw [norm_mul,norm_pow,hasseDeriv_coeff,norm_mul,Complex.norm_natCast]
      by_cases h : i+j≤m
      · apply mul_le_mul (mul_le_mul (choose_bound h) (hc _) (norm_nonneg _) (by positivity))
          ((pow_le_pow_left₀ (norm_nonneg _) hz i).trans (pow_le_pow_right₀ hM hi')) (by positivity) (by positivity)
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge h)),norm_zero,mul_zero,zero_mul]
        positivity
    _ = _ := by simp

private theorem translated_coeff {Q : ℂ[X]} (α : ℂ) (j i : ℕ) :
    (taylor α (hasseDeriv j Q)).coeff i=((i+j).choose i:ℂ)*(hasseDeriv (i+j) Q).eval α := by
  rw [taylor_coeff]
  have h := congrArg (fun f : ℂ[X] →ₗ[ℂ] ℂ[X] => f Q) (hasseDeriv_comp (R:=ℂ) i j)
  change hasseDeriv i (hasseDeriv j Q)=((i+j).choose i) • hasseDeriv (i+j) Q at h
  rw [h,eval_smul,nsmul_eq_mul]

private theorem near_jet (Q : ℂ[X]) (m k j : ℕ) (C₀ M : ℝ) (α z : ℂ)
    (hd : Q.natDegree ≤ m) (hC : 0 ≤ C₀) (hc : ∀ n, ‖Q.coeff n‖ ≤ C₀)
    (hM : 1 ≤ M) (hα : ‖α‖ ≤ M) (hz : ‖z-α‖ ≤ 1)
    (hv : (X-C α)^k ∣ Q) :
    ‖(hasseDeriv j Q).eval z‖ ≤ (m+1:ℝ)*((2:ℝ)^m*((m+1:ℝ)*(2^m*C₀*M^m)))*‖z-α‖^(k-j) := by
  let T := taylor α (hasseDeriv j Q)
  have hdeg : T.natDegree ≤ m := by
    dsimp [T]; rw [natDegree_taylor]
    exact ((natDegree_hasseDeriv_le Q j).trans (Nat.sub_le _ _)).trans hd
  have vanish : X^k ∣ taylor α Q := by
    obtain ⟨R,hR⟩ := hv
    rw [hR,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
    exact dvd_mul_right _ _
  have hsmall (i : ℕ) (hi : i<k) : (hasseDeriv i Q).eval α=0 := by
    rw [← taylor_coeff]
    exact (X_pow_dvd_iff.mp vanish) i hi
  rw [← taylor_eval_sub α (hasseDeriv j Q) z]
  change ‖T.eval (z-α)‖ ≤ _
  rw [eval_eq_sum_range' (by omega : T.natDegree < m+1)]
  let b := (2:ℝ)^m*((m+1:ℝ)*(2^m*C₀*M^m))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  calc
    _ ≤ ∑ _i ∈ Finset.range (m+1), b * ‖z-α‖^(k-j) := by
      apply norm_sum_le_of_le
      intro i _
      change ‖(taylor α (hasseDeriv j Q)).coeff i*(z-α)^i‖ ≤ _
      rw [translated_coeff]
      by_cases hl : i+j<k
      · rw [hsmall _ hl,mul_zero,zero_mul,norm_zero]; positivity
      by_cases hu : m < i+j
      · rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ (hd.trans_lt hu),eval_zero,mul_zero,zero_mul,norm_zero]; positivity
      rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
      exact mul_le_mul (mul_le_mul (choose_bound (by omega : i+j≤m)) (disk_jet Q m (i+j) C₀ M α hd hC hc hM hα)
        (norm_nonneg _) (by positivity)) (pow_le_pow_of_le_one (norm_nonneg _) hz (by omega)) (by positivity) hb
    _ = _ := by simp [b]; ring

theorem linear_taylor_bound (A B : ℂ[X]) (m k j : ℕ) (M C₀ : ℝ) (α z w : ℂ)
    (hm : 0 < m) (hM : 16 ≤ M) (hC : 0 ≤ C₀) (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m)
    (hcA : ∀ i, ‖A.coeff i‖ ≤ C₀) (hcB : ∀ i, ‖B.coeff i‖ ≤ C₀)
    (hα : ‖α‖ ≤ M) (hz : ‖z-α‖ ≤ 1) (hv : (X-C α)^k ∣ A+C α*B) :
    ‖(hasseDeriv j (A+C w*B)).eval z‖ ≤ C₀*M^(6*(m+1))*(‖z-α‖^(k-j)+‖w-α‖) := by
  let Q := A+C α*B
  have hM1 : 1 ≤ M := by linarith
  have hQ : Q.natDegree ≤ m := (natDegree_add_le ..).trans (max_le hA ((natDegree_C_mul_le _ _).trans hB))
  have hCQ (i) : ‖Q.coeff i‖ ≤ (1+M)*C₀ := by
    dsimp [Q]; rw [coeff_add,coeff_C_mul]
    calc
      _ ≤ ‖A.coeff i‖+‖α‖*‖B.coeff i‖ := by simpa only [norm_mul] using norm_add_le (A.coeff i) (α*B.coeff i)
      _ ≤ C₀+M*C₀ := add_le_add (hcA i) (mul_le_mul hα (hcB i) (norm_nonneg _) (by linarith))
      _ = _ := by ring
  have hz' : ‖z‖ ≤ 2*M := by
    have h := norm_add_le (z-α) α
    rw [sub_add_cancel] at h; linarith
  have hnear := near_jet Q m k j ((1+M)*C₀) M α z hQ (by positivity) hCQ hM1 hα hz hv
  have hbasic := disk_jet B m j C₀ (2*M) z hB hC hcB (by linarith) hz'
  let K := M^(m+1)
  have hK : 1≤K := one_le_pow₀ hM1
  have hMpow : M^m ≤ K := pow_le_pow_right₀ hM1 (by omega)
  have h2 : (2:ℝ)^m ≤ K := (pow_le_pow_left₀ (by norm_num) (by linarith : 2 ≤ M) m).trans hMpow
  have hN : (m+1:ℝ) ≤ K :=
    (show (m+1:ℝ) ≤ (2:ℝ)^m by exact_mod_cast m.lt_two_pow_self).trans h2
  have hplus : 1+M ≤ K := by
    have h : M^2 ≤ K := pow_le_pow_right₀ hM1 (by omega)
    nlinarith [sq_nonneg (M-1)]
  have hc₁ : (m+1:ℝ)*(2^m*((m+1:ℝ)*(2^m*((1+M)*C₀)*M^m))) ≤ C₀*K^6 := by
    calc
      _ ≤ K*(K*(K*(K*(K*C₀)*K))) := by gcongr
      _ = _ := by ring
  have hc₂ : (m+1:ℝ)*(2^m*C₀*(2*M)^m) ≤ C₀*K^6 := by
    rw [mul_pow]
    calc
      _ ≤ K*(K*C₀*(K*K)) := by gcongr
      _ = C₀*K^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide : 4≤6)) hC
  have poly : A+C w*B = Q+(w-α) • B := by dsimp [Q]; rw [smul_eq_C_mul,map_sub]; ring
  rw [poly,map_add,map_smul,eval_add,eval_smul,smul_eq_mul]
  calc
    _ ≤ ‖(hasseDeriv j Q).eval z‖+‖w-α‖*‖(hasseDeriv j B).eval z‖ := by simpa only [norm_mul] using norm_add_le ((hasseDeriv j Q).eval z) ((w-α)*(hasseDeriv j B).eval z)
    _ ≤ C₀*K^6*‖z-α‖^(k-j)+‖w-α‖*(C₀*K^6) := add_le_add
      (hnear.trans (mul_le_mul_of_nonneg_right hc₁ (by positivity))) (mul_le_mul_of_nonneg_left (hbasic.trans hc₂) (norm_nonneg _))
    _ = _ := by dsimp [K]; rw [← pow_mul,Nat.mul_comm (m+1) 6]; ring

end
end E365Global.Stewart
