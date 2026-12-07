import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Integral bidegree and vanishing orders for the linear-in-Y auxiliary.
All rounding and degree losses are retained at the cutoff for the actual solutions. -/
namespace E365Global.Stewart
noncomputable section
set_option autoImplicit false

private theorem margins (d : ℕ) (hd : 3 ≤ d) (hu : d ≤ 17) (L m : ℝ)
    (hL : 172*((d:ℝ)-1)^2 ≤ L) (hm : 3/5*d*L ≤ m) (hm' : m ≤ 3/5*d*L+1) :
    4*((d:ℝ)+1) < m ∧
    m+L+(25*d+8)*(m+1)/1795 < (7/4-1/(4*(d:ℝ)))*m-d*(2*(d:ℝ)+1) ∧
    m+L+(25*d+8)*(m+1)/1795 < d*L := by
  interval_cases d <;> norm_num at * <;> constructor <;> (first | constructor <;> linarith | linarith)

theorem linear_auxiliary_parameters (d e : ℕ) (hd : 3 ≤ d) (hu : d ≤ 17)
    (he : 3 ≤ e) (hed : e ≤ d) (L : ℝ) (hL : 172*((d:ℝ)-1)^2 ≤ L) :
    ∃ m k : ℕ, 0 < k ∧ m < k*e ∧ e*k < 2*(m+1) ∧ k ≤ m ∧
      ((e:ℝ)*k)/(2*((m:ℝ)+1)-(e:ℝ)*k) ≤ 8*(d:ℝ) ∧
      ∀ j : ℕ, j+(k-1)*e ≤ 2*m → j ≤ k ∧
        (m:ℝ)+L+(25*(d:ℝ)+8)*(m+1)/1795 < d*((k-j:ℕ):ℝ) ∧
        (m:ℝ)+L+(25*(d:ℝ)+8)*(m+1)/1795 < d*L := by
  have hD : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hE : (3:ℝ) ≤ e := by exact_mod_cast he
  have hde : (e:ℝ) ≤ d := by exact_mod_cast hed
  have hD0 : 0 < (d:ℝ) := by linarith
  have hE0 : 0 < (e:ℝ) := by linarith
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ 172*((d:ℝ)-1)^2).trans hL
  let m := ⌊3/5*(d:ℝ)*L⌋₊+1
  have hm : 3/5*(d:ℝ)*L ≤ m := by exact_mod_cast (Nat.lt_floor_add_one (3/5*(d:ℝ)*L)).le
  have hm' : (m:ℝ) ≤ 3/5*(d:ℝ)*L+1 := by
    dsimp only [m]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3/5*(d:ℝ)*L)]
  obtain ⟨hm4,hmar₁,hmar₂⟩ := margins d hd hu L m hL hm hm'
  let step := (2-1/(4*(d:ℝ)))*(m:ℝ)
  have invpos : 0 ≤ 1/(4*(d:ℝ)) := by positivity
  have invsmall : 1/(4*(d:ℝ)) ≤ 1/4 := by apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith
  have ihigh : step ≤ 2*(m:ℝ) := by dsimp [step]; nlinarith [mul_nonneg invpos (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  have ilow : (m:ℝ)+e < step := by
    dsimp [step]
    nlinarith [mul_nonneg (sub_nonneg.mpr invsmall) (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  let k := ⌊step/e⌋₊
  have hs0 : 0 ≤ step/e := div_nonneg (by linarith) hE0.le
  have hlow : step < (e:ℝ)*((k:ℝ)+1) := by
    have h := (div_lt_iff₀ hE0).mp (Nat.lt_floor_add_one (step/(e:ℝ)))
    linarith only [h]
  have hup : (e:ℝ)*k ≤ step := by
    have h := (le_div_iff₀ hE0).mp (Nat.floor_le hs0)
    linarith only [h]
  have hkorder : m < k*e := by exact_mod_cast (show (m:ℝ) < (k:ℝ)*e by linarith only [hlow,ilow])
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun hz => by simpa only [hz,zero_mul,Nat.not_lt_zero] using hkorder)
  have hdim : e*k < 2*(m+1) := by exact_mod_cast (show (e:ℝ)*k < 2*((m:ℝ)+1) by linarith only [hup,ihigh])
  have hkle : k ≤ m := by
    have h := mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
    exact_mod_cast (show (k:ℝ) ≤ m by linarith)
  have hden : 0 < 2*((m:ℝ)+1)-(e:ℝ)*k := by linarith
  have hkey : (4*(d:ℝ)) * (1/(4*(d:ℝ))) = 1 := by field_simp
  have hr : ((e:ℝ)*k)/(2*((m:ℝ)+1)-(e:ℝ)*k) ≤ 8*(d:ℝ) := by
    apply (div_le_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ 8*(d:ℝ))
    dsimp only [step] at h
    nlinarith only [h,hup,ihigh,hD0,congrArg (·*(m:ℝ)) hkey]
  refine ⟨m,k,hk0,hkorder,hdim,hkle,hr,?_⟩
  intro j hj
  have hjr : (j:ℝ)+((k:ℝ)-1)*e ≤ 2*(m:ℝ) := by
    have hh : (j:ℝ)+((k-1:ℕ):ℝ)*e ≤ 2*(m:ℝ) := by exact_mod_cast hj
    rwa [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hh
  have hdj := mul_le_mul_of_nonneg_left hjr hD0.le
  have hδ := mul_le_mul_of_nonneg_left hlow.le (by linarith : 0 ≤ (d:ℝ)+1)
  have hke := mul_le_mul_of_nonneg_right hde (Nat.cast_nonneg k : 0 ≤ (k:ℝ))
  have hdeg := mul_le_mul_of_nonneg_left hde (by linarith : 0 ≤ 2*(d:ℝ)+1)
  have hloss : (7/4-1/(4*(d:ℝ)))*(m:ℝ)-d*(2*(d:ℝ)+1) ≤ d*((k:ℝ)-j) := by
    dsimp only [step] at hδ
    nlinarith only [hdj,hδ,hke,hdeg,congrArg (·*(m:ℝ)) hkey]
  have hpos : 0 ≤ (m:ℝ)+L+(25*(d:ℝ)+8)*(m+1)/1795 := by positivity
  have hjk : j ≤ k := by
    have hs := mul_pos_iff_of_pos_left hD0 |>.mp (hpos.trans_lt (hmar₁.trans_le hloss))
    exact_mod_cast (show (j:ℝ) ≤ k by linarith)
  refine ⟨hjk,?_,hmar₂⟩
  rw [Nat.cast_sub hjk]
  exact hmar₁.trans_le hloss

end
end E365Global.Stewart
