import E365Global.StewartAuxiliary
import E365Global.Foundation.HeightInfrastructure
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! An effective coefficient estimate for the integer matrix used to
construct the auxiliary polynomial. Multiplication by X in the integral
power basis costs at most one plus the largest coefficient of the monic form. -/
namespace E365Global.Stewart
open Polynomial StewartFoundation
noncomputable section
set_option autoImplicit false
attribute [local instance] Matrix.seminormedAddCommGroup

theorem monic_remainder_coeff (g : ℤ[X]) (hg : g.Monic) (he : 0 < g.natDegree)
    (H : ℝ) (hH : 0 ≤ H) (hgH : ∀ i, |(g.coeff i : ℝ)| ≤ H) (n i : ℕ) :
    |(((X^n %ₘ g : ℤ[X]).coeff i):ℝ)| ≤ (1+H)^n := by
  induction n generalizing i with
  | zero =>
    have hg' : (1:ℤ[X]).degree < g.degree := by rw [degree_one,degree_eq_natDegree hg.ne_zero]; exact_mod_cast he
    rw [pow_zero,pow_zero,(modByMonic_eq_self_iff hg).mpr hg']
    by_cases hi : i=0 <;> simp [coeff_one,hi]
  | succ n ih =>
    let R := (X^n : ℤ[X]) %ₘ g
    let C₀ := R.coeff (g.natDegree-1)
    let U := X*R-C C₀*g
    have hR : R.degree < g.degree := degree_modByMonic_lt _ hg
    rw [degree_eq_natDegree hg.ne_zero] at hR
    have hdeg : U.degree < g.degree := by
      rw [degree_eq_natDegree hg.ne_zero,degree_lt_iff_coeff_zero]
      intro i hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      dsimp [U]
      rw [coeff_sub,coeff_X_mul,coeff_C_mul]
      by_cases hj : j+1=g.natDegree
      · rw [hj,hg.coeff_natDegree,mul_one]
        congr 1
        dsimp [C₀]
        rw [← hj]; simp
      · rw [(degree_lt_iff_coeff_zero _ _).mp hR _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j+1),mul_zero,sub_self]
    have eqn : X^(n+1) %ₘ g=U := by
      apply (div_modByMonic_unique (X*(X^n /ₘ g)+C C₀) U hg ⟨?_,hdeg⟩).2
      calc
        U + _ = X*(R+g*(X^n /ₘ g)) := by dsimp [U]; ring
        _ = _ := by rw [show R+g*(X^n /ₘ g)=(X:ℤ[X])^n from modByMonic_add_div _ _,pow_succ']
    have hleft : |(((X*R).coeff i):ℝ)| ≤ (1+H)^n := by
      cases i with
      | zero => simp [coeff_X_mul_zero]; positivity
      | succ i => rw [coeff_X_mul]; exact ih i
    rw [eqn,show U=X*R-C C₀*g from rfl,coeff_sub,coeff_C_mul,Int.cast_sub,Int.cast_mul,pow_succ]
    calc
      _ ≤ |(((X*R).coeff i):ℝ)| + |(C₀:ℝ)| * |(g.coeff i:ℝ)| := by simpa only [abs_mul] using abs_sub ((↑((X*R).coeff i)):ℝ) ((C₀:ℝ)*(g.coeff i:ℝ))
      _ ≤ (1+H)^n+(1+H)^n*H := add_le_add hleft (mul_le_mul (ih _) (hgH i) (abs_nonneg _) (by positivity))
      _ = _ := by ring

/-- Polynomial Mahler measure bounds every row of the actual reduced integer matrix. -/
theorem jet_matrix_mahler (g : ℤ[X]) (hg : g.Monic) (he : 0 < g.natDegree)
    (M : ℝ) (hM : 16 ≤ M) (hmeasure : integerMahlerMeasure g ≤ M)
    (hpower : (4:ℝ)^g.natDegree ≤ M) (m n : ℕ) (J : Finset (ℕ × ℕ)) :
    ‖jetMatrix g m n J‖ ≤ M^(2*(m+n)) := by
  let H := (2:ℝ)^g.natDegree*integerMahlerMeasure g
  have H0 : 0 ≤ H := mul_nonneg (by positivity) (integerMahlerMeasure_nonneg g)
  have hgH (i) : |(g.coeff i:ℝ)| ≤ H := by
    have hh := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure i (g.map (Int.castRingHom ℂ))
    rw [coeff_map,Int.coe_castRingHom,Complex.norm_intCast,Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ _) (integerMahlerMeasure_nonneg g))
  have hpow : (2:ℝ)^g.natDegree ≤ Real.sqrt M := by
    apply (Real.le_sqrt (by positivity) (by linarith)).mpr
    calc
      ((2:ℝ)^g.natDegree)^2 = (2:ℝ)^(g.natDegree*2) := (pow_mul _ _ _).symm
      _ = ((2:ℝ)^2)^g.natDegree := by rw [Nat.mul_comm g.natDegree 2,pow_mul]
      _ ≤ M := by norm_num only [Nat.reducePow,show (2:ℝ)^2=4 by norm_num]; exact hpower
  have hsqrt : 4 ≤ Real.sqrt M := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs := Real.sq_sqrt (by linarith : 0 ≤ M)
  have hcontrol : 2*(1+H) ≤ M^2 := by
    have hh : H ≤ Real.sqrt M*M := mul_le_mul hpow hmeasure (integerMahlerMeasure_nonneg _) (Real.sqrt_nonneg _)
    have hfour : 4*Real.sqrt M ≤ M := by nlinarith [mul_nonneg (Real.sqrt_nonneg M) (sub_nonneg.mpr hsqrt)]
    have hh' := mul_le_mul_of_nonneg_right hfour (by linarith : 0 ≤ M)
    nlinarith [sq_nonneg (M-1)]
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i t
  let a := t.1.val.choose i.1.val.1
  let b := t.2.val.choose i.1.val.2
  let s := (t.1.val-i.1.val.1)+(t.2.val-i.1.val.2)
  have hs' : s ≤ m+n := by have hu := t.1.isLt; have hv := t.2.isLt; dsimp [s]; omega
  have hc : (a:ℝ)*(b:ℝ) ≤ (2:ℝ)^(m+n) := by
    rw [pow_add]
    apply mul_le_mul
    · exact (show (a:ℝ) ≤ (2:ℝ)^t.1.val from by exact_mod_cast Nat.choose_le_two_pow _ _).trans
        (pow_le_pow_right₀ (by norm_num) (by have hu:=t.1.isLt; omega))
    · exact (show (b:ℝ) ≤ (2:ℝ)^t.2.val from by exact_mod_cast Nat.choose_le_two_pow _ _).trans
        (pow_le_pow_right₀ (by norm_num) (by have hu:=t.2.isLt; omega))
    · positivity
    · positivity
  have hm : (monomial s ((a:ℤ)*b):ℤ[X]) %ₘ g = ((a:ℤ)*b) • ((X^s:ℤ[X]) %ₘ g) := by
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul,smul_modByMonic]
  change ‖(((monomial s ((a:ℤ)*b):ℤ[X]) %ₘ g).coeff i.2.val)‖ ≤ _
  rw [hm,coeff_smul,smul_eq_mul,Int.norm_eq_abs,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)*(b:ℝ))]
  calc
    _ ≤ (2:ℝ)^(m+n)*(1+H)^(m+n) := mul_le_mul hc
      ((monic_remainder_coeff g hg he H H0 hgH s _).trans (pow_le_pow_right₀ (by linarith) hs')) (abs_nonneg _) (by positivity)
    _ ≤ (M^2)^(m+n) := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hcontrol _
    _ = _ := by rw [← pow_mul]

end
end E365Global.Stewart
