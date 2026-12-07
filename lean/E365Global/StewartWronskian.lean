import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! The zero estimate for Thue's auxiliary polynomial A(X)+YB(X).
At a rational pair at least one divided derivative in X is nonzero.
The degree lost to the algebraic point is recorded explicitly. -/
namespace E365Global.Stewart
open Polynomial
noncomputable section
set_option autoImplicit false

theorem minpoly_power_of_root_order (α : ℂ) (hα : IsIntegral ℚ α) (k : ℕ)
    (P : ℚ[X]) (hv : (X-C α)^k ∣ P.map (algebraMap ℚ ℂ)) :
    (minpoly ℚ α)^k ∣ P := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    by_cases hz : P=0
    · rw [hz]; exact dvd_zero _
    let g := minpoly ℚ α
    let φ := algebraMap ℚ ℂ
    have hP : P.map φ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hz
    have hroot : (P.map φ).IsRoot α := Polynomial.dvd_iff_isRoot.mp
      ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans hv)
    have ha : P.aeval α=0 := by
      rw [← Polynomial.eval_map_algebraMap]
      exact hroot
    obtain ⟨R,hR⟩ := minpoly.dvd ℚ α ha
    change P=g*R at hR
    rw [hR,Polynomial.map_mul] at hP hv
    have hmult := (le_rootMultiplicity_iff hP).mpr hv
    rw [rootMultiplicity_mul hP] at hmult
    have hsimple : (g.map φ).rootMultiplicity α ≤ 1 :=
      rootMultiplicity_le_one_of_separable (minpoly.irreducible hα).separable.map α
    have hRdiv := ih R ((le_rootMultiplicity_iff (right_ne_zero_of_mul hP)).mp (by omega))
    obtain ⟨U,hU⟩ := hRdiv
    exact ⟨U,by rw [hR,hU,pow_succ']; simp only [g,mul_assoc]⟩

private theorem wronskian_shift {K : Type*} [Field K] (A B : K[X]) (t : K) :
    wronskian (A+C t*B) B=wronskian A B := by
  simp only [wronskian,map_add,derivative_mul,derivative_C,zero_mul,zero_add]
  ring

private theorem shifted_power_wronskian {K : Type*} [Field K] (A B : K[X]) (t x : K) (k : ℕ)
    (hq : (X-C x)^k ∣ A+C t*B) : (X-C x)^(k-1) ∣ wronskian A B := by
  rw [← wronskian_shift A B t,wronskian]
  exact (((pow_dvd_pow _ (Nat.sub_le k 1)).trans hq).mul_right _).sub
    ((pow_sub_one_dvd_derivative_of_pow_dvd hq).mul_right _)

theorem order_from_jets {K : Type*} [Field K] (Q : K[X]) (x : K) (k : ℕ)
    (hv : ∀ j < k, (hasseDeriv j Q).eval x=0) : (X-C x)^k ∣ Q := by
  have h : X^k ∣ taylor x Q := X_pow_dvd_iff.mpr (by intro j hj; rw [taylor_coeff]; exact hv j hj)
  have he := map_dvd (taylorEquiv (-x)).toRingHom h
  change (taylorEquiv (-x)) (X^k) ∣ (taylorEquiv (-x)) (taylor x Q) at he
  rw [map_pow] at he
  change (taylor (-x) X)^k ∣ taylor (-x) (taylor x Q) at he
  simpa only [taylor_X,map_neg,← sub_eq_add_neg,taylor_taylor,neg_add_cancel,taylor_zero] using he

private theorem dependent_pair {A B : ℚ[X]} (hB : B ≠ 0) (hw : wronskian A B=0) :
    ∃ r : ℚ, A=C r*B := by
  let D := GCDMonoid.gcd A B
  let a := A/D
  let b := B/D
  have hD : D ≠ 0 := gcd_ne_zero_of_right hB
  have hDa : D*a=A := EuclideanDomain.mul_div_cancel' hD (gcd_dvd_left _ _)
  have hDb : D*b=B := EuclideanDomain.mul_div_cancel' hD (gcd_dvd_right _ _)
  have hprod : D^2*wronskian a b=0 := by
    calc
      _ = wronskian (D*a) (D*b) := by simp only [wronskian,derivative_mul]; ring
      _ = 0 := by rw [hDa,hDb,hw]
  have hc : IsCoprime a b := isCoprime_div_gcd_div_gcd hB
  obtain ⟨ha,hb⟩ := hc.wronskian_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hD))
  have h₁ := eq_C_of_derivative_eq_zero ha
  have h₂ := eq_C_of_derivative_eq_zero hb
  have hbc : b.coeff 0 ≠ 0 := by
    intro h
    rw [h,C_0] at h₂
    exact hB (by rw [← hDb,h₂,mul_zero])
  refine ⟨a.coeff 0/b.coeff 0,?_⟩
  have hc' : C (a.coeff 0/b.coeff 0)*b=a := by
    calc
      _ = C (a.coeff 0/b.coeff 0)*C (b.coeff 0) := congrArg (C _*·) h₂
      _ = C (a.coeff 0) := by rw [← C_mul,div_mul_cancel₀ _ hbc]
      _ = a := h₁.symm
  calc
    A=D*a := hDa.symm
    _=C (a.coeff 0/b.coeff 0)*(D*b) := by rw [mul_left_comm,hc']
    _=_ := by rw [hDb]

/-- Nonvanishing is deduced from the actual algebraic vanishing order.
The rational numerator is arbitrary and the second rational coordinate is unrestricted. -/
theorem linear_auxiliary_nonzero_jet (α : ℂ) (hα : IsIntegral ℚ α) (m k : ℕ)
    (A B : ℚ[X]) (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m)
    (hAB : A ≠ 0 ∨ B ≠ 0) (he : 2 ≤ (minpoly ℚ α).natDegree)
    (horder : m < k*(minpoly ℚ α).natDegree)
    (hv : (X-C α)^k ∣ A.map (algebraMap ℚ ℂ)+C α*B.map (algebraMap ℚ ℂ))
    (x y : ℚ) : ∃ j : ℕ, j+(k-1)*(minpoly ℚ α).natDegree ≤ 2*m ∧
      (hasseDeriv j (A+C y*B)).eval x ≠ 0 := by
  let g := minpoly ℚ α
  let φ := algebraMap ℚ ℂ
  have impossible (P : ℚ[X]) (hn : P ≠ 0) (hm : P.natDegree ≤ m)
      (h : (X-C α)^k ∣ P.map φ) : False := by
    have hc := natDegree_le_of_dvd (minpoly_power_of_root_order α hα k P h) hn
    rw [natDegree_pow] at hc
    omega
  have hnB : B ≠ 0 := by
    intro h
    exact impossible A (hAB.resolve_right (by simpa [h])) hA (by simpa [h] using hv)
  have hn : wronskian A B ≠ 0 := by
    intro hw
    obtain ⟨r,hr⟩ := dependent_pair hnB hw
    have hsc : φ r+α ≠ 0 := by
      intro hz
      have ha : α=φ (-r) := by rw [map_neg]; linear_combination hz
      have hdeg := minpoly.eq_X_sub_C (A:=ℚ) (B:=ℂ) (-r)
      rw [ha,hdeg,natDegree_X_sub_C] at he
      omega
    have heq : A.map φ+C α*B.map φ=C (φ r+α)*B.map φ := by
      rw [hr,Polynomial.map_mul,map_C,C_add,add_mul]
    rw [heq] at hv
    apply impossible B hnB hB
    exact ((isUnit_C.mpr hsc.isUnit).dvd_mul_left).mp hv
  have hW : g^(k-1) ∣ wronskian A B := by
    apply minpoly_power_of_root_order α hα
    simpa only [wronskian,Polynomial.map_sub,Polynomial.map_mul,derivative_map] using
      shifted_power_wronskian (A.map φ) (B.map φ) α α k hv
  obtain ⟨T,hT⟩ := hW
  have hprod : g^(k-1)*T ≠ 0 := hT ▸ hn
  have hnt : T ≠ 0 := right_ne_zero_of_mul hprod
  have hsum : (k-1)*g.natDegree + T.natDegree < 2*m := by
    have hh := natDegree_wronskian_lt_add hn
    rw [hT,natDegree_mul (left_ne_zero_of_mul hprod) hnt,natDegree_pow] at hh
    omega
  by_contra! hall
  have hq := order_from_jets (A+C y*B) x (T.natDegree+2) (by
    intro j hj
    apply hall
    change j+(k-1)*g.natDegree ≤ 2*m
    omega)
  have hd := shifted_power_wronskian A B y x (T.natDegree+2) hq
  rw [hT] at hd
  have hm := (le_rootMultiplicity_iff hprod).mpr hd
  have hx : ¬g.IsRoot x := (minpoly.irreducible hα).not_isRoot_of_natDegree_ne_one (by dsimp [g]; omega)
  have hx' : ¬(g^(k-1)).IsRoot x := by simpa only [IsRoot.def,eval_pow] using pow_ne_zero (k-1) hx
  rw [rootMultiplicity_mul hprod,rootMultiplicity_eq_zero hx',zero_add] at hm
  have ht := natDegree_le_of_dvd (T.pow_rootMultiplicity_dvd x) hnt
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at ht
  omega

end
end E365Global.Stewart
