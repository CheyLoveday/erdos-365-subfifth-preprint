import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! An integral prime-power class is refined by translating to a residue
root and scaling by p. After removing the full p-part of its coefficients,
the remaining degree modulo p is bounded by the original root multiplicity.
This includes singular residue roots. -/
namespace E365Global.Stewart
open Polynomial
noncomputable section
set_option autoImplicit false

def reduction (p : ℕ) (f : Polynomial ℤ) : Polynomial (ZMod p) :=
  f.map (Int.castRingHom (ZMod p))

def residueTransform (p : ℕ) (a : ℤ) (f : Polynomial ℤ) : Polynomial ℤ :=
  (taylor a f).comp (C (p : ℤ)*X)

theorem residueTransform_eval (p : ℕ) (a x : ℤ) (f : Polynomial ℤ) :
    (residueTransform p a f).eval x = f.eval (a+p*x) := by
  simp [residueTransform,eval_comp,taylor_eval,add_comm]

private theorem reduction_eq_zero_iff (p : ℕ) (f : Polynomial ℤ) :
    reduction p f = 0 ↔ C (p : ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff i) h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [reduction] using hc
  · intro h
    ext i
    simpa [reduction] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)

private theorem root_coefficient_unit (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : ℤ)
    (hf : reduction p f ≠ 0) :
    ¬ (p : ℤ) ∣ (taylor a f).coeff ((reduction p f).rootMultiplicity (a : ZMod p)) := by
  let g := reduction p f
  have he : reduction p (taylor a f) = taylor (a : ZMod p) g := by simp [reduction,g]
  have hn : taylor (a : ZMod p) g ≠ 0 := fun hz => hf ((taylor_eq_zero _ _).mp hz)
  have hm : g.rootMultiplicity (a : ZMod p) = (taylor (a : ZMod p) g).natTrailingDegree :=
    rootMultiplicity_eq_natTrailingDegree
  intro h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hc : (reduction p (taylor a f)).coeff (g.rootMultiplicity (a : ZMod p)) = 0 := by
    unfold reduction
    rw [coeff_map]
    exact hz
  rw [he,hm] at hc
  exact hn (coeff_natTrailingDegree_eq_zero.mp hc)

theorem residue_content_step (p : ℕ) [hp : Fact p.Prime] (f : Polynomial ℤ) (a : ℤ)
    (hf : reduction p f ≠ 0) (ha : (reduction p f).IsRoot (a : ZMod p)) :
    ∃ (s : ℕ) (q : Polynomial ℤ), 0 < s ∧
      s ≤ (reduction p f).rootMultiplicity (a : ZMod p) ∧
      residueTransform p a f = C ((p : ℤ)^s)*q ∧
      reduction p q ≠ 0 ∧ (reduction p q).natDegree ≤ s := by
  classical
  let μ := (reduction p f).rootMultiplicity (a : ZMod p)
  let T := residueTransform p a f
  let good (s : ℕ) : Prop := C ((p : ℤ)^s) ∣ T
  let s := Nat.findGreatest good μ
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hμ : 0 < μ := (rootMultiplicity_pos hf).mpr ha
  have hcoeff (i : ℕ) : T.coeff i = (p : ℤ)^i*(taylor a f).coeff i := by
    change ((taylor a f).comp (C (p : ℤ)*X)).coeff i = _
    rw [comp_C_mul_X_coeff,mul_comm]
  have hd1 : good 1 := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rw [pow_one,hcoeff]
    cases i with
    | zero =>
      simp only [pow_zero,one_mul,taylor_coeff_zero]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa [Polynomial.IsRoot,reduction] using ha
    | succ i =>
      rw [pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hs : good s := Nat.findGreatest_spec hμ hd1
  have hspos : 0 < s := Nat.le_findGreatest hμ hd1
  have hsle : s ≤ μ := Nat.findGreatest_le _
  have hstop : ¬ good (μ+1) := by
    intro h
    have hdiv := (C_dvd_iff_dvd_coeff _ _).mp h μ
    rw [hcoeff,pow_succ] at hdiv
    exact root_coefficient_unit p f a hf ((mul_dvd_mul_iff_left (pow_ne_zero μ hpz)).mp hdiv)
  have hmax : ¬ good (s+1) := by
    by_cases he : s=μ
    · rwa [he]
    · exact Nat.findGreatest_is_greatest (show s < s+1 by omega) (by omega)
  obtain ⟨q,hq⟩ := hs
  refine ⟨s,q,hspos,hsle,hq,?_,?_⟩
  · intro hz
    obtain ⟨u,hu⟩ := (reduction_eq_zero_iff p q).mp hz
    apply hmax
    refine ⟨u,?_⟩
    rw [hq,hu,pow_succ,map_mul,mul_assoc]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    have hdiv : (p : ℤ)^(s+1) ∣ T.coeff i := by
      rw [hcoeff]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _
    rw [hq,coeff_C_mul,pow_succ] at hdiv
    have hpc := (mul_dvd_mul_iff_left (pow_ne_zero s hpz)).mp hdiv
    simpa [reduction] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpc

end
end E365Global.Stewart
