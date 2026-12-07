import E365Global.StewartProjectiveClasses
import PaperProofs.HomogeneousResultants
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Dividing a projective class by its prime-power level produces an integral
form. Substitution preserves the full homogeneous degree convention on both axes
and preserves nonvanishing after reduction at every other relevant prime. -/
namespace E365Global.Stewart
open Polynomial
noncomputable section
set_option autoImplicit false

def chartLift (p : ℕ) (b : Bool × (ℤ × ℕ)) (w : ℤ × ℤ) : ℤ × ℤ :=
  let n := b.2.1*w.2 + (p : ℤ)^b.2.2*w.1
  if b.1 then (w.2,n) else (n,w.2)

private theorem onDisk_degree (p : ℕ) (z : ℤ × ℕ) (f : Polynomial ℤ) :
    (onDisk p z f).natDegree ≤ f.natDegree := by
  unfold onDisk
  refine natDegree_comp_le.trans ?_
  rw [natDegree_taylor]
  calc
    _ ≤ f.natDegree*1 := Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans (by simp))
    _ = _ := Nat.mul_one _

private theorem cast_binary_value (f : Polynomial ℤ) (d : ℕ) (x y : ℤ) :
    (binaryValue f d x y : ℚ) = P0365Subquarter.polynomialValue (f.homogenize d) ![(x:ℚ),y] := by
  have hcast := MvPolynomial.hom_eval₂ (f.homogenize d) (RingHom.id ℤ) (Int.castRingHom ℚ) (![x,y] : Fin 2 → ℤ)
  have he : (fun i => ((![x,y] : Fin 2 → ℤ) i : ℚ)) = (![(x:ℚ),y] : Fin 2 → ℚ) := by
    funext i
    fin_cases i <;> rfl
  change _ = MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i => ((![x,y] : Fin 2 → ℤ) i : ℚ)) _ at hcast
  exact hcast.trans (congrArg (fun v => MvPolynomial.eval₂ (Int.castRingHom ℚ) v (f.homogenize d)) he)

private theorem cast_ratio_value (f : Polynomial ℤ) (d : ℕ) (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : y ≠ 0) :
    (binaryValue f d x y : ℚ) = (f.map (Int.castRingHom ℚ)).eval ((x:ℚ)/y)*(y:ℚ)^d := by
  exact (cast_binary_value f d x y).trans ((P0365Subquarter.homogeneous_form f d hd).2.1 _ _ (by exact_mod_cast hy))

private theorem axis_value (f : Polynomial ℤ) (d : ℕ) (hd : f.natDegree ≤ d) (x : ℤ) :
    binaryValue f d x 0 = f.coeff d*x^d := by
  apply Int.cast_injective (α := ℚ)
  rw [cast_binary_value]
  simpa only [Int.cast_zero,Int.cast_mul,Int.cast_pow] using (P0365Subquarter.homogeneous_form f d hd).2.2 (x:ℚ)

theorem binaryValue_onDisk (p : ℕ) (z : ℤ × ℕ) (f : Polynomial ℤ) (d : ℕ)
    (hd : f.natDegree ≤ d) (w y : ℤ) : binaryValue (onDisk p z f) d w y =
      binaryValue f d (z.1*y+(p:ℤ)^z.2*w) y := by
  by_cases hy : y=0
  · subst y
    have hc : (taylor z.1 f).coeff d = f.coeff d := by
      rcases hd.eq_or_lt with he | hl
      · rw [← he,coeff_taylor_natDegree]; rfl
      · rw [coeff_eq_zero_of_natDegree_lt hl,coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor] using hl)]
    rw [axis_value _ d ((onDisk_degree _ _ _).trans hd),axis_value f d hd]
    simp only [onDisk,comp_C_mul_X_coeff,hc,Matrix.cons_val_zero,mul_zero,zero_add,mul_pow]
    ring
  · apply Int.cast_injective (α := ℚ)
    rw [cast_ratio_value _ d ((onDisk_degree _ _ _).trans hd) _ _ hy,cast_ratio_value f d hd _ _ hy]
    simp only [onDisk,Polynomial.map_comp,Polynomial.map_taylor,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
    congr 2
    push_cast
    field_simp <;> simp only [Int.coe_castRingHom,Int.cast_pow,Int.cast_natCast] <;> ring

private theorem onDisk_mod_nonzero (r p : ℕ) [hr : Fact r.Prime] (hp : p.Prime)
    (hne : r ≠ p) (z : ℤ × ℕ) (g : Polynomial ℤ) (hg : reduction r g ≠ 0) :
    reduction r (onDisk p z g) ≠ 0 := by
  have hu : (p : ZMod r) ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hr.out hp).mp ((ZMod.natCast_eq_zero_iff p r).mp h))
  have hn : (taylor (z.1 : ZMod r) (reduction r g)) ≠ 0 := (taylor_eq_zero _ _).not.mpr hg
  have hn' := (comp_C_mul_X_eq_zero_iff (p := taylor (z.1 : ZMod r) (reduction r g))
    (mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero z.2 hu))).not.mpr hn
  have hm : reduction r (onDisk p z g) =
      (taylor (z.1 : ZMod r) (reduction r g)).comp (C ((p:ZMod r)^z.2)*X) := by
    simp only [reduction,onDisk,Polynomial.map_comp,Polynomial.map_taylor,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_X,Int.coe_castRingHom,Int.cast_pow,Int.cast_natCast]
  rw [hm]
  exact hn'

theorem normalized_class_form (p : ℕ) [hp : Fact p.Prime] (k d : ℕ)
    (f : Polynomial ℤ) (hd : f.natDegree ≤ d) (b : Bool × (ℤ × ℕ))
    (hdiv : C ((p : ℤ)^k) ∣ onDisk p b.2 (diskChart f d b.1)) :
    ∃ q : Polynomial ℤ, q.natDegree ≤ d ∧
      (∀ w : ℤ × ℤ, binaryValue f d (chartLift p b w).1 (chartLift p b w).2 =
        (p : ℤ)^k * binaryValue q d w.1 w.2) ∧
      ∀ (r : ℕ), r.Prime → r ≠ p → reduction r f ≠ 0 → reduction r q ≠ 0 := by
  obtain ⟨q,hq⟩ := hdiv
  have hChart : (diskChart f d b.1).natDegree ≤ d := by
    unfold diskChart; split
    · exact natDegree_reflect_le.trans (max_le le_rfl hd)
    · exact hd
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hqdeg := (onDisk_degree p b.2 (diskChart f d b.1)).trans hChart
  rw [hq,natDegree_C_mul (pow_ne_zero k hpz)] at hqdeg
  refine ⟨q,hqdeg,?_,?_⟩
  · intro w
    have eqn := binaryValue_onDisk p b.2 (diskChart f d b.1) d hChart w.1 w.2
    rw [hq] at eqn
    have scale : binaryValue (C ((p : ℤ)^k)*q) d w.1 w.2 = (p : ℤ)^k*binaryValue q d w.1 w.2 := by
      unfold binaryValue
      rw [homogenize_C_mul,map_mul,MvPolynomial.eval_C]
    rw [scale] at eqn
    rcases b with ⟨b,z⟩; cases b <;> simpa [chartLift,diskChart,binaryValue_reflect] using eqn.symm
  · intro r hr hne hrf
    letI : Fact r.Prime := ⟨hr⟩
    have hn : reduction r (diskChart f d b.1) ≠ 0 := by
      unfold diskChart; split
      · rw [reduction,← reflect_map]
        exact fun he => hrf (reflect_eq_zero_iff.mp he)
      · exact hrf
    have h := onDisk_mod_nonzero r p hp.out hne b.2 _ hn
    intro hz
    apply h
    rw [hq]
    change (C _*q).map (Int.castRingHom (ZMod r)) = 0
    rw [Polynomial.map_mul,show q.map (Int.castRingHom (ZMod r)) = 0 from hz,mul_zero]

theorem primitive_preimage (p : ℕ) (b : Bool × (ℤ × ℕ)) (x y : ℤ)
    (hc : IsCoprime x y) (h : inProjectiveDisk p b x y) :
    ∃ w : ℤ × ℤ, IsCoprime w.1 w.2 ∧ chartLift p b w = (x,y) := by
  have step (n v a s : ℤ) (hcop : IsCoprime n v) (hd : s ∣ n-a*v) :
      ∃ u : ℤ, IsCoprime u v ∧ a*v+s*u=n := by
    obtain ⟨u,hu⟩ := hd
    have he : a*v+s*u=n := by linarith
    obtain ⟨A,B,hAB⟩ := hcop
    refine ⟨u,⟨A*s,A*a+B,?_⟩,he⟩
    rw [← he] at hAB
    linear_combination hAB
  rcases b with ⟨b,z⟩
  cases b
  · obtain ⟨u,hu,he⟩ := step _ _ _ _ hc h.2
    exact ⟨(u,y),hu,by simp [chartLift,he]⟩
  · obtain ⟨u,hu,he⟩ := step _ _ _ _ hc.symm h.2
    exact ⟨(u,x),hu,by simp [chartLift,he]⟩

end
end E365Global.Stewart
