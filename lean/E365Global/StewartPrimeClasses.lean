import E365Global.StewartPrimeStep

/-! Exact affine congruence covers at every positive prime-power level.
The weighted root bound allows a separate infinity chart in the binary application. -/
namespace E365Global.Stewart
open Polynomial
noncomputable section
set_option autoImplicit false

/-- An integer residue class with centre z.1 and modulus p^z.2. -/
def inDisk (p : ℕ) (z : ℤ × ℕ) (x : ℤ) : Prop :=
  ∃ t : ℤ, x = z.1 + (p : ℤ)^z.2*t

def onDisk (p : ℕ) (z : ℤ × ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  (taylor z.1 f).comp (C ((p : ℤ)^z.2)*X)

private theorem onDisk_eval (p : ℕ) (z : ℤ × ℕ) (f : Polynomial ℤ) (t : ℤ) :
    (onDisk p z f).eval t = f.eval (z.1+(p : ℤ)^z.2*t) := by
  simp [onDisk,eval_comp,taylor_eval,add_comm]

private def liftDisk (p : ℕ) (a : ℤ) (z : ℤ × ℕ) : ℤ × ℕ :=
  (a+p*z.1,z.2+1)

private theorem on_lift (p : ℕ) (a : ℤ) (z : ℤ × ℕ) (f : Polynomial ℤ) :
    onDisk p (liftDisk p a z) f = onDisk p z (residueTransform p a f) := by
  apply Polynomial.funext
  intro t
  rw [onDisk_eval,onDisk_eval,residueTransform_eval]
  congr 1
  simp [liftDisk,pow_succ] <;> ring

private theorem lift_mem (p : ℕ) (a t : ℤ) (z : ℤ × ℕ) (ht : inDisk p z t) :
    inDisk p (liftDisk p a z) (a+p*t) := by
  obtain ⟨w,rfl⟩ := ht
  exact ⟨w,by simp [liftDisk,pow_succ] <;> ring⟩

private theorem on_scalar (p : ℕ) (z : ℤ × ℕ) (c : ℤ) (q : Polynomial ℤ) :
    onDisk p z (C c*q) = C c*onDisk p z q := by
  apply Polynomial.funext
  intro t
  simp [onDisk_eval]

theorem affine_prime_power_classes_on (p : ℕ) [hp : Fact p.Prime] (f : Polynomial ℤ)
    (hf : reduction p f ≠ 0) (k : ℕ) (hk : 0 < k) :
    ∀ W : Finset (ZMod p), ∃ U : Finset (ℤ × ℕ),
      U.card ≤ ∑ a ∈ (reduction p f).roots.toFinset ∩ W, (reduction p f).rootMultiplicity a ∧
      (∀ z ∈ U, 0 < z.2 ∧ z.2 ≤ k ∧ (z.1 : ZMod p) ∈ W ∧ C ((p : ℤ)^k) ∣ onDisk p z f) ∧
      ∀ x : ℤ, (x : ZMod p) ∈ W → (p : ℤ)^k ∣ f.eval x → ∃ z ∈ U, inDisk p z x := by
  classical
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    intro W
    let g := reduction p f
    let A := g.roots.toFinset ∩ W
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have branch (a : ZMod p) (ha : a ∈ A) : ∃ B : Finset (ℤ × ℕ),
        B.card ≤ g.rootMultiplicity a ∧
        (∀ z ∈ B, 0 < z.2 ∧ z.2 ≤ k ∧ (z.1 : ZMod p) = a ∧ C ((p : ℤ)^k) ∣ onDisk p z f) ∧
        ∀ t : ℤ, (p : ℤ)^k ∣ f.eval ((a.val : ℤ)+p*t) →
          ∃ z ∈ B, inDisk p z ((a.val : ℤ)+p*t) := by
      have haRoot : g.IsRoot a := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_inter.mp ha).1)
      have hac : ((a.val : ℤ) : ZMod p) = a := by simp
      obtain ⟨s,q,hs,hsμ,he,hq,hd⟩ := residue_content_step p f (a.val : ℤ) hf (by simpa only [hac] using haRoot)
      change s ≤ g.rootMultiplicity ((a.val : ℤ) : ZMod p) at hsμ
      rw [hac] at hsμ
      by_cases hks : k ≤ s
      · let z : ℤ × ℕ := (a.val,1)
        refine ⟨{z},?_,?_,?_⟩
        · simp only [Finset.card_singleton]
          exact (show 1 ≤ s from hs).trans hsμ
        · intro b hb
          have hb' : b=z := Finset.mem_singleton.mp hb
          subst b
          refine ⟨by change 0 < (1 : ℕ); decide,hk,hac,?_⟩
          have hz : onDisk p z f = residueTransform p a.val f := by simp [z,onDisk,residueTransform]
          rw [hz,he]
          exact (map_dvd C (pow_dvd_pow (p : ℤ) hks)).trans (dvd_mul_right _ _)
        · intro t _
          exact ⟨z,by simp, t,by simp [z]⟩
      · have hl : 0 < k-s := by omega
        have hsum : (∑ b ∈ (reduction p q).roots.toFinset ∩ Finset.univ,
              (reduction p q).rootMultiplicity b) ≤ s := by
          simp only [Finset.inter_univ, ← count_roots, Multiset.toFinset_sum_count_eq]
          exact (card_roots' _).trans hd
        obtain ⟨V,hV,hAdm,hCov⟩ := ih (k-s) (by omega) q hq hl Finset.univ
        refine ⟨V.image (liftDisk p a.val),Finset.card_image_le.trans (hV.trans (hsum.trans hsμ)),?_,?_⟩
        · intro z hz
          obtain ⟨d,hdV,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hd0,hd1,_,u,hu⟩ := hAdm d hdV
          refine ⟨by simp [liftDisk],by change d.2+1 ≤ k; omega,?_,?_⟩
          · simp [liftDisk]
          · rw [on_lift,he,on_scalar,hu,← mul_assoc,← map_mul,← pow_add,Nat.add_sub_of_le (by omega : s ≤ k)]
            exact dvd_mul_right _ _
        · intro t ht
          have hv := congrArg (Polynomial.eval t) he
          simp only [residueTransform_eval,eval_mul,eval_C] at hv
          rw [hv] at ht
          have he' : k = s+(k-s) := by omega
          have ht' : (p : ℤ)^(k-s) ∣ q.eval t := by
            conv at ht => lhs; rw [he',pow_add]
            exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp ht
          obtain ⟨z,hz,hzt⟩ := hCov t (Finset.mem_univ _) ht'
          exact ⟨_,Finset.mem_image_of_mem _ hz,lift_mem p _ t z hzt⟩
    choose B hB using branch
    let B' (a : ZMod p) := if ha : a ∈ A then B a ha else ∅
    have hB' (a : ZMod p) (ha : a ∈ A) : B' a = B a ha := dif_pos ha
    refine ⟨A.biUnion B',Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun a ha => ?_)),?_,?_⟩
    · rw [hB' a ha]; exact (hB a ha).1
    · intro z hz
      obtain ⟨a,ha,hz⟩ := Finset.mem_biUnion.mp hz
      rw [hB' a ha] at hz
      obtain ⟨h1,h2,h3,h4⟩ := (hB a ha).2.1 z hz
      exact ⟨h1,h2,h3.symm ▸ (Finset.mem_inter.mp ha).2,h4⟩
    · intro x hW hx
      let a : ZMod p := x
      have root : g.IsRoot a := by
        have hpx : (p : ℤ) ∣ f.eval x :=
          (dvd_pow_self _ (Nat.ne_of_gt hk)).trans hx
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpx
        simpa [Polynomial.IsRoot,g,reduction,a] using hz
      have ha : a ∈ A := Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hf).mpr root),hW⟩
      have hmod : ((a.val : ℤ) : ZMod p) = (x : ZMod p) := by simp [a]
      obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod
      have he : x = (a.val : ℤ)+p*t := by linarith
      obtain ⟨z,hz,hxz⟩ := (hB a ha).2.2 t (he ▸ hx)
      exact ⟨z,Finset.mem_biUnion.mpr ⟨a,ha,(hB' a ha).symm ▸ hz⟩,he.symm ▸ hxz⟩

/-- The whole polynomial vanishes coefficientwise modulo p^k on every selected
disk. All integer roots modulo p^k lie on them, even at discriminant primes. -/
theorem affine_prime_power_classes (p : ℕ) [hp : Fact p.Prime] (f : Polynomial ℤ)
    (hf : reduction p f ≠ 0) (k : ℕ) (hk : 0 < k) :
    ∃ U : Finset (ℤ × ℕ), U.card ≤ (reduction p f).natDegree ∧
      (∀ z ∈ U, 0 < z.2 ∧ z.2 ≤ k ∧ C ((p : ℤ)^k) ∣ onDisk p z f) ∧
      ∀ x : ℤ, (p : ℤ)^k ∣ f.eval x ↔ ∃ z ∈ U, inDisk p z x := by
  classical
  obtain ⟨U,hc,ha,hcover⟩ := affine_prime_power_classes_on p f hf k hk Finset.univ
  simp only [Finset.inter_univ, ← count_roots, Multiset.toFinset_sum_count_eq] at hc
  refine ⟨U,hc.trans (card_roots' _),fun z hz => ⟨(ha z hz).1,(ha z hz).2.1,(ha z hz).2.2.2⟩,?_⟩
  intro x
  refine ⟨hcover x (Finset.mem_univ _),?_⟩
  rintro ⟨z,hz,t,rfl⟩
  obtain ⟨q,hq⟩ := (ha z hz).2.2.2
  refine ⟨q.eval t,?_⟩
  simpa only [onDisk_eval,eval_mul,eval_C] using congrArg (Polynomial.eval t) hq

end
end E365Global.Stewart
