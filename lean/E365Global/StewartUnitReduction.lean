import E365Global.StewartUnitTransform
import E365M1.StewartInput
import Mathlib.Data.Nat.Factorization.Induction

/-! Full-divisor descent. At each distinct prime, pass through at most d
integral lattices. Each occupied lattice carries a primitive point on the
normalized form at the signed quotient level. -/
namespace E365Global.Stewart
open Polynomial P0365Subquarter
noncomputable section
set_option autoImplicit false

/-- The source and the new binary form have the same projective roots after
an invertible rational linear change and a nonzero rational scalar. The
integral witness below records its value at every ordered integer point. -/
def fromSource (f q : Polynomial ℤ) (d : ℕ) : Prop :=
  ∃ a b c e t : ℤ, a*e-b*c ≠ 0 ∧ t ≠ 0 ∧ ∀ x y : ℤ,
    binaryValue f d (a*x+b*y) (c*x+e*y) = t*binaryValue q d x y

theorem fromSource_refl (f : Polynomial ℤ) (d : ℕ) : fromSource f f d :=
  ⟨1,0,0,1,1,by norm_num,one_ne_zero,by simp⟩

theorem fromSource_trans {f g q : Polynomial ℤ} {d : ℕ}
    (hf : fromSource f g d) (hg : fromSource g q d) : fromSource f q d := by
  obtain ⟨a,b,c,e,t,hA,ht,hf⟩ := hf
  obtain ⟨u,v,w,z,s,hB,hs,hg⟩ := hg
  refine ⟨a*u+b*w,a*v+b*z,c*u+e*w,c*v+e*z,t*s,?_,mul_ne_zero ht hs,?_⟩
  · convert mul_ne_zero hA hB using 1 <;> ring
  · intro x y
    convert (hf (u*x+v*y) (w*x+z*y)).trans (congrArg (t*·) (hg x y)) using 1 <;> ring_nf

private theorem lift_fromSource {f q : Polynomial ℤ} {p d : ℕ} (hp : p.Prime) (k : ℕ)
    (b : Bool × (ℤ × ℕ)) (h : ∀ w : ℤ × ℤ, binaryValue f d (chartLift p b w).1 (chartLift p b w).2 =
      (p : ℤ)^k*binaryValue q d w.1 w.2) : fromSource f q d := by
  have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases b with ⟨b,z⟩; cases b
  · refine ⟨(p:ℤ)^z.2,z.1,0,1,(p:ℤ)^k,by simpa using pow_ne_zero z.2 hpz,pow_ne_zero _ hpz,?_⟩
    intro x y
    simpa [chartLift,add_comm] using h (x,y)
  · refine ⟨0,1,(p:ℤ)^z.2,z.1,(p:ℤ)^k,by simpa using pow_ne_zero z.2 hpz,pow_ne_zero _ hpz,?_⟩
    intro x y
    simpa [chartLift,add_comm] using h (x,y)

/-- The remaining height estimate at unit levels on regular binary forms.
An original full-degree separable form witnesses regularity of every
integral transform, including charts whose affine degree drops. -/
def signedUnitBound : Prop :=
  ∀ f : Polynomial ℤ, binaryContent (f.homogenize f.natDegree) = 1 →
    (rationalPolynomial f).Separable → 3 ≤ f.natDegree → f.natDegree ≤ 17 →
    ∀ q : Polynomial ℤ, q.natDegree ≤ f.natDegree → fromSource f q f.natDegree →
    ∀ σ : ℤ, (σ=1 ∨ σ= -1) → ∀ S : Finset (ℤ × ℤ),
      (∀ z ∈ S, IsCoprime z.1 z.2 ∧ binaryValue q f.natDegree z.1 z.2 = σ) →
      S.card ≤ 2800*f.natDegree

private theorem primitive_reduction (f : Polynomial ℤ) (d : ℕ)
    (hc : binaryContent (f.homogenize d) = 1) (p : ℕ) (hp : p.Prime) :
    reduction p f ≠ 0 := by
  intro hz
  have hdiv : C (p:ℤ) ∣ f := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hi := congrArg (fun g : Polynomial (ZMod p) => g.coeff i) hz
    simpa [reduction] using hi
  obtain ⟨q,hq⟩ := hdiv
  have hp1 : p ∣ binaryContent (f.homogenize d) := by
    apply Finset.dvd_gcd_iff.mpr
    intro e _
    rw [hq,homogenize_C_mul,MvPolynomial.coeff_C_mul]
    exact Int.natCast_dvd.mp (dvd_mul_right (p:ℤ) _)
  rw [hc] at hp1
  exact hp.not_dvd_one hp1

private theorem class_image_bound {α β : Type} [DecidableEq β] (S : Finset α)
    (ok : β → Prop) (lift : β → α) (K : ℕ)
    (hw : ∀ x ∈ S, ∃ y, ok y ∧ lift y=x)
    (hcount : ∀ T : Finset β, (∀ y ∈ T, ok y) → T.card ≤ K) : S.card ≤ K := by
  classical
  choose f hf using hw
  let T := S.attach.image (fun x => f x.val x.property)
  have hs : S ⊆ T.image lift := by
    intro x hx
    let a : {x // x ∈ S} := ⟨x,hx⟩
    exact Finset.mem_image.mpr ⟨f x hx,Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩,(hf x hx).2⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (hcount T (by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hf x.val x.property).1)))

/-- Descend on the distinct prime powers of a positive level. The original
form, both signs, and the fixed homogeneous degree persist through descent. -/
private theorem signed_descent (f : Polynomial ℤ) (d K : ℕ)
    (unit : ∀ q : Polynomial ℤ, q.natDegree ≤ d → fromSource f q d →
      ∀ σ : ℤ, (σ=1 ∨ σ= -1) → ∀ S : Finset (ℤ × ℤ),
      (∀ z ∈ S, IsCoprime z.1 z.2 ∧ binaryValue q d z.1 z.2=σ) → S.card ≤ K) (a : ℕ) :
    a ≠ 0 → ∀ q : Polynomial ℤ, q.natDegree ≤ d → fromSource f q d →
      (∀ r : ℕ, r.Prime → r ∣ a → reduction r q ≠ 0) →
      ∀ σ : ℤ, (σ=1 ∨ σ= -1) → ∀ S : Finset (ℤ × ℤ),
      (∀ z ∈ S, IsCoprime z.1 z.2 ∧ binaryValue q d z.1 z.2=σ*(a:ℤ)) →
      S.card ≤ K*d^a.primeFactors.card := by
  classical
  induction a using Nat.recOnPrimePow with
  | zero => simp
  | one =>
    intro _ q hq horb _ σ hσ S hS
    simpa using unit q hq horb σ hσ S (by simpa using hS)
  | prime_pow_mul a p k hp hpa hk ih =>
    intro ha q hq horb hpr σ hσ S hS
    letI : Fact p.Prime := ⟨hp⟩
    have ha0 : a ≠ 0 := right_ne_zero_of_mul ha
    have hpn : reduction p q ≠ 0 := hpr p hp ((dvd_pow_self p hk.ne').trans (dvd_mul_right _ _))
    obtain ⟨U,hcard,hadm,hcover⟩ := projective_prime_power_classes p q d hq hpn k hk
    let T (b : Bool × (ℤ × ℕ)) := S.filter (fun z => inProjectiveDisk p b z.1 z.2)
    have cov : S ⊆ U.biUnion T := by
      intro z hz
      have hpdiv : (p:ℤ)^k ∣ binaryValue q d z.1 z.2 := by
        rw [(hS z hz).2]
        push_cast
        exact ⟨σ*a,by ring⟩
      obtain ⟨b,hb,hh⟩ := hcover _ _ (hS z hz).1 hpdiv
      exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hz,hh⟩⟩
    have hbnd (b : Bool × (ℤ × ℕ)) (hb : b ∈ U) : (T b).card ≤ K*d^a.primeFactors.card := by
      obtain ⟨g,hg,he,hn⟩ := normalized_class_form p k d q hq b (hadm b hb).2.2
      apply class_image_bound (T b) (fun w : ℤ × ℤ => IsCoprime w.1 w.2 ∧ binaryValue g d w.1 w.2=σ*(a:ℤ))
        (chartLift p b) _
      · intro z hz
        obtain ⟨hzS,hzB⟩ := Finset.mem_filter.mp hz
        obtain ⟨w,hw,hz⟩ := primitive_preimage p b z.1 z.2 (hS z hzS).1 hzB
        refine ⟨w,⟨hw,?_⟩,hz⟩
        have h := he w
        rw [hz,(hS z hzS).2] at h
        have hpz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        apply mul_left_cancel₀ (pow_ne_zero k hpz)
        push_cast at h
        linear_combination -h
      · refine ih ha0 g hg (fromSource_trans horb (lift_fromSource hp k b he)) ?_ σ hσ
        intro r hr hra
        exact hn r hr (fun e => hpa (e ▸ hra)) (hpr r hr (hra.trans (dvd_mul_left _ _)))
    have hω : (p^k*a).primeFactors.card = a.primeFactors.card+1 := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) ha0, Nat.primeFactors_pow _ hk.ne', hp.primeFactors,
        Finset.singleton_union, Finset.card_insert_of_notMem (fun h => hpa (Nat.dvd_of_mem_primeFactors h))]
    calc
      S.card ≤ ∑ b ∈ U, (T b).card := (Finset.card_le_card cov).trans Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ U, K*d^a.primeFactors.card := Finset.sum_le_sum hbnd
      _ = U.card*(K*d^a.primeFactors.card) := by simp
      _ ≤ d*(K*d^a.primeFactors.card) := Nat.mul_le_mul_right _ hcard
      _ = _ := by rw [hω,pow_succ]; ring

theorem stewart_of_signed_unit_bound (hUnit : signedUnitBound) : E365M1.StewartThroughSeventeen := by
  classical
  intro f hc hs hl hu h hh S hS
  let d := f.natDegree
  let σ : ℤ := if 0 < h then 1 else -1
  have hσ : σ=1 ∨ σ= -1 := by dsimp [σ]; split <;> simp
  have he : h=σ*(h.natAbs:ℤ) := by
    dsimp [σ]; rw [Int.natCast_natAbs]; split <;> rename_i hh'
    · rw [abs_of_pos hh',one_mul]
    · rw [abs_of_nonpos (le_of_not_gt hh')]; ring
  let coords (z : Fin 2 → ℤ) : ℤ × ℤ := (z 0,z 1)
  have hinj : Function.Injective coords := by
    intro z w e
    funext i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  have hcount := signed_descent f d (2800*d) (hUnit f hc hs hl hu) h.natAbs
    (by simpa using hh) f le_rfl (fromSource_refl _ _) (fun r hr _ => primitive_reduction f d hc r hr)
    σ hσ (S.image coords) (by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      have hz' : (![z 0,z 1] : Fin 2 → ℤ)=z := by funext i; fin_cases i <;> rfl
      exact ⟨(hS z hz).1,by simpa only [coords,binaryValue,hz'] using ((hS z hz).2.trans he)⟩)
  rw [Finset.card_image_of_injective _ hinj] at hcount
  simpa only [primeSupportCount,pow_add,pow_one,d,Nat.mul_assoc] using hcount

end
end E365Global.Stewart
