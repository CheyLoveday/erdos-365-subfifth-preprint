import E365Global.StewartPrimeClasses
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Units

/-! The affine and infinity charts share one degree budget. Their classes
cover the original primitive integer pairs and preserve integral divisibility. -/
namespace E365Global.Stewart
open Polynomial
noncomputable section
set_option autoImplicit false

def binaryValue (f : Polynomial ℤ) (d : ℕ) (x y : ℤ) : ℤ :=
  MvPolynomial.eval ![x,y] (f.homogenize d)

private theorem reflect_homogenize (f : Polynomial ℤ) (n : ℕ) :
    (f.reflect n).homogenize n = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (f.homogenize n) := by
  induction f using Polynomial.induction_on' with
  | add u v hu hv => simp [hu,hv]
  | monomial k c =>
    simp only [← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow]
    rcases le_or_gt k n with hk | hk
    · rw [revAt_le hk]
      simp only [homogenize_C_mul, homogenize_X_pow hk,
        homogenize_X_pow (Nat.sub_le n k), Nat.sub_sub_self hk,
        map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · rw [revAt_eq_self_of_lt hk]
      simp only [C_mul_X_pow_eq_monomial,homogenize_monomial_of_lt hk,map_zero]

theorem binaryValue_reflect (f : Polynomial ℤ) (d : ℕ) (x y : ℤ) :
    binaryValue (f.reflect d) d y x = binaryValue f d x y := by
  unfold binaryValue
  rw [reflect_homogenize,MvPolynomial.eval_rename]
  have he : (![y,x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = (![x,y] : Fin 2 → ℤ) := by
    funext i
    fin_cases i <;> simp [Function.comp]
  rw [he]

private theorem eval_homogenize_multiple {R : Type*} [CommRing R] (f : Polynomial ℤ)
    (d : ℕ) (hd : f.natDegree ≤ d) (t y : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![t*y,y] (f.homogenize d) =
      f.eval₂ (Int.castRingHom R) t * y^d := by
  apply Polynomial.induction_with_natDegree_le
    (fun F : Polynomial ℤ => MvPolynomial.eval₂ (Int.castRingHom R) ![t*y,y] (F.homogenize d) =
      F.eval₂ (Int.castRingHom R) t * y^d) d
  · simp
  · intro i c _ hi
    rw [homogenize_C_mul,homogenize_X_pow hi]
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C,MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_X,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,mul_pow]
    rw [show y^d = y^i*y^(d-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
    ring
  · intro a b _ _ ha hb
    simp only [homogenize_add,MvPolynomial.eval₂_add,eval₂_add,ha,hb,add_mul]
  · exact hd

private theorem cast_binaryValue {R : Type*} [CommRing R] (f : Polynomial ℤ)
    (d : ℕ) (x y : ℤ) : ((binaryValue f d x y : ℤ) : R) =
      MvPolynomial.eval₂ (Int.castRingHom R) ![(x:R),y] (f.homogenize d) := by
  have h := MvPolynomial.hom_eval₂ (f.homogenize d) (RingHom.id ℤ) (Int.castRingHom R) (![x,y] : Fin 2 → ℤ)
  have he : (fun i => ((![x,y] : Fin 2 → ℤ) i : R))=(![(x:R),y] : Fin 2 → R) := by
    ext i; fin_cases i <;> rfl
  change _ = MvPolynomial.eval₂ (Int.castRingHom R) (fun i => ((![x,y] : Fin 2 → ℤ) i : R)) _ at h
  rw [he] at h
  exact h

private theorem integer_slope (p k : ℕ) [hp : Fact p.Prime] (x y : ℤ) (hy : ¬ (p : ℤ) ∣ y) :
    ∃ t : ℤ, (p : ℤ)^k ∣ x-t*y := by
  have hc : IsCoprime (p : ℤ) y := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hy
  obtain ⟨A,B,h⟩ := hc.pow_left (m := k)
  exact ⟨B*x,A*x,by linear_combination -x*h⟩

private theorem slope_root (p k : ℕ) [hp : Fact p.Prime] (f : Polynomial ℤ) (d : ℕ)
    (hd : f.natDegree ≤ d) (x y t : ℤ) (hy : ¬ (p : ℤ) ∣ y)
    (hh : (p : ℤ)^k ∣ binaryValue f d x y) (ht : (p : ℤ)^k ∣ x - t*y) :
    (p : ℤ)^k ∣ f.eval t := by
  let K := ZMod (p^k)
  have cv (a : ℤ) : (a : K)=0 ↔ (p : ℤ)^k ∣ a := by
    simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd a (p^k))
  have hx : (x:K) = (t:K)*(y:K) := by
    apply sub_eq_zero.mp
    change (Int.castRingHom K) x - (Int.castRingHom K) t*(Int.castRingHom K) y = 0
    rw [← map_mul,← map_sub]
    exact (cv _).mpr ht
  have hv := (cv _).mpr hh
  rw [cast_binaryValue,hx,eval_homogenize_multiple f d hd] at hv
  have hc : IsCoprime (p : ℤ) y := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr hy
  have hu : IsUnit (y : K) := (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr (by
    simpa only [Nat.cast_pow] using hc.pow_left (m := k))
  have hz := (hu.pow d).mul_left_eq_zero.mp hv
  apply (cv _).mp
  rw [← Polynomial.eval_map, show (t : K) = (Int.castRingHom K) t from rfl, Polynomial.eval_map_apply] at hz
  exact hz

def diskChart (f : Polynomial ℤ) (d : ℕ) (back : Bool) : Polynomial ℤ :=
  if back then f.reflect d else f

/-- A slope class in one of the two charts lifts to an integral lattice. -/
def inProjectiveDisk (p : ℕ) (b : Bool × (ℤ × ℕ)) (x y : ℤ) : Prop :=
  let num := if b.1 then y else x
  let den := if b.1 then x else y
  ¬ (p : ℤ) ∣ den ∧ (p : ℤ)^b.2.2 ∣ num - b.2.1*den

theorem projective_prime_power_classes (p : ℕ) [hp : Fact p.Prime] (f : Polynomial ℤ)
    (d : ℕ) (hd : f.natDegree ≤ d) (hf : reduction p f ≠ 0) (k : ℕ) (hk : 0 < k) :
    ∃ U : Finset (Bool × (ℤ × ℕ)), U.card ≤ d ∧
      (∀ b ∈ U, 0 < b.2.2 ∧ b.2.2 ≤ k ∧
        C ((p : ℤ)^k) ∣ onDisk p b.2 (diskChart f d b.1)) ∧
      ∀ x y : ℤ, IsCoprime x y → (p : ℤ)^k ∣ binaryValue f d x y →
        ∃ b ∈ U, inProjectiveDisk p b x y := by
  classical
  let g := reduction p f
  let rev := f.reflect d
  have hgd : g.natDegree ≤ d := (natDegree_map_le).trans hd
  have hrev : reduction p rev = g.reflect d := (reflect_map _ f d).symm
  have hrn : reduction p rev ≠ 0 := by rw [hrev]; exact fun h => hf (reflect_eq_zero_iff.mp h)
  have hrdeg : rev.natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hd)
  have hinf : (reduction p rev).rootMultiplicity 0 ≤ d-g.natDegree := by
    rw [hrev,rootMultiplicity_eq_natTrailingDegree']
    apply natTrailingDegree_le_of_ne_zero
    rw [coeff_reflect,revAt_le (Nat.sub_le d _),Nat.sub_sub_self hgd]
    exact leadingCoeff_ne_zero.mpr hf
  obtain ⟨L,hL,hAdm,hCov⟩ := affine_prime_power_classes p f hf k hk
  obtain ⟨R,hR,hAdr,hCor⟩ := affine_prime_power_classes_on p rev hrn k hk {0}
  have hR' : R.card ≤ d-g.natDegree := by
    by_cases hr : (0 : ZMod p) ∈ (reduction p rev).roots.toFinset
    · simpa [hr] using hR.trans (show (∑ a ∈ (reduction p rev).roots.toFinset ∩ {0},
          (reduction p rev).rootMultiplicity a) ≤ d-g.natDegree by simpa [hr] using hinf)
    · simpa [hr] using hR.trans (show (∑ a ∈ (reduction p rev).roots.toFinset ∩ {0},
          (reduction p rev).rootMultiplicity a) ≤ d-g.natDegree by simp [hr])
  let U := L.image (Prod.mk false) ∪ R.image (Prod.mk true)
  refine ⟨U,?_,?_,?_⟩
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
      ((Nat.add_le_add hL hR').trans (by change g.natDegree+(d-g.natDegree) ≤ d; omega)))
  · intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact hAdm z hz
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact ⟨(hAdr z hz).1,(hAdr z hz).2.1,(hAdr z hz).2.2.2⟩
  · intro x y hxy hh
    have lift (x y t : ℤ) (z : ℤ × ℕ) (hm : z.2 ≤ k)
        (h : (p : ℤ)^k ∣ x-t*y) (htu : inDisk p z t) : (p : ℤ)^z.2 ∣ x-z.1*y := by
      obtain ⟨u,hu⟩ := htu
      have h1 := (pow_dvd_pow (p : ℤ) hm).trans h
      have h2 : (p : ℤ)^z.2 ∣ (t-z.1)*y := ⟨u*y,by rw [hu]; ring⟩
      convert dvd_add h1 h2 using 1 <;> ring
    by_cases hy : (p : ℤ) ∣ y
    · have hx : ¬ (p : ℤ) ∣ x := fun hx => (Nat.prime_iff_prime_int.mp hp.out).not_isUnit
          (hxy.isUnit_of_dvd' hx hy)
      obtain ⟨t,ht⟩ := integer_slope p k y x hx
      have ht0 : (t : ZMod p) = 0 := by
        have hv : (p : ℤ) ∣ y-t*x := (dvd_pow_self _ hk.ne').trans ht
        have htx : (p : ℤ) ∣ t*x := by simpa using dvd_sub hy hv
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          ((Nat.prime_iff_prime_int.mp hp.out).dvd_mul.mp htx |>.resolve_right hx)
      have hval : (p : ℤ)^k ∣ binaryValue rev d y x := by simpa only [rev,binaryValue_reflect] using hh
      obtain ⟨z,hz,hzt⟩ := hCor t (Finset.mem_singleton.mpr ht0) (slope_root p k rev d hrdeg y x t hx hval ht)
      exact ⟨(true,z),Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz),hx,lift y x t z (hAdr z hz).2.1 ht hzt⟩
    · obtain ⟨t,ht⟩ := integer_slope p k x y hy
      obtain ⟨z,hz,hzt⟩ := (hCov t).mp (slope_root p k f d hd x y t hy hh ht)
      exact ⟨(false,z),Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz),hy,lift x y t z (hAdm z hz).2.1 ht hzt⟩

end
end E365Global.Stewart
