import E365M1.Source
import PaperTargets.FactorInventory
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic

/-! The kernel of F ↦ F(w²,w³), and nonvanishing for an integral factor
occupied by an original oriented source. No assumption on the degree of the
restriction is made. -/
namespace E365Global
open MvPolynomial P0365Subquarter
noncomputable section

def cuspEquation {k : Type*} [CommRing k] : MvPolynomial (Fin 2) k :=
  X 1^2 - X 0^3

def cuspRestriction {k : Type*} [CommRing k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  eval₂Hom Polynomial.C ![Polynomial.X^2, Polynomial.X^3]

private def normalMonomial {k : Type*} [CommRing k] (n : ℕ) : MvPolynomial (Fin 2) k :=
  if n % 2 = 0 then X 0^(n/2) else X 0^((n-3)/2)*X 1

private def normalForm {k : Type*} [CommRing k] (p : Polynomial k) : MvPolynomial (Fin 2) k :=
  p.sum fun n a => C a * normalMonomial n

theorem restrict_monomial {k : Type*} [CommRing k] (e : Fin 2 →₀ ℕ) (a : k) :
    cuspRestriction (monomial e a) = Polynomial.monomial (2*e 0+3*e 1) a := by
  rw [cuspRestriction, eval₂Hom_monomial, e.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← pow_mul, ← pow_add, Polynomial.C_mul_X_pow_eq_monomial]

theorem cuspRestriction_degree {k : Type*} [CommRing k] (F : MvPolynomial (Fin 2) k)
    (r q : ℕ) (h : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q) :
    (cuspRestriction F).natDegree ≤ 2*r+3*q := by
  classical
  have he := congrArg cuspRestriction (MvPolynomial.as_sum F)
  rw [map_sum] at he
  rw [he]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he'
  rw [restrict_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans (by obtain ⟨_, _⟩ := h e he'; omega)

private theorem normalForm_add {k : Type*} [CommRing k] (a b : Polynomial k) :
    normalForm (a+b) = normalForm a + normalForm b := by
  exact Polynomial.sum_add_index a b _ (by simp) (by intros; simp [add_mul])

private theorem normal_congruent {k : Type*} [CommRing k] (i j : ℕ) :
    (cuspEquation : MvPolynomial (Fin 2) k) ∣ X 0^i*X 1^j - normalMonomial (2*i+3*j) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · have he : (2*i+3*(2*m))%2 = 0 := by omega
    have hn : (2*i+3*(2*m))/2 = i+3*m := by omega
    rw [normalMonomial, if_pos he, hn, pow_add (X 0) i, pow_mul (X 1) 2, pow_mul (X 0) 3, ← mul_sub]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X 1^2) (X 0^3) m) _
  · have he : (2*i+3*(2*m+1))%2 ≠ 0 := by omega
    have hn : (2*i+3*(2*m+1)-3)/2 = i+3*m := by omega
    rw [normalMonomial, if_neg he, hn, pow_succ (X 1), pow_add (X 0) i,
      pow_mul (X 1) 2, pow_mul (X 0) 3]
    have hd := dvd_mul_of_dvd_right
      (sub_dvd_pow_sub_pow ((X 1 : MvPolynomial (Fin 2) k)^2) (X 0^3) m) (X 0^i*X 1)
    change X 1^2 - X 0^3 ∣ _
    convert hd using 1 <;> ring

private theorem normalForm_restriction {k : Type*} [CommRing k] (F : MvPolynomial (Fin 2) k) :
    cuspEquation ∣ F - normalForm (cuspRestriction F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial d a =>
    have hn : normalForm (Polynomial.monomial (2*d 0+3*d 1) a) =
        C a * normalMonomial (2*d 0+3*d 1) := by simp [normalForm]
    rw [restrict_monomial, hn, MvPolynomial.monomial_eq, d.prod_fintype _ (fun _ => pow_zero _),
      Fin.prod_univ_two, ← mul_sub]
    exact dvd_mul_of_dvd_right (normal_congruent (d 0) (d 1)) _
  | add f g hf hg =>
    rw [map_add, normalForm_add]
    convert dvd_add hf hg using 1 <;> ring

theorem cuspRestriction_eq_zero_iff {k : Type*} [CommRing k] (F : MvPolynomial (Fin 2) k) :
    cuspRestriction F = 0 ↔ cuspEquation ∣ F := by
  constructor
  · intro h
    simpa [h, normalForm] using normalForm_restriction F
  · rintro ⟨G, rfl⟩
    have he : cuspRestriction (cuspEquation : MvPolynomial (Fin 2) k) = 0 := by
      simp [cuspEquation, cuspRestriction, ← pow_mul]
    rw [map_mul, he, zero_mul]

/-- The integrality and nonvanishing needed before homogenizing at the
nominal degree. The source, its orientation and its occupied factor are shared. -/
theorem occupied_cuspRestriction_ne_zero (n b d u v : ℕ) (η : ℤ)
    (hs : E365M1.OrientedSource n b d u v η) (F : SourcePolynomial)
    (hirr : Irreducible (coarseRationalPolynomial F))
    (hF : polynomialValue F (sourcePoint b d u v) = 0) :
    cuspRestriction F ≠ 0 := by
  intro hz
  obtain ⟨G, hG⟩ := (cuspRestriction_eq_zero_iff F).1 hz
  let φ := MvPolynomial.map (σ := Fin 2) (Int.castRingHom ℚ)
  have hm : φ cuspEquation = (cuspEquation : MvPolynomial (Fin 2) ℚ) := by simp [φ, cuspEquation]
  have hfactor : coarseRationalPolynomial F = cuspEquation * φ G := by
    change φ F = _
    rw [hG, map_mul, hm]
  have hnu : ¬ IsUnit (cuspEquation : MvPolynomial (Fin 2) ℚ) := by
    intro h
    have he := h.map (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ)))
    simpa [cuspEquation] using he
  have hu := (hirr.isUnit_or_isUnit hfactor).resolve_left hnu
  let evalAt := MvPolynomial.eval (sourcePoint b d u v)
  have hunit : evalAt (φ G) ≠ 0 := (hu.map evalAt).ne_zero
  have heval : evalAt (coarseRationalPolynomial F) = 0 := by
    simpa only [evalAt, coarseRationalPolynomial, MvPolynomial.eval_map, polynomialValue] using hF
  rw [hfactor, map_mul] at heval
  have he := (mul_eq_zero.mp heval).resolve_right hunit
  have hzero : ((v : ℚ)/u)^2-((b : ℚ)/d)^3 = 0 := by simpa [evalAt, cuspEquation, sourcePoint] using he
  rw [E365M1.oriented_ratio_error n b d u v η hs] at hzero
  have hd : 0 < d := hs.elim (fun hp => hp.2.2.1) (fun hp => hp.2.1)
  have hu' : 0 < u := hs.elim (fun hp => hp.2.2.2.1) (fun hp => hp.2.2.2.2.1)
  have hη : η ≠ 0 := hs.elim (fun h => by rw [h.1]; decide) (fun h => by rw [h.1]; decide)
  have hηq : (η : ℚ) ≠ 0 := by exact_mod_cast hη
  exact (div_ne_zero hηq (by positivity)) hzero

end
end E365Global
