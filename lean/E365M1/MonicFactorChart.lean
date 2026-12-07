import E365M1.FactorLinearization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The local coefficient chart for a cluster of multiplicity `m`.
The cofactor is represented with a degree bound, which permits degree drops. -/
namespace E365M1
open Polynomial Filter
open scoped Topology

noncomputable section

abbrev Coefficients (n : ℕ) := Fin n → ℂ

/-- Truncation to the first `n` coefficients. -/
def coefficients (n : ℕ) : Polynomial ℂ →ₗ[ℂ] Coefficients n where
  toFun f i := f.coeff i
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

/-- Recover the unique polynomial of degree less than `n` with these coefficients. -/
def coefficientPolynomial (n : ℕ) : Coefficients n →ₗ[ℂ] Polynomial ℂ :=
  (degreeLT ℂ n).subtype.comp (degreeLTEquiv ℂ n).symm.toLinearMap

@[simp] theorem coefficients_coefficientPolynomial (n : ℕ) (c : Coefficients n) :
    coefficients n (coefficientPolynomial n c) = c :=
  (degreeLTEquiv ℂ n).apply_symm_apply c

theorem coefficientPolynomial_natDegree_lt {n : ℕ} (hn : 0 < n) (c : Coefficients n) :
    (coefficientPolynomial n c).natDegree < n := by
  by_cases h : coefficientPolynomial n c = 0
  · simpa only [h, natDegree_zero]
  exact (natDegree_lt_iff_degree_lt h).mpr
    (mem_degreeLT.mp ((degreeLTEquiv ℂ n).symm c).prop)

theorem coefficientPolynomial_coefficients (n : ℕ) (f : Polynomial ℂ) (hf : f.natDegree < n) :
    coefficientPolynomial n (coefficients n f) = f := by
  let f' : degreeLT ℂ n := ⟨f, mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast hf))⟩
  exact congrArg Subtype.val ((degreeLTEquiv ℂ n).symm_apply_apply f')

def coefficientProduct (i j k : ℕ) : Coefficients i →L[ℂ] Coefficients j →L[ℂ] Coefficients k :=
  let bilinear := LinearMap.mk₂ ℂ
    (fun (u : Coefficients i) (v : Coefficients j) =>
      coefficients k (coefficientPolynomial i u * coefficientPolynomial j v))
    (by intro u u' v; simp only [map_add, add_mul])
    (by intro c u v; simp only [map_smul, smul_mul_assoc])
    (by intro u v v'; simp only [map_add, mul_add])
    (by intro c u v; simp only [map_smul, mul_smul_comm])
  let toContinuous := (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Coefficients j)
    (F' := Coefficients k)).toLinearMap
  (toContinuous.comp bilinear).toContinuousLinearMap

@[simp] theorem coefficientProduct_apply (i j k : ℕ) (u : Coefficients i) (v : Coefficients j) :
    coefficientProduct i j k u v =
      coefficients k (coefficientPolynomial i u * coefficientPolynomial j v) := rfl

private def monicTerm (m b : ℕ) : Coefficients (b + 1) →L[ℂ] Coefficients (m + b + 1) :=
  coefficientProduct (m + 1) (b + 1) (m + b + 1) (coefficients (m + 1) (X ^ m))

@[simp] private theorem monicTerm_apply (m b : ℕ) (v : Coefficients (b + 1)) :
    monicTerm m b v = coefficients (m + b + 1) (X ^ m * coefficientPolynomial (b + 1) v) := by
  simp [monicTerm, coefficientPolynomial_coefficients, natDegree_X_pow]

private def monicProduct (m b : ℕ) (p : Coefficients m × Coefficients (b + 1)) :
    Coefficients (m + b + 1) :=
  monicTerm m b p.2 + coefficientProduct m (b + 1) (m + b + 1) p.1 p.2

private theorem monicProduct_eq (m b : ℕ) (p : Coefficients m × Coefficients (b + 1)) :
    monicProduct m b p = coefficients (m + b + 1)
      ((X ^ m + coefficientPolynomial m p.1) * coefficientPolynomial (b + 1) p.2) := by
  simp [monicProduct, add_mul]

private def seedDerivative (m b : ℕ) (Q : Polynomial ℂ) :
    (Coefficients m × Coefficients (b + 1)) →L[ℂ] Coefficients (m + b + 1) :=
  (monicTerm m b).comp (ContinuousLinearMap.snd ℂ _ _) +
    (coefficientProduct m (b + 1) (m + b + 1)).isBoundedBilinearMap.deriv
      (0, coefficients (b + 1) Q)

private theorem seedDerivative_apply (m b : ℕ) (Q : Polynomial ℂ) (hQ : Q.natDegree ≤ b)
    (p : Coefficients m × Coefficients (b + 1)) :
    seedDerivative m b Q p = coefficients (m + b + 1)
      (coefficientPolynomial m p.1 * Q + X ^ m * coefficientPolynomial (b + 1) p.2) := by
  have hQ' : Q.natDegree < b + 1 := Nat.lt_succ_of_le hQ
  simp [seedDerivative, coefficientPolynomial_coefficients _ _ hQ', add_comm]

private theorem seedDerivative_bijective (m b : ℕ) (hm : 0 < m) (Q : Polynomial ℂ)
    (hQ : Q.natDegree ≤ b) (hQ0 : Q.eval 0 ≠ 0) : Function.Bijective (seedDerivative m b Q) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro c
  let T := coefficientPolynomial (m + b + 1) c
  have hT : T.natDegree ≤ m + b := Nat.le_of_lt_succ
    (coefficientPolynomial_natDegree_lt (Nat.succ_pos _) c)
  obtain ⟨⟨U,V⟩, ⟨hU,hV,hUV⟩, hunique⟩ := seed_factor_linearization Q T m b hm hQ hQ0 hT
  let p := (coefficients m U, coefficients (b + 1) V)
  have hp : seedDerivative m b Q p = c := by
    rw [seedDerivative_apply _ _ _ hQ]
    change coefficients (m + b + 1)
      (coefficientPolynomial m (coefficients m U) * Q +
        X ^ m * coefficientPolynomial (b + 1) (coefficients (b + 1) V)) = c
    rw [coefficientPolynomial_coefficients _ _ hU,
      coefficientPolynomial_coefficients _ _ (Nat.lt_succ_of_le hV), hUV]
    exact coefficients_coefficientPolynomial _ c
  refine ⟨p, hp, ?_⟩
  intro q hq
  let U' := coefficientPolynomial m q.1
  let V' := coefficientPolynomial (b + 1) q.2
  have hU' : U'.natDegree < m := coefficientPolynomial_natDegree_lt hm _
  have hV' : V'.natDegree ≤ b := Nat.le_of_lt_succ
    (coefficientPolynomial_natDegree_lt (Nat.succ_pos _) _)
  have hsum : (U' * Q + X ^ m * V').natDegree < m + b + 1 := by
    apply Nat.lt_succ_of_le
    have hUQ : (U' * Q).natDegree ≤ m + b := natDegree_mul_le_of_le hU'.le hQ
    have hXV : (X ^ m * V').natDegree ≤ m + b :=
      natDegree_mul_le_of_le (by simp [natDegree_X_pow]) hV'
    exact (natDegree_add_le_of_le hUQ hXV).trans (max_le le_rfl le_rfl)
  have hcoef : coefficients (m + b + 1) (U' * Q + X ^ m * V') = c :=
    (seedDerivative_apply _ _ _ hQ q).symm.trans hq
  have hfact : U' * Q + X ^ m * V' = T := by
    rw [← coefficientPolynomial_coefficients _ _ hsum, hcoef]
  have he := hunique (U', V') ⟨hU', hV', hfact⟩
  apply Prod.ext
  · have hh := congrArg (fun uv : Polynomial ℂ × Polynomial ℂ => coefficients m uv.1) he
    simpa [U', p] using hh
  · have hh := congrArg (fun uv : Polynomial ℂ × Polynomial ℂ => coefficients (b + 1) uv.2) he
    simpa [V', p] using hh

/-- Near `X^m Q`, the monic factor of degree `m` and the bounded-degree
cofactor vary analytically in the coefficients, including at repeated roots. -/
def AnalyticMonicFactorAtSeed : Prop :=
  ∀ (m b : ℕ) (hm : 0 < m) (Q : Polynomial ℂ)
    (hQ : Q.natDegree ≤ b) (hQ0 : Q.eval 0 ≠ 0),
    let C := coefficients (m + b + 1) (X ^ m * Q)
    ∃ f : Coefficients (m + b + 1) → Coefficients m × Coefficients (b + 1),
      AnalyticAt ℂ f C ∧ f C = (0, coefficients (b + 1) Q) ∧
      ∀ᶠ y in 𝓝 C,
        (X ^ m + coefficientPolynomial m (f y).1) *
          coefficientPolynomial (b + 1) (f y).2 = coefficientPolynomial (m + b + 1) y

theorem analytic_monic_factor_at_seed : AnalyticMonicFactorAtSeed := by
  intro m b hm Q hQ hQ0 center
  let seed : Coefficients m × Coefficients (b + 1) := (0, coefficients (b + 1) Q)
  let D := seedDerivative m b Q
  let e := (LinearEquiv.ofBijective D.toLinearMap (seedDerivative_bijective m b hm Q hQ hQ0))
    |>.toContinuousLinearEquiv
  have he : (e : _ →L[ℂ] _) = D := by
    apply ContinuousLinearMap.ext
    intro p
    rfl
  have hd₁ := ((monicTerm m b).comp (ContinuousLinearMap.snd ℂ _ _)).hasStrictFDerivAt (x := seed)
  have hd₂ := (coefficientProduct m (b + 1) (m + b + 1)).isBoundedBilinearMap.hasStrictFDerivAt seed
  have hd : HasStrictFDerivAt (monicProduct m b) (e : _ →L[ℂ] _) seed := by
    rw [he]
    exact hd₁.add hd₂
  have ha : AnalyticAt ℂ (monicProduct m b) seed :=
    (((monicTerm m b).comp (ContinuousLinearMap.snd ℂ _ _)).analyticAt seed).add
      ((coefficientProduct m (b + 1) (m + b + 1)).analyticAt_bilinear seed)
  have hcenter : monicProduct m b seed = center := by
    simp [monicProduct_eq, seed, center, coefficientPolynomial_coefficients _ _ (Nat.lt_succ_of_le hQ)]
  let factors := hd.localInverse (monicProduct m b) e seed
  have hana : AnalyticAt ℂ factors (monicProduct m b seed) := by
    apply (hd.toOpenPartialHomeomorph (monicProduct m b)).analyticAt_symm' (i := e)
      hd.mem_toOpenPartialHomeomorph_source
    · simpa only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using ha
    · simpa only [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using hd.hasFDerivAt.fderiv
  refine ⟨factors, hcenter ▸ hana, ?_, ?_⟩
  · rw [← hcenter]
    exact hd.localInverse_apply_image
  · rw [← hcenter]
    filter_upwards [hd.eventually_right_inverse] with c hc
    change monicProduct m b (factors c) = c at hc
    rw [monicProduct_eq] at hc
    have hP : (X ^ m + coefficientPolynomial m (factors c).1 : Polynomial ℂ).natDegree ≤ m :=
      (natDegree_add_le_of_le (by simp [natDegree_X_pow] :
        ((X : Polynomial ℂ)^m).natDegree ≤ m)
        (coefficientPolynomial_natDegree_lt hm (factors c).1).le).trans (max_le le_rfl le_rfl)
    have hV : (coefficientPolynomial (b + 1) (factors c).2).natDegree ≤ b :=
      Nat.le_of_lt_succ (coefficientPolynomial_natDegree_lt (Nat.succ_pos _) _)
    rw [← coefficientPolynomial_coefficients _ _ (Nat.lt_succ_of_le
      (natDegree_mul_le_of_le hP hV)), hc]

end
end E365M1
