import E365M1.QuadraticSection
import PaperTargets.FactorInventory
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.FinCases

/-! Top cusp degree eight on the original integral bivariate factor gives
all three polynomial inputs of the fixed-denominator sieve. -/
namespace E365M1
open Polynomial P0365Subquarter
noncomputable section

def planeIndex (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

def planeCoefficients (F : SourcePolynomial) (i j : ℕ) : ℤ := F.coeff (planeIndex i j)

def planeAsQuadratic : MvPolynomial (Fin 2) ℂ ≃+* Polynomial (Polynomial ℂ) :=
  (((MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv ℂ 1)).toRingEquiv).trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv)

/-- The outer variable is t, the inner variable is s, and their
coefficients are exactly those of the original plane polynomial. -/
theorem plane_as_quadratic_coeff (F : MvPolynomial (Fin 2) ℂ) (i j : ℕ) :
    ((planeAsQuadratic F).coeff j).coeff i = F.coeff (planeIndex i j) := by
  let sw := Equiv.swap (0 : Fin 2) 1
  change (((MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.rename sw F)).map
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom).coeff j).coeff i = _
  rw [coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))
    ((MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.rename sw F)).coeff j)).coeff i = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff]
  have h : Finsupp.mapDomain sw (planeIndex i j) = (Finsupp.single (default : Fin 1) i).cons j := by
    rw [planeIndex, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    ext k
    fin_cases k <;> simp [sw, Finsupp.cons]
  rw [← h, MvPolynomial.coeff_rename_mapDomain sw sw.injective]

private theorem section_one_coeff (c : ℕ → ℕ → ℤ) (i j : ℕ) :
    (complexSection c j 1).coeff i = if i < 4 then (c i j : ℂ) else 0 := by
  simp only [complexSection, coeff_map, denominatorPolynomial, finsetSum_coeff, coeff_C_mul_X_pow,
    one_pow, one_mul]
  by_cases hi : i < 4
  · rw [if_pos hi, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
  · rw [if_neg hi, Finset.sum_eq_zero]
    · simp
    · intro k hk
      have hik : i ≠ k := (ne_of_lt ((Finset.mem_range.mp hk).trans_le (Nat.le_of_not_gt hi))).symm
      simp [hik]

private theorem in_rectangle (F : SourcePolynomial)
    (hs : ∀ e ∈ F.support, e 0 ≤ 3 ∧ e 1 ≤ 2) (i j : ℕ) (h : 3 < i ∨ 2 < j) :
    planeCoefficients F i j = 0 := by
  by_contra hn
  have hh := hs (planeIndex i j) (MvPolynomial.mem_support_iff.mpr hn)
  have hi : planeIndex i j 0 = i := by simp [planeIndex]
  have hj : planeIndex i j 1 = j := by simp [planeIndex]
  rw [hi,hj] at hh
  omega

private theorem actual_quadratic_expansion (F : SourcePolynomial)
    (hs : ∀ e ∈ F.support, e 0 ≤ 3 ∧ e 1 ≤ 2) :
    planeAsQuadratic (MvPolynomial.map (Int.castRingHom ℂ) F) =
      C (complexSection (planeCoefficients F) 2 1)*X^2 +
      C (complexSection (planeCoefficients F) 1 1)*X + C (complexSection (planeCoefficients F) 0 1) := by
  ext j i
  rw [plane_as_quadratic_coeff, MvPolynomial.coeff_map]
  change (planeCoefficients F i j : ℂ) = _
  have hsmall (j : ℕ) : (complexSection (planeCoefficients F) j 1).coeff i =
      (planeCoefficients F i j : ℂ) := by
    rw [section_one_coeff]
    split_ifs with hi
    · rfl
    · simp [in_rectangle F hs i j (Or.inl (Nat.lt_of_not_ge (by omega : ¬i ≤ 3)))]
  by_cases hj : j ≤ 2
  · interval_cases j <;> simp [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, hsmall]
  · have h0 := in_rectangle F hs i j (Or.inr (Nat.lt_of_not_ge hj))
    have hne0 : j ≠ 0 := by omega
    have hne1 : j ≠ 1 := by omega
    have hne2 : j ≠ 2 := by omega
    simp [h0, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X, hne0, hne1, hne2, Ne.symm hne0, Ne.symm hne1]

/-- A geometrically irreducible original rectangle factor with nonzero
cusp coefficient eight has nonsquare discriminant at every nonzero
original denominator, including exclusion of the zero polynomial. -/
theorem top_eight_actual_discriminant (F : SourcePolynomial)
    (hs : ∀ e ∈ F.support, e 0 ≤ 3 ∧ e 1 ≤ 2)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom ℂ) F))
    (h8 : cuspCoefficient (planeCoefficients F) 8 ≠ 0)
    (d : ℤ) (hd : d ≠ 0) (t : ℂ) (S : Polynomial ℂ) :
    (denominatorDiscriminant (planeCoefficients F) d).map (Int.castRingHom ℂ) ≠ C t*S^2 := by
  apply denominator_discriminant_not_scalar_square _ d hd _ _ t S
  · intro hz
    have h := congrArg (fun p : Polynomial ℂ => p.coeff 1) hz
    simp only [section_one_coeff, show 1 < 4 by decide, if_true, coeff_zero, Int.cast_eq_zero] at h
    exact h8 ((high_cusp_coefficients _).1.trans h)
  · rw [← actual_quadratic_expansion F hs]
    exact hi.map planeAsQuadratic

/-- For an actual assigned source of a degree-eight factor the very same
integer polynomial has degree at most four, is nonsquare up to scalar
over the complex numbers, and takes an integer square value at b. -/
def TopEightSourceSieveData : Prop :=
  ∀ (F : SourcePolynomial)
    (hs : ∀ e ∈ F.support, e 0 ≤ 3 ∧ e 1 ≤ 2)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom ℂ) F))
    (h8 : cuspCoefficient (planeCoefficients F) 8 ≠ 0)
    (h9 : cuspCoefficient (planeCoefficients F) 9 = 0)
    (h10 : cuspCoefficient (planeCoefficients F) 10 = 0)
    (h12 : cuspCoefficient (planeCoefficients F) 12 = 0)
    {n b d u v : ℕ} {η : ℤ} (hsource : OrientedSource n b d u v η)
    (he : homogeneous32 (planeCoefficients F) b d u v = 0),
    let P := denominatorDiscriminant (planeCoefficients F) d
    P.natDegree ≤ 4 ∧ (∀ t : ℂ, ∀ S : Polynomial ℂ, P.map (Int.castRingHom ℂ) ≠ C t*S^2) ∧
      ∃ k : ℤ, P.eval (b : ℤ) = k^2

theorem top_eight_source_sieve_data : TopEightSourceSieveData := by
  intro F hs hi h8 h9 h10 h12 n b d u v η hsource he
  have hd : 0 < d := hsource.elim (fun h => h.2.2.1) (fun h => h.2.1)
  exact ⟨top_eight_discriminant_degree _ _ h9 h10 h12,
    top_eight_actual_discriminant F hs hi h8 d (by exact_mod_cast hd.ne'),
    source_fixed_denominator_discriminant_square hsource he⟩

end
end E365M1
