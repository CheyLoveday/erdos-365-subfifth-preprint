import E365Global.Foundation.FixedDegreeDiscriminantSingleInfinity
import E365Global.Foundation.FixedDegreeDiscriminantDegreeDrop
import E365Global.Foundation.DiscriminantSeparable
import E365Global.Foundation.HomogeneousDiscriminant

namespace Polynomial

/-- The complete fixed-degree chart trichotomy retains a simple, but not repeated, infinity root. -/
theorem fixedDegreeDiscr_trichotomy {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree ≤ n) :
    fixedDegreeDiscr f n =
      if f.natDegree = n then f.discr
      else if f.natDegree = n - 1 then f.leadingCoeff ^ 2 * f.discr else 0 := by
  by_cases hfull : f.natDegree = n
  · rw [ite_eq_left hfull]
    exact fixedDegreeDiscr_eq_discr hfull
  · by_cases hsingle : f.natDegree = n - 1
    · rw [ite_eq_right hfull, ite_eq_left hsingle]
      exact fixedDegreeDiscr_of_natDegree_eq_pred hn hsingle
    · rw [ite_eq_right hfull, ite_eq_right hsingle]
      exact fixedDegreeDiscr_eq_zero_of_natDegree_lt hn (by omega)

/-- Over a field, the fixed discriminant detects separability and at most one infinity root.
No characteristic-zero or nonzero polynomial assumption is hidden. -/
theorem fixedDegreeDiscr_ne_zero_iff_separable {K : Type*} [Field K] {f : K[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree ≤ n) :
    fixedDegreeDiscr f n ≠ 0 ↔ f.Separable ∧ n - 1 ≤ f.natDegree := by
  by_cases hge : n - 1 ≤ f.natDegree
  · have hpos : 0 < f.natDegree := by omega
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)
    have hcases : f.natDegree = n - 1 ∨ f.natDegree = n := by omega
    rcases hcases with hsingle | hfull
    · rw [fixedDegreeDiscr_of_natDegree_eq_pred hn hsingle]
      simp [hlc, discr_ne_zero_iff_separable hpos, hge]
    · rw [fixedDegreeDiscr_eq_discr hfull]
      simp [discr_ne_zero_iff_separable hpos, hge]
  · have hzero : fixedDegreeDiscr f n = 0 :=
      fixedDegreeDiscr_eq_zero_of_natDegree_lt hn (lt_of_not_ge hge)
    simp [hzero, hge]

end Polynomial

namespace MvPolynomial.IsHomogeneous

/-- The field criterion applies to every homogeneous degree at least two through its left chart.
General chart-independence and coordinate covariance remain separate identities. -/
theorem fixedDegreeDiscr_ne_zero_iff_separable {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} {n : ℕ} (hF : F.IsHomogeneous n) (hn : 2 ≤ n) :
    MvPolynomial.fixedDegreeDiscr F n ≠ 0 ↔
      (MvPolynomial.affineChartLeft F).Separable ∧
        n - 1 ≤ (MvPolynomial.affineChartLeft F).natDegree :=
  Polynomial.fixedDegreeDiscr_ne_zero_iff_separable hn hF.natDegree_affineChartLeft_le

end MvPolynomial.IsHomogeneous
