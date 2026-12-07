import E365M1.PrimitiveMinors
import PaperTargets.FactorInventory
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval

/-! A leading surviving monomial modulo each prime identifies a triangular
minor of the actual bivariate shift rows. -/
namespace E365M1
open P0365Subquarter MvPolynomial
open scoped BigOperators

private abbrev ShiftExponent := Fin 2 →₀ ℕ

/-- A square submatrix of polynomial shifts, on the columns indexed by
the translates of a single exponent. -/
noncomputable def shiftMinor {R ι : Type*} [CommSemiring R] (F : MvPolynomial (Fin 2) R)
    (shifts : ι → ShiftExponent) (t : ShiftExponent) : Matrix ι ι R :=
  fun i j => (monomial (shifts i) 1 * F).coeff (shifts j + t)

private def shiftWeight (B : ℕ) (e : ShiftExponent) : ℕ := e 0 + B * e 1

private theorem shift_weight_add (B : ℕ) (u v : ShiftExponent) :
    shiftWeight B (u+v) = shiftWeight B u + shiftWeight B v := by
  simp only [shiftWeight, Finsupp.add_apply, Nat.mul_add]
  omega

/-- For every prime, one translated-column shift minor survives. Primitivity
refers to the same original-source integral polynomial used in the factor cover. -/
theorem primitive_shift_minor_avoids_prime {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F : SourcePolynomial) (hprim : coarseIntegralPrimitive F)
    (shifts : ι → ShiftExponent) (B : ℕ)
    (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (p : ℕ) (hp : p.Prime) :
    ∃ t ∈ F.support, ¬ (p : ℤ) ∣ (shiftMinor F shifts t).det := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let reduce := Int.castRingHom (ZMod p)
  let Fp := MvPolynomial.map reduce F
  have hbad : ¬∀ e, (p : ℤ) ∣ F.coeff e := by
    intro hall
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp (hprim p hall))
  obtain ⟨e, he⟩ := not_forall.mp hbad
  have hcoeff (e : ShiftExponent) : Fp.coeff e = (F.coeff e : ZMod p) :=
    MvPolynomial.coeff_map reduce F e
  have hsupport : Fp.support.Nonempty :=
    ⟨e, MvPolynomial.mem_support_iff.mpr (by
      rw [hcoeff]
      exact fun hz => he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz))⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image Fp.support (shiftWeight B) hsupport
  have htn := MvPolynomial.mem_support_iff.mp ht
  have htF : t ∈ F.support := MvPolynomial.mem_support_iff.mpr (fun h => htn (by simp [hcoeff, h]))
  refine ⟨t, htF, ?_⟩
  let M := shiftMinor Fp shifts t
  have htri : M.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change (monomial (shifts i) 1 * Fp).coeff (shifts j + t) = 0
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hcol
    · rw [one_mul]
      by_contra hz
      have hle := hmax _ (MvPolynomial.mem_support_iff.mpr hz)
      have hadd : shifts j + t - shifts i + shifts i = shifts j + t :=
        tsub_add_cancel_of_le hcol
      have hw := congrArg (shiftWeight B) hadd
      simp only [shift_weight_add] at hw
      have hlt : shiftWeight B (shifts i) < shiftWeight B (shifts j) := horder hij
      omega
    · rfl
  have hdet : M.det ≠ 0 := htri.det_ne_zero_iff.mpr (fun i => by
    change (monomial (shifts i) 1 * Fp).coeff (shifts i + t) ≠ 0
    simpa only [MvPolynomial.coeff_monomial_mul, one_mul] using htn)
  have hreduction : reduce.mapMatrix (shiftMinor F shifts t) = M := by
    ext i j
    change reduce ((monomial (shifts i) 1 * F).coeff (shifts j + t)) =
      (monomial (shifts i) 1 * Fp).coeff (shifts j + t)
    rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one]
  intro hdvd
  apply hdet
  rw [← hreduction, ← RingHom.map_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd

/-- A Bézout witness for the shift minors of the original bivariate curve. -/
theorem primitive_shift_minor_bezout {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F : SourcePolynomial) (hprim : coarseIntegralPrimitive F)
    (shifts : ι → ShiftExponent) (B : ℕ)
    (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1)) :
    ∃ z : F.support → ℤ, ∑ t, z t * (shiftMinor F shifts t.val).det = 1 := by
  apply integer_coordinates_bezout
  intro p hp
  obtain ⟨t, ht, hn⟩ := primitive_shift_minor_avoids_prime F hprim shifts B horder p hp
  exact ⟨⟨t,ht⟩, hn⟩

end E365M1
