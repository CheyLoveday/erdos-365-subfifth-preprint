import E365M1.Modular
import PaperTargets.SmoothSources
import PaperProofs.PrimeAssignment
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Field.ZMod

/-!
# Finite smooth charts at arbitrary prime-power precision

Generalizes the argument in the frozen `PaperProofs.SmoothSources` from
precision 28 to any positive precision. It uses the very same original
rational coordinates and integral clearing, with either nonzero partial.
-/

namespace E365M1
open P0365Subquarter Polynomial
noncomputable section
set_option autoImplicit false

abbrev PrimePowerRing (p k : ℕ) := ZMod (p^k)

def primePowerReduction (p k : ℕ) (hk : 0 < k) : PrimePowerRing p k →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)

private def chartPoint {R : Type*} (i : Fin 2) (t s : R) : Fin 2 → R :=
  fun j => if j = i then t else s

private theorem chartPoint_self {R : Type*} (i : Fin 2) (z : Fin 2 → R) :
    chartPoint i (z i) (z (otherCoordinate i)) = z := by
  ext j
  fin_cases i <;> fin_cases j <;> rfl

private theorem value_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (F : SourcePolynomial) (z : Fin 2 → R) :
    φ (polynomialValue F z) = polynomialValue F (φ ∘ z) := by
  unfold polynomialValue
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  ext c
  simp

private def slice {R : Type*} [CommRing R] (F : SourcePolynomial)
    (i : Fin 2) (s : R) : Polynomial R :=
  polynomialValue F (chartPoint i X (C s))

private theorem slice_eval {R : Type*} [CommRing R] (F : SourcePolynomial)
    (i : Fin 2) (s t : R) : (slice F i s).eval t = polynomialValue F (chartPoint i t s) := by
  rw [slice, ← Polynomial.coe_evalRingHom, value_map]
  congr 1
  ext j
  by_cases h : j = i <;> simp [chartPoint, h]

private theorem slice_derivative {R : Type*} [CommRing R] (F : SourcePolynomial)
    (i : Fin 2) (s t : R) : (slice F i s).derivative.eval t =
      polynomialValue (MvPolynomial.pderiv i F) (chartPoint i t s) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
      simp only [slice, polynomialValue, MvPolynomial.eval₂_C, MvPolynomial.pderiv_C,
        MvPolynomial.eval₂_zero]
      change (C (c:R)).derivative.eval t = 0
      simp
  | add F G hF hG =>
      simpa only [slice, polynomialValue, MvPolynomial.eval₂_add, map_add,
        derivative_add, eval_add] using congrArg₂ (· + ·) hF hG
  | mul_X F j hF =>
      by_cases hj : j = i
      · subst j
        simp only [slice, polynomialValue, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
          chartPoint, ite_true, derivative_mul, eval_add, eval_mul, derivative_X, eval_X,
          eval_one, mul_one, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
          MvPolynomial.eval₂_add, MvPolynomial.eval₂_one]
        change (slice F i s).derivative.eval t * t + (slice F i s).eval t = _
        rw [hF, slice_eval]
        rfl
      · simp only [slice, polynomialValue, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
          chartPoint, ite_eq_right hj, derivative_mul, derivative_C, eval_add, eval_mul, eval_C,
          eval_zero, mul_zero, add_zero, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne hj, MvPolynomial.eval₂_add, MvPolynomial.eval₂_zero]
        change (slice F i s).derivative.eval t * s = _
        rw [hF]
        rfl

private theorem reduction_dvd (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (x : PrimePowerRing p k) :
    primePowerReduction p k hk x = 0 ↔ (p : PrimePowerRing p k) ∣ x := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  constructor
  · intro h
    have hd : p ∣ n := by
      apply (ZMod.natCast_eq_zero_iff n p).mp
      simpa [smoothReduction] using h
    obtain ⟨k, rfl⟩ := hd
    exact ⟨k, by simp⟩
  · rintro ⟨y, hy⟩
    rw [hy, map_mul]
    simp [smoothReduction]

private theorem unit_of_reduction (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (x : PrimePowerRing p k)
    (hx : primePowerReduction p k hk x ≠ 0) : IsUnit x := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr
  intro h
  apply hx
  have hn := (ZMod.natCast_eq_zero_iff n p).mpr h
  simpa [smoothReduction] using hn

private def implicitApprox {R : Type*} [CommRing R] (F : SourcePolynomial)
    (i : Fin 2) (z₀ : Fin 2 → R) (ai : R) : ℕ → Polynomial R
  | 0 => 0
  | k+1 =>
      let q := implicitApprox F i z₀ ai k
      q - C ai * polynomialValue F
        (chartPoint i (C (z₀ i) + q) (C (z₀ (otherCoordinate i)) + X))

private theorem approx_zero {R : Type*} [CommRing R] (F : SourcePolynomial)
    (i : Fin 2) (z₀ : Fin 2 → R) (ai : R) (hF : polynomialValue F z₀ = 0) (k : ℕ) :
    (implicitApprox F i z₀ ai k).eval 0 = 0 := by
  induction k with
  | zero => simp [implicitApprox]
  | succ k ih =>
      simp only [implicitApprox, eval_sub, eval_mul, eval_C]
      rw [← Polynomial.coe_evalRingHom, value_map]
      have hz : (Polynomial.evalRingHom (0:R)) ∘
          chartPoint i (C (z₀ i) + implicitApprox F i z₀ ai k)
            (C (z₀ (otherCoordinate i)) + X) = z₀ := by
        ext j
        by_cases h : j = i
        · subst j; simp [chartPoint, ih]
        · have hh := congrFun (chartPoint_self i z₀) j
          simp [chartPoint, h] at hh
          simpa [chartPoint, h] using hh
      rw [hz, hF, mul_zero, sub_zero]
      exact ih

private theorem approx_error (F : SourcePolynomial) (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (i : Fin 2) (z₀ : Fin 2 → PrimePowerRing p k) (ai : PrimePowerRing p k)
    (hai : ai * polynomialValue (MvPolynomial.pderiv i F) z₀ = 1)
    (z : Fin 2 → PrimePowerRing p k) (hF : polynomialValue F z = 0)
    (hres : ∀ j, primePowerReduction p k hk (z j) = primePowerReduction p k hk (z₀ j)) (j₀ : ℕ) :
    (p : PrimePowerRing p k)^(j₀+1) ∣ z i - (z₀ i +
      (implicitApprox F i z₀ ai j₀).eval (z (otherCoordinate i) - z₀ (otherCoordinate i))) := by
  let φ := primePowerReduction p k hk
  let x := z (otherCoordinate i) - z₀ (otherCoordinate i)
  induction j₀ with
  | zero =>
      simpa [implicitApprox, pow_one] using
        (reduction_dvd p k hp hk (z i - z₀ i)).mp (by simp [map_sub, hres i])
  | succ j₀ ih =>
      let q := implicitApprox F i z₀ ai j₀
      let t := z₀ i + q.eval x
      let e := z i - t
      have he : (p : PrimePowerRing p k)^(j₀+1) ∣ e := ih
      have hep : (p : PrimePowerRing p k) ∣ e := (dvd_pow_self _ (by omega : j₀+1 ≠ 0)).trans he
      have hφe : φ e = 0 := (reduction_dvd p k hp hk e).mpr hep
      let f := slice F i (z (otherCoordinate i))
      obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f t e
      have hte : t + e = z i := by dsimp [e]; ring
      have hpoint : chartPoint i (z i) (z (otherCoordinate i)) = z := chartPoint_self i z
      have hfzero : f.eval (t+e) = 0 := by rw [hte, slice_eval, hpoint]; exact hF
      have hφt : φ t = φ (z₀ i) := by
        have hh : φ (z i) - φ t = 0 := by simpa [e, map_sub] using hφe
        rw [hres i] at hh
        exact (sub_eq_zero.mp hh).symm
      have hder : φ (f.derivative.eval t) = φ (polynomialValue (MvPolynomial.pderiv i F) z₀) := by
        rw [slice_derivative, value_map, value_map]
        congr 1
        ext j
        by_cases hj : j = i
        · subst j; simpa [chartPoint] using hφt
        · have hh := congrFun (chartPoint_self i z₀) j
          simp only [chartPoint, ite_eq_right hj] at hh
          simp only [Function.comp_apply, chartPoint, ite_eq_right hj]
          rw [hres (otherCoordinate i), hh]
      let m : PrimePowerRing p k := 1 - ai * f.derivative.eval t - ai * c * e
      have hφm : φ m = 0 := by
        have hh := congrArg φ hai
        dsimp [m]
        simp only [map_sub, map_mul, map_one, hφe, mul_zero, sub_zero, hder]
        simp only [map_mul, map_one] at hh
        rw [hh]
        exact sub_self _
      have hm : (p : PrimePowerRing p k) ∣ m := (reduction_dvd p k hp hk m).mp hφm
      have hnew : z i - (z₀ i + (implicitApprox F i z₀ ai (j₀+1)).eval x) = m * e := by
        have hvalue : (polynomialValue F
            (chartPoint i (C (z₀ i) + q) (C (z₀ (otherCoordinate i)) + X))).eval x = f.eval t := by
          rw [← Polynomial.coe_evalRingHom, value_map, slice_eval]
          congr 1
          ext j
          by_cases hj : j = i <;> simp [chartPoint, hj, t, x]
        change z i - (z₀ i + (q - C ai * _).eval x) = m * e
        rw [eval_sub, eval_mul, eval_C, hvalue]
        rw [hfzero] at hc
        dsimp [m, e, t] at *
        linear_combination ai * hc
      rw [hnew, show (p : PrimePowerRing p k)^(j₀+1+1) = (p : PrimePowerRing p k) * p^(j₀+1) by ring]
      exact mul_dvd_mul hm he

theorem finite_implicit_polynomial (F : SourcePolynomial) (p k : ℕ)
    (hp : p.Prime) (hk : 0 < k) (z₀ : Fin 2 → PrimePowerRing p k)
    (hF : polynomialValue F z₀ = 0)
    (hsmooth : ∃ i : Fin 2, primePowerReduction p k hk
      (polynomialValue (MvPolynomial.pderiv i F) z₀) ≠ 0) :
    ∃ (i : Fin 2) (q : Polynomial (PrimePowerRing p k)),
      primePowerReduction p k hk (polynomialValue (MvPolynomial.pderiv i F) z₀) ≠ 0 ∧
      q.eval 0 = 0 ∧ ∀ z : Fin 2 → PrimePowerRing p k, polynomialValue F z = 0 →
        (∀ j, primePowerReduction p k hk (z j) = primePowerReduction p k hk (z₀ j)) →
        z i = z₀ i + q.eval (z (otherCoordinate i) - z₀ (otherCoordinate i)) := by
  obtain ⟨i, hi⟩ := hsmooth
  obtain ⟨ai, hai⟩ := (unit_of_reduction p k hp hk _ hi).exists_left_inv
  refine ⟨i, implicitApprox F i z₀ ai (k-1), hi, approx_zero F i z₀ ai hF _, ?_⟩
  intro z hz hres
  have hh := approx_error F p k hp hk i z₀ ai hai z hz hres (k-1)
  have hpow : (p : PrimePowerRing p k) ^ (k-1+1) = 0 := by
    rw [show k-1+1 = k by omega, ← Nat.cast_pow]
    exact ZMod.natCast_self _
  rw [hpow, zero_dvd_iff] at hh
  exact sub_eq_zero.mp hh

private theorem denominator_units (p k d u : ℕ) (hp : p.Prime) (hk : 0 < k) (hden : ¬p∣d*u) :
    IsUnit (d : PrimePowerRing p k) ∧ IsUnit (u : PrimePowerRing p k) := by
  have hd : ¬p∣d := fun h => hden (dvd_mul_of_dvd_left h u)
  have hu : ¬p∣u := fun h => hden (dvd_mul_of_dvd_right h d)
  exact ⟨(ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hd,
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hu⟩

private theorem reduction_inv (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (a : PrimePowerRing p k) (ha : IsUnit a) :
    primePowerReduction p k hk a⁻¹ = (primePowerReduction p k hk a)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  have hh := congrArg (primePowerReduction p k hk) (ZMod.mul_inv_of_unit a ha)
  simp only [map_mul, map_one] at hh
  have hne : primePowerReduction p k hk a ≠ 0 := by intro h; rw [h, zero_mul] at hh; exact zero_ne_one hh
  apply mul_left_cancel₀ hne
  rw [hh, mul_inv_cancel₀ hne]

private theorem lift_reduction (p k b d u v : ℕ) (hp : p.Prime) (hk : 0 < k) (hden : ¬p∣d*u) :
    (primePowerReduction p k hk) ∘ sourceReduction b d u v (p^k) = sourceReduction b d u v p := by
  obtain ⟨hd, hu⟩ := denominator_units p k d u hp hk hden
  ext i
  fin_cases i
  · change primePowerReduction p k hk ((b : PrimePowerRing p k) * (d : PrimePowerRing p k)⁻¹) =
      (b : ZMod p) * (d : ZMod p)⁻¹
    rw [map_mul, reduction_inv p k hp hk _ hd]
    simp
  · change primePowerReduction p k hk ((v : PrimePowerRing p k) * (u : PrimePowerRing p k)⁻¹) =
      (v : ZMod p) * (u : ZMod p)⁻¹
    rw [map_mul, reduction_inv p k hp hk _ hu]
    simp

private theorem clear_unit_power {R : Type*} [CommRing R] (b d di : R) (D e : ℕ)
    (hd : d*di = 1) (he : e ≤ D) :
    b^e * d^(D-e) = d^D * (b*di)^e := by
  have hD : d^D = d^e * d^(D-e) := by rw [← pow_add, Nat.add_sub_of_le he]
  symm
  rw [hD, mul_pow]
  calc
    _ = b^e * d^(D-e) * (d*di)^e := by rw [mul_pow]; ring
    _ = _ := by rw [hd, one_pow, mul_one]

private theorem cleared_lift (F : SourcePolynomial) (D b d u v p k : ℕ)
    (hD : F.totalDegree ≤ D) (hd : IsUnit (d : PrimePowerRing p k)) (hu : IsUnit (u : PrimePowerRing p k)) :
    (clearedValue F D b d u v : PrimePowerRing p k) =
      (d : PrimePowerRing p k)^D * (u : PrimePowerRing p k)^D * polynomialValue F (sourceReduction b d u v (p^k)) := by
  classical
  simp only [clearedValue, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    polynomialValue, MvPolynomial.eval₂_eq', Fin.prod_univ_two, sourceReduction,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.coe_castRingHom]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have he0 : e 0 ≤ D := (MvPolynomial.monomial_le_degreeOf 0 he).trans
    ((MvPolynomial.degreeOf_le_totalDegree F 0).trans hD)
  have he1 : e 1 ≤ D := (MvPolynomial.monomial_le_degreeOf 1 he).trans
    ((MvPolynomial.degreeOf_le_totalDegree F 1).trans hD)
  have h0 := clear_unit_power (b : PrimePowerRing p k) d (d : PrimePowerRing p k)⁻¹ D (e 0)
    (ZMod.mul_inv_of_unit _ hd) he0
  have h1 := clear_unit_power (v : PrimePowerRing p k) u (u : PrimePowerRing p k)⁻¹ D (e 1)
    (ZMod.mul_inv_of_unit _ hu) he1
  calc
    _ = (F.coeff e : PrimePowerRing p k) * ((b : PrimePowerRing p k)^e 0 * d^(D-e 0)) *
      ((v : PrimePowerRing p k)^e 1 * u^(D-e 1)) := by ring
    _ = _ := by rw [h0,h1]; ring

private theorem source_lift_curve (F : SourcePolynomial) (p k b d u v : ℕ)
    (hp : p.Prime) (hk : 0 < k) (hdpos : 0 < d) (hupos : 0 < u)
    (hF : polynomialValue F (sourcePoint b d u v) = 0) (hden : ¬p∣d*u) :
    polynomialValue F (sourceReduction b d u v (p^k)) = 0 := by
  obtain ⟨hd, hu⟩ := denominator_units p k d u hp hk hden
  have hQ := cleared_identity F F.totalDegree b d u v le_rfl hdpos hupos
  rw [hF, mul_zero] at hQ
  have hZ : clearedValue F F.totalDegree b d u v = 0 := by exact_mod_cast hQ
  have hR := cleared_lift F F.totalDegree b d u v p k le_rfl hd hu
  rw [hZ, Int.cast_zero] at hR
  exact ((hd.pow _).mul (hu.pow _)).mul_right_eq_zero.mp hR.symm

private theorem lift_smooth (F : SourcePolynomial) (p k b d u v : ℕ)
    (hp : p.Prime) (hk : 0 < k) (hgood : goodSourcePrime F b d u v p) :
    ∃ i : Fin 2, primePowerReduction p k hk
      (polynomialValue (MvPolynomial.pderiv i F) (sourceReduction b d u v (p^k))) ≠ 0 := by
  obtain ⟨i, hi⟩ := hgood.2.2
  refine ⟨i, ?_⟩
  rw [value_map, lift_reduction p k b d u v hp hk hgood.1]
  exact hi

/-- The chart at one actual source works for every original row in its residue
class. Positivity of the denominators is enough, so this also covers the
reversed source orientation. -/
theorem source_implicit_polynomial (F : SourcePolynomial) (p k b₀ d₀ u₀ v₀ : ℕ)
    (hp : p.Prime) (hk : 0 < k) (hd₀ : 0 < d₀) (hu₀ : 0 < u₀)
    (hF₀ : polynomialValue F (sourcePoint b₀ d₀ u₀ v₀) = 0)
    (hg₀ : goodSourcePrime F b₀ d₀ u₀ v₀ p) :
    ∃ (i : Fin 2) (q : Polynomial (PrimePowerRing p k)), q.eval 0 = 0 ∧
      ∀ b d u v : ℕ, 0 < d → 0 < u →
        polynomialValue F (sourcePoint b d u v) = 0 → goodSourcePrime F b d u v p →
        sourceReduction b d u v p = sourceReduction b₀ d₀ u₀ v₀ p →
        sourceReduction b d u v (p^k) i = sourceReduction b₀ d₀ u₀ v₀ (p^k) i +
          q.eval (sourceReduction b d u v (p^k) (otherCoordinate i) -
            sourceReduction b₀ d₀ u₀ v₀ (p^k) (otherCoordinate i)) := by
  obtain ⟨i, q, _, hq0, hq⟩ := finite_implicit_polynomial F p k hp hk
    (sourceReduction b₀ d₀ u₀ v₀ (p^k))
    (source_lift_curve F p k b₀ d₀ u₀ v₀ hp hk hd₀ hu₀ hF₀ hg₀.1)
    (lift_smooth F p k b₀ d₀ u₀ v₀ hp hk hg₀)
  refine ⟨i, q, hq0, ?_⟩
  intro b d u v hd hu hF hg hres
  apply hq (sourceReduction b d u v (p^k))
    (source_lift_curve F p k b d u v hp hk hd hu hF hg.1)
  intro j
  have h1 := congrFun (lift_reduction p k b d u v hp hk hg.1) j
  have h0 := congrFun (lift_reduction p k b₀ d₀ u₀ v₀ hp hk hg₀.1) j
  exact h1.trans ((congrFun hres j).trans h0.symm)

/-- One entry of the original integral rectangular evaluation matrix.
The column indices can be any selected sections of the rectangle. -/
def rectangleRow (a c b d u v i j : ℕ) : ℤ :=
  (b : ℤ)^i * (d : ℤ)^(a-i) * (v : ℤ)^j * (u : ℤ)^(c-j)

private theorem rectangle_row (p k a c b d u v i j : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hden : ¬ p ∣ d*u) (hi : i ≤ a) (hj : j ≤ c) :
    (rectangleRow a c b d u v i j : PrimePowerRing p k) =
      ((d : PrimePowerRing p k)^a * (u : PrimePowerRing p k)^c) *
        (sourceReduction b d u v (p^k) 0 ^ i * sourceReduction b d u v (p^k) 1 ^ j) := by
  obtain ⟨hd, hu⟩ := denominator_units p k d u hp hk hden
  have h0 := clear_unit_power (b : PrimePowerRing p k) d (d : PrimePowerRing p k)⁻¹ a i
    (ZMod.mul_inv_of_unit _ hd) hi
  have h1 := clear_unit_power (v : PrimePowerRing p k) u (u : PrimePowerRing p k)⁻¹ c j
    (ZMod.mul_inv_of_unit _ hu) hj
  simp only [rectangleRow, Int.cast_mul, Int.cast_pow, Int.cast_natCast, sourceReduction,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    _ = ((b : PrimePowerRing p k)^i * d^(a-i)) * ((v : PrimePowerRing p k)^j * u^(c-j)) :=
      by ring
    _ = _ := by rw [h0, h1]; ring

/-- M1.03 for arbitrary selected integer rectangle columns and all populations
in a single smooth residue class. The determinant here uses the very same
integer rows that a real estimate must bound. Repeated rows are allowed. -/
theorem smooth_rectangle_minor_divisible {n : ℕ} (hn : 0 < n)
    (F : SourcePolynomial) (p a c : ℕ) (hp : p.Prime)
    (b d u v : Fin n → ℕ) (I J : Fin n → ℕ)
    (hI : ∀ j, I j ≤ a) (hJ : ∀ j, J j ≤ c)
    (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i)
    (hF : ∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0)
    (hg : ∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p)
    (hres : ∀ i j, sourceReduction (b i) (d i) (u i) (v i) p =
      sourceReduction (b j) (d j) (u j) (v j) p) :
    (p : ℤ) ^ n.choose 2 ∣
      (Matrix.of (fun i j => rectangleRow a c (b i) (d i) (u i) (v i) (I j) (J j))).det := by
  classical
  let k := ∑ j : Fin n, j.val
  let V : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of (fun i j => rectangleRow a c (b i) (d i) (u i) (v i) (I j) (J j))
  change (p : ℤ) ^ n.choose 2 ∣ V.det
  rw [← modular_exponent_eq_choose]
  change (p : ℤ)^k ∣ V.det
  by_cases hk₀ : k = 0
  · simp [hk₀]
  have hk : 0 < k := Nat.pos_of_ne_zero hk₀
  let r₀ : Fin n := ⟨0, hn⟩
  let lift (r : Fin n) := sourceReduction (b r) (d r) (u r) (v r) (p^k)
  obtain ⟨i, q, _, hq⟩ := source_implicit_polynomial F p k (b r₀) (d r₀) (u r₀) (v r₀)
    hp hk (hd r₀) (hu r₀) (hF r₀) (hg r₀)
  let z (r : Fin n) := lift r (otherCoordinate i) - lift r₀ (otherCoordinate i)
  let chart : Fin 2 → Polynomial (PrimePowerRing p k) :=
    chartPoint i (C (lift r₀ i) + q) (C (lift r₀ (otherCoordinate i)) + X)
  have hchart (r : Fin n) (j : Fin 2) : (chart j).eval (z r) = lift r j := by
    by_cases hji : j = i
    · subst j
      simpa [chart, chartPoint, lift, z] using (hq (b r) (d r) (u r) (v r)
        (hd r) (hu r) (hF r) (hg r) (hres r r₀)).symm
    · have hj := congrFun (chartPoint_self i (lift r)) j
      simp only [chartPoint, ite_eq_right hji] at hj
      simpa [chart, chartPoint, hji, z] using hj
  let f (j : Fin n) := chart 0 ^ (I j) * chart 1 ^ (J j)
  let scale (r : Fin n) : PrimePowerRing p k := (d r : PrimePowerRing p k)^a * (u r)^c
  have hz (r : Fin n) : ∃ w, z r = (p : PrimePowerRing p k) * w := by
    apply (reduction_dvd p k hp hk _).mp
    have hr := congrFun (lift_reduction p k (b r) (d r) (u r) (v r) hp hk (hg r).1)
      (otherCoordinate i)
    have hr₀ := congrFun (lift_reduction p k (b r₀) (d r₀) (u r₀) (v r₀) hp hk (hg r₀).1)
      (otherCoordinate i)
    have hsame := congrFun (hres r r₀) (otherCoordinate i)
    change primePowerReduction p k hk (lift r (otherCoordinate i)) =
      sourceReduction (b r) (d r) (u r) (v r) p (otherCoordinate i) at hr
    change primePowerReduction p k hk (lift r₀ (otherCoordinate i)) =
      sourceReduction (b r₀) (d r₀) (u r₀) (v r₀) p (otherCoordinate i) at hr₀
    change primePowerReduction p k hk (lift r (otherCoordinate i) -
      lift r₀ (otherCoordinate i)) = 0
    rw [map_sub, hr, hr₀, hsame, sub_self]
  have hV : V.map (Int.castRingHom _) = Matrix.of (fun r j => scale r * (f j).eval (z r)) := by
    ext r j
    simp only [V, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, f, eval_mul, eval_pow,
      hchart]
    exact rectangle_row p k a c (b r) (d r) (u r) (v r) (I j) (J j) hp hk (hg r).1 (hI j) (hJ j)
  simpa only [Nat.cast_pow, Int.cast_natCast] using chart_minor_divisible hn p V z scale f hz hV

end
end E365M1
