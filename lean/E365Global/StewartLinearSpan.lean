import E365Global.StewartLinearAuxiliary
import E365Global.StewartLinearTaylor
import E365Global.StewartLinearParameters
import E365Global.StewartLinearEstimate
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! A direct two-point bound for the stronger approximations supplied by
Stewart's unit equation. The quantitative Thue–Siegel principle is unnecessary
for this argument. -/
namespace E365Global.Stewart
open Polynomial StewartFoundation
noncomputable section
set_option autoImplicit false

theorem linear_root_span (α : ℂ) (hi : IsIntegral ℤ α) (d : ℕ) (hd : 3 ≤ d) (hu : d ≤ 17)
    (M : ℝ) (hM : 16 ≤ M) (hμ : integerMahlerMeasure (minpoly ℤ α) ≤ M)
    (hbase : (4:ℝ)^(minpoly ℤ α).natDegree ≤ M) (hα : ‖α‖ ≤ M)
    (he : 3 ≤ (minpoly ℤ α).natDegree) (hed : (minpoly ℤ α).natDegree ≤ d)
    (v w : ℤ × ℤ) (hq : 1 < (v.2:ℝ)) (hQ : 1 < (w.2:ℝ))
    (hcut : 1795*Real.log M ≤ Real.log (v.2:ℝ))
    (hs : ‖(v.1:ℂ)/v.2-α‖ ≤ 1)
    (hv : ‖(v.1:ℂ)/v.2-α‖ ≤ M^d/(v.2:ℝ)^d)
    (hw : ‖(w.1:ℂ)/w.2-α‖ ≤ M^d/(w.2:ℝ)^d) :
    Real.log (w.2:ℝ)/Real.log (v.2:ℝ) < 172*((d:ℝ)-1)^2 := by
  by_contra! hspan
  let e := (minpoly ℤ α).natDegree
  let L := Real.log (w.2:ℝ)/Real.log (v.2:ℝ)
  obtain ⟨m,k,hk,hm,hspace,hkm,hratio,margins⟩ := linear_auxiliary_parameters d e hd hu he hed L hspan
  obtain ⟨c,hn,hc,order⟩ := exists_linear_auxiliary α hi d m k M hM hμ hbase (by omega) hk hspace hratio
  let a := (linearSlice c 0).map (Int.castRingHom ℚ)
  let b := (linearSlice c 1).map (Int.castRingHom ℚ)
  let A := (linearSlice c 0).map (Int.castRingHom ℂ)
  let B := (linearSlice c 1).map (Int.castRingHom ℂ)
  let φ := algebraMap ℚ ℂ
  have commute (s : ℤ[X]) : (s.map (Int.castRingHom ℚ)).map φ = s.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  have ha : a.map φ=A := commute _
  have hb : b.map φ=B := commute _
  have hiQ : IsIntegral ℚ α := hi.tower_top
  have heq : (minpoly ℚ α).natDegree=e := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α:=ℚ))]
  let x := (v.1:ℚ)/v.2
  let y := (w.1:ℚ)/w.2
  let z := (v.1:ℂ)/v.2
  let t := (w.1:ℂ)/w.2
  have hx : φ x=z := by simp [φ,x,z]
  have hy : φ y=t := by simp [φ,y,t]
  have hAB : a ≠ 0 ∨ b ≠ 0 := hn.imp ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr) ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr)
  have hvQ : (X-C α)^k ∣ a.map φ+C α*b.map φ := by
    rw [ha,hb]
    exact order
  obtain ⟨j,hj,hnz⟩ := linear_auxiliary_nonzero_jet α hiQ m k a b
    (natDegree_map_le.trans (slice_degree c 0)) (natDegree_map_le.trans (slice_degree c 1)) hAB
    (by rw [heq]; omega) (by rwa [heq]) hvQ x y
  rw [heq] at hj
  obtain ⟨_,hm₁,hm₂⟩ := margins j hj
  have heval : φ ((hasseDeriv j (a+C y*b)).eval x) =
      (hasseDeriv j (A+C t*B)).eval z := by
    rw [← Polynomial.eval_map_apply φ,← hasseDeriv_map,Polynomial.map_add,Polynomial.map_mul,map_C,hx,hy,ha,hb]
  have hjet : rectangleJet m 1 (auxiliaryPolynomial c) z t (j,0) ≠ 0 := by
    rw [← slice_rectangle_jet,← heval]
    exact (map_ne_zero φ).mpr hnz
  have lower := rational_jet_denominator m 1 (auxiliaryPolynomial c) (j,0) v w
    (by exact_mod_cast (lt_trans zero_lt_one hq)) (by exact_mod_cast (lt_trans zero_lt_one hQ)) hjet
  change 1 ≤ ‖rectangleJet m 1 (auxiliaryPolynomial c) z t (j,0)‖*(v.2:ℝ)^(m-j)*(w.2:ℝ)^(1-0) at lower
  rw [← slice_rectangle_jet,pow_one] at lower
  have upper := linear_taylor_bound A B m k j M ‖c‖ α z t (by omega) hM (norm_nonneg _)
    (natDegree_map_le.trans (slice_degree c 0)) (natDegree_map_le.trans (slice_degree c 1)) (slice_norm c 0) (slice_norm c 1) hα hs order
  have hcoef : ‖c‖*M^(6*(m+1)) ≤ M^((24*d+6)*(m+1)) := by
    apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ M^(6*(m+1)))).trans_eq
    rw [← pow_add]; congr 1; ring
  have hjup := upper.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
  have hyup := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq.le (Nat.sub_le m j)) (le_trans zero_le_one hQ.le)
  have bound := linear_height_estimate d m k j M (v.2:ℝ) (w.2:ℝ) ‖z-α‖ ‖t-α‖ hM hq hQ hcut
    (norm_nonneg _) (norm_nonneg _) hv hw hkm hm₁ hm₂
  rw [mul_assoc] at lower
  exact (not_le_of_gt bound) (lower.trans (mul_le_mul hjup hyup (by positivity) (by positivity)))

end
end E365Global.Stewart
