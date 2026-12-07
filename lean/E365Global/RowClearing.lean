import E365Global.BoxLattice
import E365M1.SameSmoothClassHeight

/-! The height lower bound uses these exact clearing factors of the original
integer minors. The scalar bounds are uniform in the skew of the box. -/
namespace E365Global

open P0365Subquarter
noncomputable section

/-- Clear one original real row at its original box radius. -/
theorem original_row_clearing (a c n b d u v : ℕ) (X B E ψ R : ℝ)
    (hX : 0 < X) (hB : 0 < B) (hE : 0 < E) (hR : 0 < R)
    (hBE : B*E = X^ψ) (hR2 : R^2 = B/E)
    (hs : PairSource n b d u v) (hbox : actualRealBox X B E n b d) :
    ‖((d : ℂ)^a*(u : ℂ)^c) * ((Real.sqrt R : ℝ) : ℂ)^(2*a+3*c)‖ ≤
      (2 : ℝ)^(a+c)*X^((a*ψ+c*(1-3*ψ/2))/2) := by
  let Y := X^(ψ/2)
  let W := X^((1-3*ψ/2)/2)
  have hY : 0 < Y := Real.rpow_pos_of_pos hX _
  have hW : 0 < W := Real.rpow_pos_of_pos hX _
  have hY2 : Y^2 = B*E := by
    rw [hBE, show Y^2=X^((ψ/2)*(2 : ℕ)) from (Real.rpow_mul_natCast hX.le _ 2).symm]
    congr 1
    push_cast
    ring
  have hRY : R*Y = B := by
    apply (sq_eq_sq₀ (by positivity) hB.le).1
    rw [mul_pow,hY2,hR2]
    field_simp <;> ring
  have hEY : E*R = Y := by
    apply (sq_eq_sq₀ (by positivity) hY.le).1
    rw [mul_pow,hY2,hR2]
    field_simp <;> ring
  have hd : (d : ℝ)*R ≤ 2*Y := by
    have h := mul_le_mul_of_nonneg_right hbox.2.2.2.2.2 hR.le
    rwa [mul_assoc, hEY] at h
  have hxWY : W^2*Y^3 = X := by
    change (X^((1-3*ψ/2)/2))^2 * (X^(ψ/2))^3 = X
    rw [← Real.rpow_mul_natCast hX.le, ← Real.rpow_mul_natCast hX.le, ← Real.rpow_add hX,
      show ((1-3*ψ/2)/2)*(2:ℕ)+(ψ/2)*(3:ℕ) = 1 by push_cast; ring, Real.rpow_one]
  have h₂ : ((b : ℝ)^3)*(u : ℝ)^2 ≤ 2*X := by
    have hn := hbox.2.1
    rwa [show (n : ℝ) = (b : ℝ)^3*(u : ℝ)^2 by exact_mod_cast hs.2.2.2.2.2.2.1] at hn
  have hu : (u : ℝ)*(Real.sqrt R)^3 ≤ 2*W := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    have he : ((u : ℝ)*(Real.sqrt R)^3)^2*Y^3 ≤ (b : ℝ)^3*(u : ℝ)^2 := by
      rw [mul_pow, ← pow_mul, show 3*2=2*3 by decide, pow_mul, Real.sq_sqrt hR.le]
      calc
        _ = (R*Y)^3*(u : ℝ)^2 := by ring
        _ ≤ _ := by
          rw [hRY]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hbox.2.2.1 _) (by positivity)
    apply (le_of_mul_le_mul_right ?_ (pow_pos hY 3))
    calc
      _ ≤ 2*X := he.trans h₂
      _ ≤ 4*X := by linarith
      _ = _ := by rw [mul_pow, mul_assoc, hxWY]; norm_num
  have hZ : ‖((Real.sqrt R : ℝ) : ℂ)‖ = Real.sqrt R := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_natCast,hZ]
  calc
    _ = ((d : ℝ)*R)^a*((u : ℝ)*(Real.sqrt R)^3)^c := by
      rw [pow_add, pow_mul (Real.sqrt R) 2, Real.sq_sqrt hR.le, pow_mul (Real.sqrt R) 3,
        mul_pow,mul_pow]
      ring
    _ ≤ (2*Y)^a*(2*W)^c := mul_le_mul
      (pow_le_pow_left₀ (by positivity) hd _) (pow_le_pow_left₀ (by positivity) hu _)
      (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_pow,pow_add]
      dsimp [Y,W]
      rw [← Real.rpow_mul_natCast hX.le, ← Real.rpow_mul_natCast hX.le]
      have he : X^((ψ/2)*(a:ℕ))*X^((1-3*ψ/2)/2*(c:ℕ)) = X^((a*ψ+c*(1-3*ψ/2))/2) := by
        rw [← Real.rpow_add hX]
        congr 1
        push_cast
        ring
      rw [← he]
      ring

/-- The product of the factors used by the modular lower estimate. -/
theorem original_tuple_clearing {n : ℕ} (a c : ℕ) (k b d u v : Fin n → ℕ) (X B E ψ R : ℝ)
    (hX : 0 < X) (hB : 0 < B) (hE : 0 < E) (hR : 0 < R)
    (hBE : B*E = X^ψ) (hR2 : R^2 = B/E)
    (hs : ∀ i, PairSource (k i) (b i) (d i) (u i) (v i))
    (hbox : ∀ i, actualRealBox X B E (k i) (b i) (d i)) :
    let Z : ℂ := Real.sqrt R
    ‖(∏ i, (d i : ℂ)^a*(u i : ℂ)^c)*(Z^(2*a+3*c))^n‖ ≤
      ((2 : ℝ)^(a+c))^n * X^((n : ℝ)*(a*ψ+c*(1-3*ψ/2))/2) := by
  intro Z
  have hconst : (Z^(2*a+3*c))^n = ∏ _i : Fin n, Z^(2*a+3*c) := by simp
  rw [hconst, ← Finset.prod_mul_distrib, norm_prod]
  have hl : (∏ i : Fin n, ‖((d i : ℂ)^a*(u i : ℂ)^c)*Z^(2*a+3*c)‖) ≤
      ∏ _i : Fin n, (2 : ℝ)^(a+c)*X^((a*ψ+c*(1-3*ψ/2))/2) := by
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => original_row_clearing a c (k i) (b i) (d i) (u i) (v i)
        X B E ψ R hX hB hE hR hBE hR2 (hs i) (hbox i))
  apply hl.trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  rw [← Real.rpow_mul_natCast hX.le]
  exact le_of_eq (by congr 2 <;> ring)

end
end E365Global
