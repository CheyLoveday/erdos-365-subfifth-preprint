import E365M1.OriginalAmbientRows
import E365M1.CenteredAmbientScaling

/-! Transfer one centered shift lower bound to the normalized evaluations of
the very same smooth original-source tuple. -/
namespace E365M1

open Matrix P0365Subquarter
open scoped Matrix BigOperators
noncomputable section

private theorem complex_int_norm_ge_one {z : ℤ} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  have h := Int.one_le_abs hz
  have hr : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h
  simpa [Complex.norm_intCast] using hr

private theorem complex_int_unit_norm (u : ℤˣ) : ‖((u : ℤ) : ℂ)‖ = 1 := by
  have h : (u : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp u.isUnit
  have hc : ‖((u : ℤ) : ℂ)‖ = ((u : ℤ).natAbs : ℝ) := by
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  simpa only [h,Nat.cast_one] using hc

/-- The normalized evaluation minors of one specific original class. -/
def OriginalAmbientAnalyticBound {n : ℕ} {κ : Type*} (R : ℂ)
    (b d u v : Fin n → ℕ) (columnExponent : (Fin n ⊕ κ) → Fin 2 →₀ ℕ) (T : ℝ) : Prop :=
  ∀ e : Equiv.Perm (Fin n ⊕ κ),
    ‖(scaledRectangleMatrix (R^2) b d u v
      (fun j => columnExponent (e (Sum.inl j)) 0)
      (fun j => columnExponent (e (Sum.inl j)) 1)).det‖ ≤ T

/-- The nonzero modular multiplier makes the lower bound on a weighted
shift minor pay against the analytic upper bound of the matching
normalized evaluation minor from the same source class. -/
theorem smooth_original_ambient_height_inequality {n : ℕ} {κ : Type*}
    [finRight : Fintype κ] [ordRight : LinearOrder κ]
    (hn : 0 < n) (F : SourcePolynomial) (hprim : coarseIntegralPrimitive F)
    (shifts : κ → Fin 2 →₀ ℕ) (B a c p : ℕ) (hp : p.Prime)
    (horder : StrictMono (fun i => shifts i 0 + B * shifts i 1))
    (columnExponent : (Fin n ⊕ κ) → Fin 2 →₀ ℕ)
    (hcolumn : Function.Injective columnExponent)
    (ha : ∀ j, columnExponent j 0 ≤ a) (hc : ∀ j, columnExponent j 1 ≤ c)
    (htranslate : ∀ t ∈ F.support, ∀ s, ∃ j, columnExponent j = shifts s + t)
    (b d u v : Fin n → ℕ) (hd : ∀ i, 0 < d i) (hu : ∀ i, 0 < u i)
    (hroot : ∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0)
    (hg : ∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p)
    (hres : ∀ i j, sourceReduction (b i) (d i) (u i) (v i) p =
      sourceReduction (b j) (d j) (u j) (v j) p)
    (hfull : ∃ cols : Fin n → Fin n ⊕ κ, Function.Injective cols ∧
      ((clearedAmbientRows a c b d u v columnExponent).submatrix id cols).det ≠ 0)
    (R : ℂ) (hR : R ≠ 0) (Q T : ℝ)
    (hproduct : (∏ j, centeredColumn R a c (columnExponent j 0) (columnExponent j 1)) = 1)
    (hlower : ∃ cols : κ → Fin n ⊕ κ, Function.Injective cols ∧
      Q ≤ ‖(∏ j, centeredColumn R a c (columnExponent (cols j) 0) (columnExponent (cols j) 1)) *
        (((ambientShiftRows F shifts columnExponent).submatrix id cols).det : ℂ)‖)
    (hupper : OriginalAmbientAnalyticBound R b d u v columnExponent T) :
    (p : ℝ)^n.choose 2 * Q ≤
      ‖(∏ i, (d i : ℂ)^a * (u i : ℂ)^c) * (R^(2*a+3*c))^n‖ * T := by
  obtain ⟨L, hL0, hLdiv, hLminor⟩ :=
    smooth_original_ambient_minor_multiplier hn F hprim shifts B a c p hp horder
      columnExponent hcolumn ha hc htranslate b d u v hd hu hroot hg hres hfull
  obtain ⟨m, hm⟩ := hLdiv
  have hm0 : m ≠ 0 := fun h => hL0 (by simp [hm, h])
  have hLnorm : (p : ℝ)^n.choose 2 ≤ ‖(L : ℂ)‖ := by
    have hLcast : (L : ℂ) = (p : ℂ)^n.choose 2 * (m : ℂ) := by exact_mod_cast hm
    rw [hLcast, norm_mul, norm_pow, Complex.norm_natCast]
    exact le_mul_of_one_le_right (by positivity) (complex_int_norm_ge_one hm0)
  obtain ⟨cols, hcols, hbound⟩ := hlower
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair Sum.inr cols Sum.inr_injective hcols
  let left : Fin n → Fin n ⊕ κ := e ∘ Sum.inl
  let right : κ → Fin n ⊕ κ := e ∘ Sum.inr
  have hright : right = cols := funext he
  let weight (j : Fin n ⊕ κ) := centeredColumn R a c (columnExponent j 0) (columnExponent j 1)
  let Dleft := ∏ j, weight (left j)
  let Dright := ∏ j, weight (right j)
  have hpair : Dleft * Dright = 1 := by
    calc
      _ = ∏ j : Fin n ⊕ κ, weight (e j) := (Fintype.prod_sum_type (fun j => weight (e j))).symm
      _ = ∏ j, weight j := Equiv.prod_comp e weight
      _ = 1 := hproduct
  let ev : ℂ := ((clearedAmbientRows a c b d u v columnExponent).submatrix id left).det
  let sh : ℂ := ((ambientShiftRows F shifts columnExponent).submatrix id right).det
  let evScaled := (scaledRectangleMatrix (R^2) b d u v
    (fun j => columnExponent (left j) 0) (fun j => columnExponent (left j) 1)).det
  let rows := (∏ i, (d i : ℂ)^a * (u i : ℂ)^c) * (R^(2*a+3*c))^n
  let sign : ℂ := (↑(Equiv.Perm.sign e) : ℤ)
  have hsign : ‖sign‖ = 1 := complex_int_unit_norm (Equiv.Perm.sign e)
  have hlower' : Q ≤ ‖Dright * sh‖ := by
    dsimp only [Dright, sh]
    rw [hright]
    exact hbound
  have heval : ev = rows * Dleft * evScaled :=
    centered_scaled_cleared_minor R hR a c b d u v
      (fun j => columnExponent (left j) 0) (fun j => columnExponent (left j) 1)
      (fun j => ha (left j)) (fun j => hc (left j)) hd hu
  have hminors : ev = sign * (L : ℂ) * sh := by
    dsimp only [ev, sign, sh, left, right]
    exact_mod_cast hLminor e
  have hweighted : rows * evScaled = sign * (L : ℂ) * (Dright * sh) := by
    calc
      _ = (Dleft * Dright) * (rows * evScaled) := by rw [hpair, one_mul]
      _ = Dright * (rows * Dleft * evScaled) := by ring
      _ = Dright * (sign * (L : ℂ) * sh) := by rw [← heval, hminors]
      _ = _ := by ring
  have hnorm : ‖rows‖ * ‖evScaled‖ = ‖(L : ℂ)‖ * ‖Dright * sh‖ := by
    simpa only [norm_mul, hsign, one_mul] using congrArg (fun z : ℂ => ‖z‖) hweighted
  calc
    (p : ℝ)^n.choose 2 * Q ≤ (p : ℝ)^n.choose 2 * ‖Dright * sh‖ :=
      mul_le_mul_of_nonneg_left hlower' (by positivity)
    _ ≤ ‖(L : ℂ)‖ * ‖Dright * sh‖ := mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _)
    _ = ‖rows‖ * ‖evScaled‖ := hnorm.symm
    _ ≤ ‖rows‖ * T := mul_le_mul_of_nonneg_left (hupper e) (norm_nonneg _)

end
end E365M1
