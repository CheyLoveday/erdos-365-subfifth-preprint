import E365Global.PrimeThreshold
import E365Global.OriginalRank
import E365Global.ReciprocalFactor
import E365Global.OccupiedMinor
import E365Global.RowClearing

/-! The prime-scale criterion on the actual integer rows of an original box.
The normalized evaluation estimate and its exponent are its remaining inputs. -/
namespace E365Global

open P0365Subquarter
universe uCol
noncomputable section

def clearingExponent (n a c : ℕ) (ψ : ℝ) : ℝ :=
  (n : ℝ)*(a*ψ+c*(1-3*ψ/2))/2

def primeScaleForPower (N : ℕ) (X γ total len loss : ℝ) : ℝ :=
  X^γ * max 1 (X^(max 0 (total/(N : ℝ))) * len^(-loss/(N : ℝ)))

/-- A uniform original-source analytic power estimate implies vanishing
for all ordered minors at every good prime above the indicated scale. -/
theorem original_rank_loss_at_power_scale {n : ℕ} {κ : Type uCol}
    [finiteCol : Fintype κ] [orderCol : LinearOrder κ] (hn : 2 ≤ n) (L a c r q : ℕ)
    (shifts : κ → Fin 2 →₀ ℕ) (horder : StrictMono (fun i => shifts i 0+L*shifts i 1))
    (shiftLayout : E365M1.CenteredRectangleEnumeration κ a c shifts)
    (col : (Fin n ⊕ κ) → Fin 2 →₀ ℕ)
    (colLayout : E365M1.CenteredRectangleEnumeration (Fin n ⊕ κ) (a+r) (c+q) col)
    (select : E365M1.ShapeIndex r q → κ → Fin n ⊕ κ)
    (hselect : ∀ t i, col (select t i) = shifts i + E365M1.shapeExponent t)
    (A γ : ℝ) (hA : 0 < A) (hγ : 0 < γ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧
      ∀ (F : SourcePolynomial) (p : ℕ) (k b d u v : Fin n → ℕ)
        (X B E ψ R e len loss : ℝ),
        let Z : ℂ := Real.sqrt R
        let H := ‖E365M1.centeredCoefficients F Z r q (@E365M1.shapeExponent r q)‖
        X₀ ≤ X → 0 < B → 0 < E → 0 < R → B*E = X^ψ → R^2 = B/E →
        F ≠ 0 → coarseIntegralPrimitive F → p.Prime → 0 < len →
        (∀ t ∈ F.support, t 0 ≤ r ∧ t 1 ≤ q) →
        (∀ i, PairSource (k i) (b i) (d i) (u i) (v i)) →
        (∀ i, actualRealBox X B E (k i) (b i) (d i)) →
        (∀ i, polynomialValue F (sourcePoint (b i) (d i) (u i) (v i)) = 0) →
        (∀ i, goodSourcePrime F (b i) (d i) (u i) (v i) p) →
        (∀ i j, sourceReduction (b i) (d i) (u i) (v i) p =
          sourceReduction (b j) (d j) (u j) (v j) p) →
        E365M1.OriginalAmbientAnalyticBound Z b d u v col
          (A*H^Fintype.card κ*(X^e*len^(-loss))) →
        primeScaleForPower (n.choose 2) X γ (clearingExponent n (a+r) (c+q) ψ + e) len loss ≤ p →
        ∀ cols : Fin n → Fin n ⊕ κ, Function.Injective cols →
          ((E365M1.clearedAmbientRows (a+r) (c+q) b d u v col).submatrix id cols).det = 0 := by
  obtain ⟨K,hK,rankLoss⟩ := original_rank_loss (n := n) (by omega) L a c r q
    shifts horder shiftLayout (@E365M1.shapeExponent r q) (shapeExponent_injective r q) col colLayout select hselect
  let U := ((2 : ℝ)^((a+r)+(c+q)))^n
  have hU : 0 < U := by dsimp [U]; positivity
  obtain ⟨X₀,hX₀,hscale⟩ := prime_power_above_scaled_threshold (A*U/K) γ (by positivity) hγ
  refine ⟨X₀,hX₀,?_⟩
  intro F p k b d u v X B E ψ R e len loss Z H hX hB hE hR hBE hR2
    hF hprim hp hlen hsupp hs hb hzero hgood hsame hupper hprime
  have hXp : 0 < X := zero_lt_one.trans_le (hX₀.trans hX)
  have hZ : Z ≠ 0 := by dsimp [Z]; exact_mod_cast (Real.sqrt_pos.2 hR).ne'
  have hH : 0 < H := occupied_centered_height_pos F hF r q hsupp Z hZ
  let f := clearingExponent n (a+r) (c+q) ψ
  let T := A*H^Fintype.card κ*(X^e*len^(-loss))
  have hT : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (mul_nonneg hA.le (pow_nonneg hH.le _))
      (mul_nonneg (Real.rpow_nonneg hXp.le _) (Real.rpow_nonneg hlen.le _))
  have hd := original_tuple_clearing (a+r) (c+q) k b d u v X B E ψ R hXp hB hE hR hBE hR2 hs hb
  have hN : 0 < n.choose 2 := Nat.choose_pos hn
  have hpow := hscale (n.choose 2) X (f+e) len loss (p : ℝ) hN hX hlen hprime
  have hover : ‖(∏ i, (d i : ℂ)^(a+r)*(u i : ℂ)^(c+q))*(Z^(2*(a+r)+3*(c+q)))^n‖*T <
      (p : ℝ)^n.choose 2*(K*H^Fintype.card κ) := calc
    _ ≤ (U*X^f)*T := mul_le_mul_of_nonneg_right hd hT
    _ = (A*U/K*(X^(f+e)*len^(-loss)))*(K*H^Fintype.card κ) := by
      rw [Real.rpow_add hXp]
      dsimp [T]
      field_simp
      <;> ring
    _ < _ := mul_lt_mul_of_pos_right hpow (mul_pos hK (pow_pos hH _))
  exact rankLoss F p b d u v R T hF hprim hp hR (fun t ht => by
    obtain ⟨hr,hq⟩ := hsupp t ht
    exact shapeExponent_exists r q t hr hq)
    (fun i => (hs i).2.1) (fun i => (hs i).2.2.1) hzero hgood hsame hupper hover

end
end E365Global
