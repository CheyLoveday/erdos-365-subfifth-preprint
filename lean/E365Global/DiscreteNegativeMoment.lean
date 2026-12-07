import E365Global.ShortestVectorTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum

/-! The finite dyadic summation in §3. Each index occurs with its original
multiplicity, even if two choices yield the same length. -/
namespace E365Global
noncomputable section

def momentRatio (α : ℝ) : ℝ := (1/2 : ℝ)^(-α)

def momentConstant (α : ℝ) : ℝ := 4 + 4176 * momentRatio α / (1 - momentRatio α/4)

private theorem pow_negative (α : ℝ) (n : ℕ) :
    (((1/2 : ℝ)^n) : ℝ)^(-α) = momentRatio α ^ n := by
  unfold momentRatio
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by norm_num)]

/-- Finite tail-to-moment transfer with an explicit constant. The lower
scale only determines the finite stopping depth and disappears from the bound. -/
theorem negativeMoment_of_tail {ι : Type*} (I : Finset ι) (L : ι → ℝ)
    (M s α : ℝ) (hM : 0 ≤ M) (hs : 0 < s) (hα : 0 < α) (hα₂ : α < 2)
    (hcard : (I.card : ℝ) ≤ 4*M) (hlow : ∀ i ∈ I, s ≤ L i)
    (htail : ∀ v : ℝ, 0 < v → v ≤ 1 →
      ((I.filter fun i => L i ≤ v).card : ℝ) ≤ 4176*M*v^2) :
    ∑ i ∈ I, (L i)^(-α) ≤ momentConstant α * M := by
  classical
  let t : ℝ := 1/2
  let r := momentRatio α
  have ht : 0 < t := by norm_num [t]
  have ht₁ : t < 1 := by norm_num [t]
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hr₄ : r < 4 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt ht ht₁ (show -(2 : ℝ) < -α by linarith)
    have hf : t^(-(2 : ℝ)) = 4 := by rw [Real.rpow_neg ht.le, Real.rpow_two]; norm_num [t]
    change t^(-α) < 4
    rwa [← hf]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hs ht₁
  let term (i : ι) (k : ℕ) := if L i ≤ t^k then r^(k+1) else 0
  have hnneg (i : ι) (k : ℕ) : 0 ≤ term i k := by dsimp [term]; split_ifs <;> positivity
  have hp (i : ι) (hi : i ∈ I) : (L i)^(-α) ≤ 1 + ∑ k ∈ Finset.range N, term i k := by
    by_cases h₁ : L i ≤ 1
    · obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near_of_lt_one (hs.trans_le (hlow i hi)) h₁ ht ht₁
      have hk : k < N := by
        by_contra! hbad
        exact (not_le_of_gt (hN.trans_le (hlow i hi))) (hk₂.trans (pow_le_pow_of_le_one ht.le ht₁.le hbad))
      have hb := Real.rpow_le_rpow_of_nonpos (pow_pos ht (k+1)) hk₁.le (neg_nonpos.mpr hα.le)
      have he : (t^(k+1))^(-α) = r^(k+1) := pow_negative α (k+1)
      have hsum := Finset.single_le_sum (f := term i) (fun j _ => hnneg i j) (Finset.mem_range.mpr hk)
      have hterm : term i k = r^(k+1) := if_pos hk₂
      rw [hterm] at hsum
      linarith
    · have hb := Real.rpow_le_rpow_of_nonpos zero_lt_one (le_of_lt (lt_of_not_ge h₁)) (neg_nonpos.mpr hα.le)
      rw [Real.one_rpow] at hb
      exact hb.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => hnneg i k)))
  have hcolumn (k : ℕ) : ∑ i ∈ I, term i k ≤ (4176*M*r)*(r/4)^k := by
    have hv₁ : t^k ≤ 1 := pow_le_one₀ ht.le ht₁.le
    have hc := htail (t^k) (pow_pos ht k) hv₁
    have he : ∑ i ∈ I, term i k = ((I.filter fun i => L i ≤ t^k).card : ℝ) * r^(k+1) := by
      dsimp only [term]
      rw [← Finset.sum_filter]
      simp
    rw [he]
    calc
      _ ≤ (4176*M*(t^k)^2)*r^(k+1) := mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le _)
      _ = (4176*M*r)*(r/4)^k := by
        have heq : (t^k)^2 = (1/4 : ℝ)^k := by
          rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
          norm_num [t]
        rw [heq, pow_succ, div_eq_mul_inv r 4, mul_pow]
        ring
  have hd : 0 < 1-r/4 := by linarith
  have hgeom : (∑ k ∈ Finset.range N, (r/4)^k) ≤ 1/(1-r/4) := by
    apply (le_div_iff₀ hd).2
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (by positivity) _)
  calc
    ∑ i ∈ I, (L i)^(-α) ≤ ∑ i ∈ I, (1 + ∑ k ∈ Finset.range N, term i k) :=
      Finset.sum_le_sum hp
    _ = (I.card : ℝ) + ∑ k ∈ Finset.range N, ∑ i ∈ I, term i k := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := I) (t := Finset.range N)]
      simp
    _ ≤ 4*M + ∑ k ∈ Finset.range N, (4176*M*r)*(r/4)^k :=
      add_le_add hcard (Finset.sum_le_sum fun k _ => hcolumn k)
    _ ≤ 4*M + (4176*M*r)*(1/(1-r/4)) := by
      rw [← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 4176*M*r))
    _ = momentConstant α*M := by unfold momentConstant; dsimp [r]; ring

/-- L3 on all original indices in either orientation, for every real
exponent in the open integrability interval. -/
theorem shortestVector_negativeMoment (M : ℕ) (hM : 0 < M) (reverse : Bool) (R Δ α : ℝ)
    (hR : 1 ≤ R) (hΔ : 0 < Δ) (hsmall : R*Δ ≤ 1) (hmesh : 1 ≤ (M : ℝ)*Δ)
    (hα : 0 < α) (hα₂ : α < 2) :
    ∑ j ∈ Finset.range (3*M+1),
      (shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse))^(-α)
      ≤ momentConstant α*M := by
  let s := Real.sqrt (R*Δ)
  have hR₀ : 0 < R := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hR₀ hΔ)
  have hs₁ : s ≤ 1 := (sq_le_sq₀ hs.le zero_le_one).1 (by
    change Real.sqrt (R*Δ)^2 ≤ _
    rw [Real.sq_sqrt (mul_nonneg hR₀.le hΔ.le)]
    linarith)
  apply negativeMoment_of_tail _ _ (M : ℝ) s α (Nat.cast_nonneg M) hs hα hα₂
  · have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith
  · exact fun j _ => scale_le_shortestLength s (R*angularSeed M j reverse) hs hs₁
  · exact fun v hv hv₁ => shortestVector_closed_tail M hM reverse R Δ v hR hΔ hsmall hmesh hv hv₁

/-- Charge every member of a finite population to at least one original
interval. Overlapping interval populations are permitted. A is a uniform
constant and T is the positive part of the determinant scale for this box. -/
theorem count_of_interval_bounds (M : ℕ) (hM : 0 < M) (reverse : Bool) (R Δ α A T : ℝ)
    (hR : 1 ≤ R) (hΔ : 0 < Δ) (hsmall : R*Δ ≤ 1) (hmesh : 1 ≤ (M : ℝ)*Δ)
    (hα : 0 < α) (hα₂ : α < 2) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (S : Finset ℕ) (starts : ℕ → Finset ℕ)
    (hcover : ∀ n ∈ S, ∃ j ∈ Finset.range (3*M+1), n ∈ starts j)
    (hcount : ∀ j ∈ Finset.range (3*M+1), ((starts j).card : ℝ) ≤
      A*(1+T*(shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse))^(-α))) :
    (S.card : ℝ) ≤ A*M*(4+T*momentConstant α) := by
  classical
  let I := Finset.range (3*M+1)
  let L := fun j => shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse)
  have sub : S ⊆ I.biUnion starts := fun n hn => Finset.mem_biUnion.mpr (hcover n hn)
  have hc : (S.card : ℝ) ≤ ∑ j ∈ I, ((starts j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_biUnion_le (s := I) (t := starts))
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
  have hi : (I.card : ℝ) ≤ 4*M := by simp [I] <;> linarith
  have hsum := shortestVector_negativeMoment M hM reverse R Δ α hR hΔ hsmall hmesh hα hα₂
  calc
    (S.card : ℝ) ≤ _ := hc.trans (Finset.sum_le_sum hcount)
    _ = A*((I.card : ℝ)+T*∑ j ∈ I, (L j)^(-α)) := by
      change (∑ j ∈ I, A*(1+T*(L j)^(-α))) = _
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ A*(4*M+T*(momentConstant α*M)) := mul_le_mul_of_nonneg_left
      (add_le_add hi (mul_le_mul_of_nonneg_left hsum hT)) hA
    _ = _ := by ring

end
end E365Global
