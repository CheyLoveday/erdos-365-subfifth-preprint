import E365M1.IndexedGrid
import E365Global.CompactCover
import Mathlib.Tactic.NormNum

/-! Connect the finite grid to the original box and retain the grid index in
the coarsely factored cover used by M1.07. -/
namespace E365Global
open P0365Subquarter E365M1

noncomputable section

def sourceGridLeft (B E : ℝ) (M j : ℕ) : ℝ := (B / E) * gridLeft M j

theorem source_grid_left_pos (B E : ℝ) (hB : 0 < B) (hE : 0 < E) (M j : ℕ) :
    0 < sourceGridLeft B E M j := by
  unfold sourceGridLeft gridLeft
  positivity

theorem original_grid_covers_box (X B E : ℝ) (hB : 0 < B) (hE : 0 < E)
    (M : ℕ) (hM : 0 < M) (n b d : ℕ) (hbox : actualRealBox X B E n b d) :
    ∃ j ∈ Finset.range (3 * M + 1), actualDirectInterval (sourceGridLeft B E M j) M b d := by
  obtain ⟨_, _, hb, hb', hd, hd'⟩ := hbox
  have hd₀ : (0 : ℝ) < d := hE.trans_le hd
  have hA : 0 < B / E := div_pos hB hE
  have hmin : B / (2 * E) ≤ (b : ℝ) / d := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * E) hd₀).2
    exact (mul_le_mul_of_nonneg_left hd' hB.le).trans
      (mul_le_mul_of_nonneg_right hb (by positivity))
  have hmax : (b : ℝ) / d ≤ (2 * B) / E := by
    apply (div_le_div_iff₀ hd₀ hE).2
    exact (mul_le_mul_of_nonneg_right hb' hE.le).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  have hlo : (1 / 2 : ℝ) ≤ ((b : ℝ) / d) / (B / E) := by
    apply (le_div_iff₀ hA).2
    calc
      (1 / 2 : ℝ) * (B / E) = B / (2 * E) := by ring
      _ ≤ (b : ℝ) / d := hmin
  have hhi : ((b : ℝ) / d) / (B / E) ≤ 2 := by
    apply (div_le_iff₀ hA).2
    simpa only [mul_div_assoc] using hmax
  obtain ⟨j, hj, jl, jr⟩ := grid_covers_normalized_ratio M hM _ hlo hhi
  refine ⟨j, hj, ?_, ?_⟩
  · simpa only [sourceGridLeft, mul_comm] using (le_div_iff₀ hA).mp jl
  · have h := (div_le_iff₀ hA).mp jr
    unfold gridRight at h
    calc
      (b : ℝ) / d ≤ (gridLeft M j * (1 + 1 / (M : ℝ))) * (B / E) := h
      _ = sourceGridLeft B E M j * (1 + 1 / (M : ℝ)) := by unfold sourceGridLeft; ring

/-- Keep the actual interval index and bounded factor list for every source. -/
def CompactIndexedOccurrenceCover : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ D N : ℕ, 0 < D ∧ ∃ H X₀ : ℝ, 0 < H ∧ 32 ≤ X₀ ∧
      ∀ X ψ B E : ℝ, X₀ ≤ X → productCutoff/2 ≤ ψ → ψ ≤ (2/3)*(1-productCutoff/2) →
        0 < B → 0 < E → B*E = X^ψ →
        ∀ (S : Finset ℕ) (b d u v : ℕ → ℕ),
          (∀ n ∈ S, PairSource n (b n) (d n) (u n) (v n)) →
          (∀ n ∈ S, actualRealBox X B E n (b n) (d n)) →
          let M := roundedHeight X ψ δ
          ∃ factors : ℕ → Finset SourcePolynomial,
            (∀ j ∈ Finset.range (3*M+1), (factors j).card ≤ D ∧
                ∀ F ∈ factors j, 0 < F.totalDegree ∧ F.totalDegree ≤ D ∧
                  coarseIntegralPrimitive F ∧ Irreducible (coarseRationalPolynomial F) ∧
                  ∀ e, |(F.coeff e : ℝ)| ≤ H * X^N) ∧
            ∀ n ∈ S, ∃ j ∈ Finset.range (3*M+1), ∃ F ∈ factors j,
              actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n) ∧
              polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0

theorem compact_indexed_occurrence_cover : CompactIndexedOccurrenceCover := by
  classical
  intro δ hδ hδ₁
  obtain ⟨D, N, hD, H, X₀, hH, hX₀, hcoarse⟩ := compact_coarse_polynomial δ hδ hδ₁
  obtain ⟨K, hK, hfactor⟩ := uniform_primitive_factor_cover D (N : ℝ) H (by positivity) hH.le
  refine ⟨D, N, hD, K, X₀, hK, hX₀, ?_⟩
  intro X ψ B E hX hψlo hψhi hB hE hBE S b d u v hs hb M
  have hρ : 0 < productCutoff := by norm_num [productCutoff]
  have hX1 : 1 ≤ X := by linarith
  have hM : 0 < M := by
    have h := (rounded_height_bounds X ψ δ hX1 (by linarith) (by linarith) hδ.le).1
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by exact_mod_cast h)
  let T (j : ℕ) := S.filter (fun n => actualDirectInterval (sourceGridLeft B E M j) M (b n) (d n))
  have hpart (j : ℕ) : ∃ fs : Finset SourcePolynomial,
      fs.card ≤ D ∧ (∀ F ∈ fs, 0 < F.totalDegree ∧ F.totalDegree ≤ D ∧
        coarseIntegralPrimitive F ∧ Irreducible (coarseRationalPolynomial F) ∧
        ∀ e, |(F.coeff e : ℝ)| ≤ K * X^N) ∧
      ∀ n ∈ T j, ∃ F ∈ fs, polynomialValue F (sourcePoint (b n) (d n) (u n) (v n)) = 0 := by
    obtain ⟨F, hF, hFD, hFC, hFzero⟩ := hcoarse X ψ B E (sourceGridLeft B E M j) hX hψlo hψhi hB hE
      (source_grid_left_pos B E hB hE M j) hBE (T j) b d u v
      (fun n hn => hs n (Finset.mem_filter.mp hn).1) (fun n hn => hb n (Finset.mem_filter.mp hn).1)
      (fun _ hn => (Finset.mem_filter.mp hn).2)
    obtain ⟨fs, hfs, hfsF, hzeros⟩ := hfactor X hX1 F hF hFD
      (by simpa only [Real.rpow_natCast] using hFC)
    refine ⟨fs, hfs, ?_, fun n hn => hzeros _ (hFzero n hn)⟩
    intro F hF
    obtain ⟨_, hd, hD, hp, hi, hh⟩ := hfsF F hF
    exact ⟨hd, hD, hp, hi, by simpa only [Real.rpow_natCast] using hh⟩
  refine ⟨fun j => (hpart j).choose, ?_, ?_⟩
  · intro j _
    exact ⟨(hpart j).choose_spec.1, (hpart j).choose_spec.2.1⟩
  · intro n hn
    obtain ⟨j, hj, hi⟩ := original_grid_covers_box X B E hB hE M hM n (b n) (d n) (hb n hn)
    obtain ⟨F, hF, hval⟩ := (hpart j).choose_spec.2.2 n (Finset.mem_filter.mpr ⟨hn, hi⟩)
    exact ⟨j, hj, F, hF, hi, hval⟩

end
end E365Global
