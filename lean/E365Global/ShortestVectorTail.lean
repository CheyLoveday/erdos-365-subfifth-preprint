import E365Global.UnimodularLattice
import E365M1.AngularWindows

/-! Count short vectors on the original finite angular grid, including index
3M in both orientations. Overlapping rational windows only overcount. -/
namespace E365Global
open E365M1
noncomputable section

def angularSeed (M j : ℕ) (reverse : Bool) : ℝ :=
  let w := Real.sqrt (gridLeft M j)
  if reverse then 1/w else w

private theorem seed_spec (M j : ℕ) (hM : 0 < M) (hj : j ∈ Finset.range (3*M+1))
    (reverse : Bool) :
    1/2 ≤ angularSeed M j reverse ∧ angularSeed M j reverse ≤ 2 ∧
    gridLeft M j = (if reverse then 1/(angularSeed M j reverse)^2
                    else (angularSeed M j reverse)^2) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hj' : (j : ℝ) ≤ 3*M := by
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hlo : (1/2 : ℝ) ≤ gridLeft M j := by
    unfold gridLeft
    exact le_add_of_nonneg_right (by positivity)
  have hhi : gridLeft M j ≤ 2 := by
    unfold gridLeft
    have hh : (j : ℝ)/(2*M) ≤ 3/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  let w := Real.sqrt (gridLeft M j)
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hw2 : w^2 = gridLeft M j := Real.sq_sqrt (by linarith)
  have ha : (1/2 : ℝ) ≤ w := (sq_le_sq₀ (by norm_num) hw.le).1 (by rw [hw2]; linarith)
  have hb : w ≤ 2 := (sq_le_sq₀ hw.le (by norm_num)).1 (by rw [hw2]; linarith)
  cases reverse
  · exact ⟨ha, hb, hw2.symm⟩
  · change 1/2 ≤ 1/w ∧ 1/w ≤ 2 ∧ gridLeft M j = 1/(1/w)^2
    refine ⟨(div_le_div_iff₀ (by norm_num) hw).2 (by linarith),
      (div_le_iff₀ hw).2 (by linarith), ?_⟩
    rw [← hw2]
    field_simp

private def seedWindow (M : ℕ) (reverse : Bool) (D p e : ℝ) : Finset ℕ :=
  (Finset.range (3*M+1)).filter fun j => |p-D*angularSeed M j reverse| ≤ e

private theorem seedWindow_card (M : ℕ) (hM : 0 < M) (reverse : Bool) (D p e : ℝ)
    (hD : 0 < D) (he : 0 < e) (hmesh : D ≤ M*e) :
    ((seedWindow M reverse D p e).card : ℝ) ≤ 261*M*e/D := by
  classical
  let S := seedWindow M reverse D p e
  let lo := max (1/2 : ℝ) ((p-e)/D)
  let hi := min (2 : ℝ) ((p+e)/D)
  have bounds (j : ℕ) (hj : j ∈ S) : lo ≤ angularSeed M j reverse ∧ angularSeed M j reverse ≤ hi := by
    obtain ⟨hj', h⟩ := Finset.mem_filter.mp hj
    obtain ⟨h₁, h₂, _⟩ := seed_spec M j hM hj' reverse
    obtain ⟨hl, hr⟩ := abs_le.mp h
    exact ⟨max_le h₁ ((div_le_iff₀ hD).2 (by linarith [mul_comm D (angularSeed M j reverse)])),
      le_min h₂ ((le_div_iff₀ hD).2 (by linarith [mul_comm D (angularSeed M j reverse)]))⟩
  by_cases hS : S.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hS
    have hle := (bounds j₀ hj₀).1.trans (bounds j₀ hj₀).2
    have sub : S ⊆ angularGridWindow M reverse lo hi := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).1
      have hc := (seed_spec M j hM hj' reverse).2.2
      have hr : gridLeft M j ≤ gridRight M j := by
        unfold gridRight
        have hl : 0 ≤ gridLeft M j := by unfold gridLeft; positivity
        exact le_mul_of_one_le_right hl (le_add_of_nonneg_right (by positivity))
      exact angular_grid_window_contains M j reverse lo hi _ _ (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
        (bounds j hj).1 (bounds j hj).2 hc hj' le_rfl hr
    have hc : (S.card : ℝ) ≤ ((angularGridWindow M reverse lo hi).card : ℝ) := by
      exact_mod_cast Finset.card_le_card sub
    have width : hi-lo ≤ 2*e/D := by
      calc
        hi-lo ≤ (p+e)/D - (p-e)/D := sub_le_sub (min_le_right _ _) (le_max_right _ _)
        _ = 2*e/D := by ring
    have upper := hc.trans (angular_grid_window_card M hM reverse lo hi (le_max_left _ _) hle (min_le_left _ _))
    have hw := mul_le_mul_of_nonneg_left width (by positivity : 0 ≤ 128*(M : ℝ))
    apply (le_div_iff₀ hD).2
    have hh : (S.card : ℝ) ≤ 128*M*(2*e/D)+5 := by linarith
    calc
      (S.card : ℝ)*D ≤ (128*M*(2*e/D)+5)*D := mul_le_mul_of_nonneg_right hh hD.le
      _ = 256*M*e+5*D := by field_simp <;> ring
      _ ≤ 261*M*e := by linarith
  · change (S.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- Strict L2 for the actual original grid. The mesh hypothesis is precisely
`1/M ≤ Δ` in multiplicative form. -/
theorem shortestVector_tail (M : ℕ) (hM : 0 < M) (reverse : Bool) (R Δ v : ℝ)
    (hR : 1 ≤ R) (hΔ : 0 < Δ) (hsmall : R*Δ ≤ 1) (hmesh : 1 ≤ (M : ℝ)*Δ)
    (hv : 0 < v) (hv₁ : v ≤ 1) :
    (((Finset.range (3*M+1)).filter fun j =>
      shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse) < v).card : ℝ)
      ≤ 1044*M*v^2 := by
  classical
  let s := Real.sqrt (R*Δ)
  have hR₀ : 0 < R := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hR₀ hΔ)
  have hs2 : s^2 = R*Δ := Real.sq_sqrt (mul_nonneg hR₀.le hΔ.le)
  have hs₁ : s ≤ 1 := (sq_le_sq₀ hs.le zero_le_one).1 (by rw [hs2]; linarith)
  have he : 0 < v*s := mul_pos hv hs
  have he₁ : v*s ≤ 1 := by simpa using mul_le_mul hv₁ hs₁ hs.le zero_le_one
  let bad := (Finset.range (3*M+1)).filter fun j => shortestLength s (R*angularSeed M j reverse) < v
  let Q := Finset.range ⌊v/s⌋₊
  let D (k : ℕ) := R*((k : ℝ)+1)
  let P (k : ℕ) := Finset.range (⌊3*D k⌋₊+1)
  let U (k : ℕ) := (P k).biUnion fun p => seedWindow M reverse (D k) p (v*s)
  have hD (k : ℕ) : 1 ≤ D k := by
    dsimp [D]
    nlinarith [mul_nonneg hR₀.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have sub : bad ⊆ Q.biUnion U := by
    intro j hj
    obtain ⟨hj', h⟩ := Finset.mem_filter.mp hj
    obtain ⟨p, q, hq, hmax, hp⟩ := shortestLength_lt_witness s _ v hs hs₁ hv₁ h
    cases q with
    | zero => omega
    | succ k =>
      have hk : k ∈ Q := Finset.mem_range.mpr (by
        have hn : k.succ ≤ ⌊v/s⌋₊ := (Nat.le_floor_iff (div_nonneg hv.le hs.le)).2 hmax
        omega)
      have hp' : |(p : ℝ)-D k*angularSeed M j reverse| < v*s := by
        simpa only [D, Nat.cast_succ, mul_right_comm, mul_assoc, mul_comm, mul_left_comm] using hp
      obtain ⟨hylo, hyhi, _⟩ := seed_spec M j hM hj' reverse
      have hd : 0 < D k := lt_of_lt_of_le zero_lt_one (hD k)
      have hpy := abs_lt.mp hp'
      have hp₀ : (-1 : ℝ) < p := by
        linarith [mul_nonneg hd.le (show 0 ≤ angularSeed M j reverse by linarith)]
      have hpℤ : (-1 : ℤ) < p := by exact_mod_cast hp₀
      lift p to ℕ using (show 0 ≤ p by omega)
      have hpmax : (p : ℝ) ≤ 3*D k := by
        simp only [Int.cast_natCast] at hpy
        nlinarith [mul_le_mul_of_nonneg_left hyhi hd.le, hD k]
      have hpm : p ∈ P k := Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_floor_iff (by positivity : 0 ≤ 3*D k)).2 hpmax))
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_biUnion.mpr ⟨p, hpm,
        Finset.mem_filter.mpr ⟨hj', by simpa only [Int.cast_natCast] using hp'.le⟩⟩⟩
  have perQ (k : ℕ) (hk : k ∈ Q) : ((U k).card : ℝ) ≤ 1044*M*(v*s) := by
    have hd := hD k
    have hd₀ : 0 < D k := by linarith
    have hn : k+1 ≤ ⌊v/s⌋₊ := Finset.mem_range.mp hk
    have hq : (k : ℝ)+1 ≤ v/s := by
      have hh : ((k+1 : ℕ) : ℝ) ≤ v/s := (Nat.le_floor_iff (div_nonneg hv.le hs.le)).1 hn
      simpa using hh
    have hscale : D k ≤ (M : ℝ)*(v*s) := by
      calc
        D k ≤ (M*Δ)*D k := le_mul_of_one_le_left hd₀.le hmesh
        _ = M*(R*Δ)*((k : ℝ)+1) := by dsimp [D]; ring
        _ = (M*s)*(((k : ℝ)+1)*s) := by rw [← hs2]; ring
        _ ≤ (M*s)*v := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).1 hq) (by positivity)
        _ = _ := by ring
    have hpc : ((P k).card : ℝ) ≤ 4*D k := by
      simp only [P, Finset.card_range, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (by positivity : 0 ≤ 3*D k)]
    have hu : ((U k).card : ℝ) ≤ ∑ p ∈ P k, ((seedWindow M reverse (D k) p (v*s)).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := P k) (t := fun p : ℕ => seedWindow M reverse (D k) p (v*s)))
    calc
      ((U k).card : ℝ) ≤ _ := hu
      _ ≤ ∑ _p ∈ P k, 261*M*(v*s)/D k :=
        Finset.sum_le_sum fun p _ => seedWindow_card M hM reverse (D k) p _ hd₀ he hscale
      _ = ((P k).card : ℝ)*(261*M*(v*s)/D k) := by simp
      _ ≤ 4*D k*(261*M*(v*s)/D k) := mul_le_mul_of_nonneg_right hpc (by positivity)
      _ = _ := by field_simp <;> ring
  have hc : (bad.card : ℝ) ≤ ((Q.biUnion U).card : ℝ) := by exact_mod_cast Finset.card_le_card sub
  have hu : ((Q.biUnion U).card : ℝ) ≤ ∑ k ∈ Q, ((U k).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := Q) (t := U))
  have hqc : (Q.card : ℝ) ≤ v/s := by simpa [Q] using Nat.floor_le (div_nonneg hv.le hs.le)
  calc
    (bad.card : ℝ) ≤ _ := hc.trans hu
    _ ≤ ∑ _k ∈ Q, 1044*M*(v*s) := Finset.sum_le_sum perQ
    _ = (Q.card : ℝ)*(1044*M*(v*s)) := by simp
    _ ≤ (v/s)*(1044*M*(v*s)) := mul_le_mul_of_nonneg_right hqc (by positivity)
    _ = _ := by field_simp <;> ring

theorem shortestVector_closed_tail (M : ℕ) (hM : 0 < M) (reverse : Bool) (R Δ v : ℝ)
    (hR : 1 ≤ R) (hΔ : 0 < Δ) (hsmall : R*Δ ≤ 1) (hmesh : 1 ≤ (M : ℝ)*Δ)
    (hv : 0 < v) (hv₁ : v ≤ 1) :
    (((Finset.range (3*M+1)).filter fun j =>
      shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse) ≤ v).card : ℝ)
      ≤ 4176*M*v^2 := by
  classical
  let I := Finset.range (3*M+1)
  let L := fun j => shortestLength (Real.sqrt (R*Δ)) (R*angularSeed M j reverse)
  change ((I.filter fun j => L j ≤ v).card : ℝ) ≤ _
  by_cases h : 2*v ≤ 1
  · have sub : (I.filter fun j => L j ≤ v) ⊆ I.filter (fun j => L j < 2*v) := by
      intro j hj
      obtain ⟨hi, hl⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hi, by linarith⟩
    have hc : ((I.filter fun j => L j ≤ v).card : ℝ) ≤
        ((I.filter fun j => L j < 2*v).card : ℝ) := by exact_mod_cast Finset.card_le_card sub
    calc
      _ ≤ _ := hc.trans (shortestVector_tail M hM reverse R Δ (2*v) hR hΔ hsmall hmesh (by positivity) h)
      _ = _ := by ring
  · have hcard : ((I.filter fun j => L j ≤ v).card : ℝ) ≤ (I.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset (fun j => L j ≤ v) I)
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
    have hI : (I.card : ℝ) ≤ 4*M := by simp [I] <;> linarith
    have hv2 : 1/4 ≤ v^2 :=
      (by nlinarith [mul_nonneg (show 0 ≤ v-1/2 by linarith) (show 0 ≤ v+1/2 by linarith)])
    calc
      _ ≤ 4*(M : ℝ) := hcard.trans hI
      _ ≤ (4176*v^2)*M := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
      _ = _ := by ring

end
end E365Global
