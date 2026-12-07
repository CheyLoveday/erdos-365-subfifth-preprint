import E365Global.ProfileBudget
import E365Global.WeightOrder
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-! Choose the real-weight shifts on the entire quadrant, including ties at
the last weight, and sort them separately by the integer coefficient code. -/

namespace E365Global
noncomputable section

private theorem minimum_weight_subset {ι : Type*} (U : Finset ι) (k : ℕ)
    (hk : k ≤ U.card) (weight : ι → ℝ) :
    ∃ S : Finset ι, S ⊆ U ∧ S.card = k ∧
      ∀ e ∈ S, ∀ f ∈ U, f ∉ S → weight e ≤ weight f := by
  classical
  obtain ⟨A, hAU, hA⟩ := Finset.exists_subset_card_eq hk
  let total (S : Finset ι) := ∑ e ∈ S, weight e
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (U.powersetCard k) total
    ⟨A, Finset.mem_powersetCard.mpr ⟨hAU, hA⟩⟩
  obtain ⟨hSU, hSk⟩ := Finset.mem_powersetCard.mp hS
  refine ⟨S, hSU, hSk, ?_⟩
  intro e he f hf hfS
  let T := insert f (S.erase e)
  have hfT : f ∉ S.erase e := fun h => hfS (Finset.mem_of_mem_erase h)
  have hTU : T ⊆ U :=
    Finset.insert_subset_iff.mpr ⟨hf, (Finset.erase_subset _ _).trans hSU⟩
  have hTc : T.card = k := by
    rw [show T = insert f (S.erase e) from rfl, Finset.card_insert_of_notMem hfT]
    rw [Finset.card_erase_add_one he, hSk]
  have ht := hmin T (Finset.mem_powersetCard.mpr ⟨hTU, hTc⟩)
  change total S ≤ total T at ht
  have hs : (∑ z ∈ S.erase e, weight z) + weight e = total S :=
    Finset.sum_erase_add S weight he
  dsimp [total, T] at ht
  rw [Finset.sum_insert hfT] at ht
  change (∑ z ∈ S.erase e, weight z) + weight e = (∑ z ∈ S, weight z) at hs
  linarith only [ht, hs]

private theorem least_weights_in_rectangle (m : ℝ) (hm : 0 ≤ m)
    (a c u v k : ℕ) (ha : u+1 ≤ a) (hc : v+1 ≤ c)
    (hk : k ≤ (u+1)*(v+1))
    (hcapA : (u : ℝ)*m+v ≤ (a : ℝ)*m)
    (hcapC : (u : ℝ)*m+v ≤ c) :
    ∃ S : Finset (ℕ × ℕ), S.card = k ∧
      (∀ e ∈ S, e.1 < a ∧ e.2 < c) ∧
      (∀ e ∈ S, ∀ f : ℕ × ℕ, f ∉ S → modeWeight m e ≤ modeWeight m f) := by
  classical
  let U := (Finset.range a).product (Finset.range c)
  let V := (Finset.range (u+1)).product (Finset.range (v+1))
  have hv : V.card = (u+1)*(v+1) := by simp [V]
  have hVU : V ⊆ U := by
    intro e he
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (show e ∈ (Finset.range (u+1)).product
      (Finset.range (v+1)) from he)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h₁).trans_le ha),
      Finset.mem_range.mpr ((Finset.mem_range.mp h₂).trans_le hc)⟩
  have hvU : (u+1)*(v+1) ≤ U.card := by
    rw [← hv]
    exact Finset.card_le_card hVU
  obtain ⟨S, hSU, hSk, hmin⟩ := minimum_weight_subset U k
    (hk.trans hvU) (modeWeight m)
  have htrial (e : ℕ × ℕ) (he : e ∈ V) : modeWeight m e ≤ (u : ℝ)*m+v := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (show e ∈ (Finset.range (u+1)).product
      (Finset.range (v+1)) from he)
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp h₁))) hm)
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp h₂)))
  refine ⟨S, hSk, fun e he => ?_, ?_⟩
  · obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (show e ∈ (Finset.range a).product (Finset.range c) from hSU he)
    exact ⟨Finset.mem_range.mp h₁,Finset.mem_range.mp h₂⟩
  intro e he f hf
  by_cases hfU : f ∈ U
  · exact hmin e he f hfU hf
  have hcap : modeWeight m e ≤ (u : ℝ)*m+v := by
    by_contra! h
    have hVM : V ⊆ S := by
      intro z hz
      by_contra hnot
      exact (not_lt_of_ge ((hmin e he z (hVU hz) hnot).trans (htrial z hz))) h
    have hVS : V = S := Finset.eq_of_subset_of_card_le hVM (by rw [hSk, hv]; exact hk)
    exact (not_le_of_gt h) (htrial e (by rwa [hVS]))
  apply hcap.trans
  have hf' : a ≤ f.1 ∨ c ≤ f.2 := by
    by_contra! hn
    exact hfU (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn.1,Finset.mem_range.mpr hn.2⟩)
  unfold modeWeight
  rcases hf' with h | h
  · exact hcapA.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hm).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  · exact hcapC.trans ((Nat.cast_le.mpr h).trans
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hm)))

/-- The comparison includes modes outside the fixed rectangle. -/
theorem least_real_weight_shifts (m : ℝ) (hmlo : 79/500 ≤ m) (hmhi : m ≤ 3/16)
    (k : ℕ) (hk : k ≤ 4096*512) :
    ∃ S : Finset (ℕ × ℕ), S.card = k ∧
      (∀ e ∈ S, e.1 < 7330 ∧ e.2 < 1279) ∧
      (∀ e ∈ S, ∀ f : ℕ × ℕ, f ∉ S → modeWeight m e ≤ modeWeight m f) := by
  refine least_weights_in_rectangle m (by linarith) 7330 1279 4095 511 k
    (by decide) (by decide) hk ?_ ?_ <;> push_cast <;> linarith

/-- The selected shift satisfies the exact premise of the common chart support
bound. This strict comparison allows tied shifts at the cutoff. -/
theorem card_strictly_lighter_than_shift (m : ℝ) (S : Finset (ℕ × ℕ))
    (hmin : ∀ e ∈ S, ∀ f : ℕ × ℕ, f ∉ S → modeWeight m e ≤ modeWeight m f)
    (e : ℕ × ℕ) (he : e ∈ S) (T : Finset (ℕ × ℕ))
    (hT : ∀ z ∈ T, modeWeight m z < modeWeight m e) :
    T.card < S.card := by
  have hsub : T ⊆ S.erase e := by
    intro z hz
    have hlt := hT z hz
    refine Finset.mem_erase.mpr ⟨fun h => (ne_of_lt hlt) (congrArg _ h), ?_⟩
    by_contra hnot
    exact (not_lt_of_ge (hmin e he z hnot)) hlt
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem he)

/-- Real-weight minimization and increasing integer-code order use the same
finite set. The order gives the triangular shifted coefficient minor. -/
theorem enumerate_weight_shifts (S : Finset (ℕ × ℕ)) (k B : ℕ)
    (hS : S.card = k) (hB : ∀ e ∈ S, e.1 < B) :
    ∃ sh : Fin k → ℕ × ℕ, (∀ i, sh i ∈ S) ∧
      (∀ e ∈ S, ∃ i, sh i = e) ∧ StrictMono (fun i => (sh i).1 + B*(sh i).2) := by
  classical
  let pack (e : ℕ × ℕ) := e.1 + B*e.2
  have hinj : Set.InjOn pack (↑S : Set (ℕ × ℕ)) := by
    intro e he f hf h
    have hb₁ := hB e he
    have hb₂ := hB f hf
    have hrem (g : ℕ × ℕ) (hg : g.1 < B) : pack g % B = g.1 := by
      simp [pack, Nat.mul_comm B, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
    have hfirst := congrArg (fun i : ℕ => i % B) h
    rw [hrem e hb₁, hrem f hb₂] at hfirst
    apply Prod.ext hfirst
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hb₁)
      (Nat.add_left_cancel (by simpa only [pack, hfirst] using h))
  let A := S.image pack
  have hc : A.card = k := (Finset.card_image_of_injOn hinj).trans hS
  let ord := A.orderEmbOfFin hc
  have entry (i : Fin k) : ∃ e ∈ S, pack e = ord i :=
    Finset.mem_image.mp (A.orderEmbOfFin_mem hc i)
  let sh (i : Fin k) := (entry i).choose
  have hs (i : Fin k) : sh i ∈ S ∧ pack (sh i) = ord i := (entry i).choose_spec
  refine ⟨sh, fun i => (hs i).1, ?_, ?_⟩
  · intro e he
    have hmem : pack e ∈ A := Finset.mem_image_of_mem pack he
    have hrange : pack e ∈ Set.range ord := by
      rw [show Set.range ord = (↑A : Set ℕ) from A.range_orderEmbOfFin hc]
      exact hmem
    obtain ⟨i, hi⟩ := hrange
    exact ⟨i, hinj (hs i).1 he ((hs i).2.trans hi)⟩
  · intro i j hij
    change pack (sh i) < pack (sh j)
    rw [(hs i).2, (hs j).2]
    exact ord.strictMono hij

end
end E365Global
