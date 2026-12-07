import E365Global.LeastShift
import E365Global.OccupiedMinor

/-! Select and order the actual least-weight shifts. The constant in the
minor bound is fixed over the finite family of all such ordered selections. -/

namespace E365Global
open P0365Subquarter Polynomial
noncomputable section

abbrev ChartMode (a c : ℕ) := Fin c × Fin a

def chartModePair {a c : ℕ} (e : ChartMode a c) : ℕ × ℕ := (e.2.val,e.1.val)

def chartModeExponent {a c : ℕ} (e : ChartMode a c) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 e.2.val + Finsupp.single 1 e.1.val

@[simp] theorem chartModeExponent_first {a c : ℕ} (e : ChartMode a c) :
    chartModeExponent e 0 = e.2.val := by simp [chartModeExponent]

@[simp] theorem chartModeExponent_second {a c : ℕ} (e : ChartMode a c) :
    chartModeExponent e 1 = e.1.val := by simp [chartModeExponent]

theorem chartModePair_injective (a c : ℕ) : Function.Injective (@chartModePair a c) := by
  intro e f h
  exact Prod.ext (Fin.ext (congrArg Prod.snd h)) (Fin.ext (congrArg Prod.fst h))

private theorem common_positive_constant {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ a i := by
  classical
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ a h
    exact ⟨a i, ha i, fun j => hi j (Finset.mem_univ j)⟩
  · exact ⟨1, zero_lt_one, fun i => (h ⟨i,Finset.mem_univ i⟩).elim⟩

/-- One positive constant for the scaled cusp minor on the whole coefficient
rectangle, independently of the real profile and the factor. -/
theorem uniform_cusp_shift_minor (r q l a c B : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (sh : Fin l → ChartMode a c)
      (_horder : StrictMono (fun j => (sh j).2.val+B*(sh j).1.val))
      (F : SourcePolynomial) (_hP : cuspRestriction F ≠ 0)
      (_hsupp : ∀ e ∈ F.support, e 0 ≤ r ∧ e 1 ≤ q)
      (X m R y H : ℝ) (_hX : 0 < X) (_hR : 0 < R) (_hH : 0 < H) (_hsmall : R*X^(-m) ≤ 1)
      (_ha : ∀ j, (sh j).2.val+(2*r+3*q) < a) (_hc : ∀ j, (sh j).1.val+q < c),
      let D := 2*r+3*q
      let t := X^(-m)
      let P := C (C H⁻¹)*normalizedEquation F D R 1 y (R^3)
      let w := fun e : ChartMode a c => (e.2.val : ℝ)*m+e.1.val
      let S := rectangleCoefficients a c (fun j => chartMonomial (chartModeExponent (sh j))*P)
      let cD := ((D+1 : ℕ) : ℝ)*(4*((D+1 : ℕ) : ℝ))^D
      ∃ L : Matrix (Fin l) (ChartMode a c) ℂ, (∀ i j, ‖L i j‖ ≤ 1) ∧
        c₀*(((Real.sqrt t*shortestLength (Real.sqrt (R*t)) (R*y))^D/cD)^l)*
          X^(-(∑ j, modeWeight m (chartModePair (sh j)))) ≤ H^l*‖(L*scaleModes X w S).det‖ := by
  classical
  let ordered := {sh : Fin l → ChartMode a c //
    StrictMono (fun j => (sh j).2.val+B*(sh j).1.val)}
  letI : Fintype ordered := Fintype.ofFinite ordered
  let orderFor (sh : ordered) :
      StrictMono (fun j => (chartModeExponent (sh.val j)) 0 + B*(chartModeExponent (sh.val j)) 1) := by
    simpa only [chartModeExponent_first,chartModeExponent_second] using sh.property
  let provider (sh : ordered) := nonzero_cusp_shift_minor r q l
    (chartModeExponent ∘ sh.val) B (orderFor sh)
  let K (sh : ordered) := (provider sh).choose
  have hK (sh : ordered) : 0 < K sh := (provider sh).choose_spec.1
  obtain ⟨c₀,hc₀,hmin⟩ := common_positive_constant K hK
  refine ⟨c₀,hc₀,?_⟩
  intro sh ho F hP hsupp X m R y H hX hR hH hsmall ha hc D t P w S cD
  let sh' : ordered := ⟨sh,ho⟩
  obtain ⟨L, hL, hdet⟩ := (provider sh').choose_spec.2 F hP hsupp
    X m R y H hX hR hH hsmall a c (by
      simpa only [Function.comp_apply,chartModeExponent_first] using ha) (by
      simpa only [Function.comp_apply,chartModeExponent_second] using hc)
  refine ⟨L,hL,?_⟩
  have ht : 0 < t := Real.rpow_pos_of_pos hX _
  have hRΔ : 0 < Real.sqrt (R*t) := Real.sqrt_pos.2 (mul_pos hR ht)
  have hp : 0 ≤ shortestLength (Real.sqrt (R*t)) (R*y) :=
    hRΔ.le.trans (scale_le_shortestLength _ _ hRΔ (by simpa using Real.sqrt_le_sqrt hsmall))
  have hcD : 0 < cD := by dsimp [cD,D]; positivity
  have hTerm : 0 ≤ (((Real.sqrt t*shortestLength (Real.sqrt (R*t)) (R*y))^D/cD)^l) :=
    pow_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Real.sqrt_nonneg t) hp) _) hcD.le) _
  have hPow : 0 ≤ X^(-(∑ j, modeWeight m (chartModePair (sh j)))) := Real.rpow_nonneg hX.le _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmin sh') hTerm) hPow).trans
  simpa only [Function.comp_apply,chartModeExponent_first,chartModeExponent_second,modeWeight,
    chartModePair,K,sh',D,t,P,w,S,cD] using hdet

/-- A selected set may be reindexed by the coefficient code independently
of ties in the real weights. Every injective augmented column selection
has a sum of weights at least the selected shift weights plus the budget. -/
theorem choosable_shift_modes (ψ : ℝ) (hlo : 51/200 ≤ ψ) (hhi : ψ ≤ 463/1000)
    (r q : ℕ) (hp : (r,q) ∈ shapes) :
    ∃ sh : Fin (shifts r q) → ChartMode 7349 1282,
      StrictMono (fun i => (sh i).2.val+7349*(sh i).1.val) ∧
      (∀ i, (sh i).2.val+(2*r+3*q) < 7349 ∧ (sh i).1.val+q < 1282) ∧
      ∀ (n : ℕ) (f : Fin n ⊕ Fin (shifts r q) → ChartMode 7349 1282), Function.Injective f →
        (∑ j, modeWeight (mesh ψ) (chartModePair (sh j))) +
            (n : ℝ)*(Real.sqrt (2*mesh ψ*shifts r q)-1-mesh ψ) ≤
          ∑ j, modeWeight (mesh ψ) (chartModePair (f j)) := by
  classical
  have hk : shifts r q ≤ 4096*512 := by
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h <;> cases h <;> norm_num [shifts,rectangle]
  obtain ⟨hmlo,hmhi⟩ := mesh_bounds ψ hlo hhi
  have hm : 0 < mesh ψ := by linarith
  obtain ⟨A,hA,hsmall,hmin⟩ := least_real_weight_shifts (mesh ψ) hmlo hmhi (shifts r q) hk
  obtain ⟨ss, hsA, hfull, hmono⟩ := enumerate_weight_shifts A (shifts r q) 7349 hA
    (fun e he => lt_trans (hsmall e he).1 (by decide))
  have hrect (i : Fin (shifts r q)) : (ss i).1+(2*r+3*q) < 7349 ∧ (ss i).2+q < 1282 := by
    have hs := least_shift_rectangle ψ hlo hhi r q hp (ss i).1 (ss i).2 (fun T hT => by
      rw [← hA]
      exact card_strictly_lighter_than_shift _ A hmin (ss i) (hsA i) T hT)
    exact ⟨hs.1, hs.2.1⟩
  let sh (i : Fin (shifts r q)) : ChartMode 7349 1282 :=
    (⟨(ss i).2, (hsmall _ (hsA i)).2.trans (by decide)⟩,
     ⟨(ss i).1, (hsmall _ (hsA i)).1.trans (by decide)⟩)
  refine ⟨sh, hmono, hrect, ?_⟩
  intro n f hf
  let w := modeWeight (mesh ψ)
  let used := Finset.univ.image (chartModePair ∘ f)
  have hfi : Function.Injective (chartModePair ∘ f) := (chartModePair_injective _ _).comp hf
  have hsI : Function.Injective ss := fun i j h => hmono.injective (congrArg
    (fun e : ℕ × ℕ => e.1+7349*e.2) h)
  have hA' : Finset.univ.image ss = A := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hsA i, hfull a⟩
  have hc : used.card = A.card + n := by
    rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, hA, Nat.add_comm]
  by_cases hN : A.Nonempty
  · obtain ⟨e,he,ht⟩ := Finset.exists_max_image A w hN
    have ht0 : 0 ≤ w e := by dsimp [w,modeWeight]; positivity
    have hb := real_weight_difference (mesh ψ) (w e) hm ht0 A used n hc ht
      (fun z _ hz => hmin e he z hz)
    rw [← hA', Finset.sum_image (fun i _ j _ h => hsI h),
      show used = Finset.univ.image (chartModePair ∘ f) from rfl,
      Finset.sum_image (fun i _ j _ h => hfi h),
      Finset.card_image_of_injective _ hsI, Finset.card_univ,Fintype.card_fin] at hb
    simpa only [sh,chartModePair,Function.comp_apply,w] using hb
  · have hz : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hN
    have hk₀ : shifts r q = 0 := by rw [← hA, hz]; rfl
    have hp₀ : 0 < shifts r q := by
      simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with h|h|h|h|h|h|h|h <;> cases h <;> norm_num [shifts, rectangle]
    omega

end
end E365Global
