import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Count the original signed pairs after the power gap and the
quantitative two-approximation estimate, Stewart (65) and (69)–(72).
The cutoff is applied only after the normalized height crosses 1794. -/
namespace E365Global.Stewart
noncomputable section
set_option autoImplicit false

def normalizedHeight (M y : ℝ) : ℝ := Real.log y / Real.log M - 1

private theorem normalized_start {M y : ℝ} (hM : 1 < M) (hy : M^2 ≤ y) :
    1 ≤ normalizedHeight M y := by
  have hM0 : 0 < M := by linarith
  have h := Real.log_le_log (sq_pos_of_pos hM0) hy
  rw [Real.log_pow] at h
  unfold normalizedHeight
  apply (le_sub_iff_add_le).mpr
  apply (le_div_iff₀ (Real.log_pos hM)).mpr
  norm_num at h ⊢
  linarith

private theorem normalized_gap {M y Y : ℝ} {d : ℕ} (hd : 3 ≤ d)
    (hM : 1 < M) (hy : 0 < y) (hgap : y^(d-1) / M^(d-2) ≤ Y) :
    ((d:ℝ)-1)*normalizedHeight M y ≤ normalizedHeight M Y := by
  have hM0 : 0 < M := by linarith
  have h := Real.log_le_log (div_pos (pow_pos hy _) (pow_pos hM0 _)) hgap
  rw [Real.log_div (pow_ne_zero _ hy.ne') (pow_ne_zero _ hM0.ne'), Real.log_pow,Real.log_pow] at h
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_sub (by omega : 2 ≤ d)] at h
  have clear (v : ℝ) : normalizedHeight M v * Real.log M = Real.log v - Real.log M := by
    unfold normalizedHeight
    rw [sub_mul,div_mul_cancel₀ _ (Real.log_pos hM).ne',one_mul]
  apply (mul_le_mul_iff_of_pos_right (Real.log_pos hM)).mp
  rw [mul_assoc,clear,clear]
  push_cast at h
  linarith only [h]

private theorem chain_card (T : Finset ℝ) (b : ℝ) (hb : 2 ≤ b)
    (start : ∀ z ∈ T, 1 ≤ z)
    (gap : ∀ x ∈ T, ∀ y ∈ T, x < y → b*x ≤ y)
    (span : ∀ x ∈ T, ∀ y ∈ T, x < y → 1794 ≤ x → y ≤ 185*b^2*x) :
    T.card ≤ 21 := by
  by_contra! hN
  let a : Fin T.card → ℝ := T.orderEmbOfFin rfl
  have mem (i) : a i ∈ T := T.orderEmbOfFin_mem rfl i
  have mono : StrictMono a := (T.orderEmbOfFin rfl).strictMono
  let term (i : ℕ) : ℝ := if h : i < T.card then a ⟨i,h⟩ else 0
  have eqn (i) (hi : i < T.card) : term i = a ⟨i,hi⟩ := dif_pos hi
  have step (i) (hi : i+1 < T.card) : b*term i ≤ term (i+1) := by
    rw [eqn i (by omega),eqn (i+1) hi]
    exact gap _ (mem _) _ (mem _) (mono (by exact_mod_cast Nat.lt_succ_self i))
  have stretch (i k : ℕ) (hi : i+k < T.card) : b^k*term i ≤ term (i+k) := by
    induction k with
    | zero => simp [term]
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans (step _ hi)
  have h0 : 1 ≤ term 0 := by rw [eqn 0 (by omega)]; exact start _ (mem _)
  have h11 : 1794 ≤ term 11 := by
    have hh := stretch 0 11 (by omega)
    have hp : (2:ℝ)^11 ≤ b^11 := pow_le_pow_left₀ (by norm_num) hb _
    have hmul := mul_le_mul_of_nonneg_left h0 (show 0 ≤ b^11 by positivity)
    norm_num at hp hh hmul
    linarith
  have hs : term 21 ≤ 185*b^2*term 11 := by
    rw [eqn 11 (by omega)] at h11 ⊢
    rw [eqn 21 (by omega)]
    exact span _ (mem _) _ (mem _) (mono (show (⟨11,by omega⟩ : Fin T.card) < ⟨21,by omega⟩ from (by change 11 < 21; decide))) h11
  have hg := stretch 11 10 (by omega)
  have hp : (2:ℝ)^8 ≤ b^8 := pow_le_pow_left₀ (by norm_num) hb _
  norm_num at hp hg
  have hstrong : 185*b^2 < b^10 := by
    calc
      185*b^2 < b^8*b^2 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = _ := by ring
  linarith [mul_lt_mul_of_pos_right hstrong (show 0 < term 11 by linarith)]

/-- One root and one choice of denominator sign have at most 21 ordered pairs.
The first estimate is the power gap for two distinct pairs. The second is the
log-height consequence of the quantitative Thue–Siegel principle above the cutoff. -/
theorem large_fibre_card (S : Finset (ℤ × ℤ)) (M : ℝ) (d : ℕ)
    (hM : 1 < M) (hd : 3 ≤ d)
    (hlarge : ∀ z ∈ S, M^2 ≤ |(z.2:ℝ)|)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → |(x.2:ℝ)| ≤ |(y.2:ℝ)| →
      |(x.2:ℝ)|^(d-1) / M^(d-2) ≤ |(y.2:ℝ)|)
    (hsize : ∀ x ∈ S, ∀ y ∈ S, normalizedHeight M |(x.2:ℝ)| < normalizedHeight M |(y.2:ℝ)| →
      1794 ≤ normalizedHeight M |(x.2:ℝ)| → Real.log |(y.2:ℝ)| ≤
        172*((d:ℝ)-1)^2*(134*Real.log M + Real.log |(x.2:ℝ)|)) :
    S.card ≤ 21 := by
  classical
  let D (x : ℤ × ℤ) := normalizedHeight M |(x.2:ℝ)|
  let T := S.image D
  let b := (d:ℝ)-1
  have hb : 2 ≤ b := by
    have hdr : (3:ℝ) ≤ d := by exact_mod_cast hd
    dsimp [b]; linarith
  have small (x) (hx : x ∈ S) : 1 ≤ D x := normalized_start hM (hlarge x hx)
  have hpos (x) (hx : x ∈ S) : 0 < |(x.2:ℝ)| := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) (hlarge x hx)
  have g (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) (hle : |(x.2:ℝ)| ≤ |(y.2:ℝ)|) :
      b*D x ≤ D y := normalized_gap hd hM (hpos x hx) (hgap x hx y hy hne hle)
  have mono (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hle : |(x.2:ℝ)| ≤ |(y.2:ℝ)|) : D x ≤ D y :=
    sub_le_sub_right (div_le_div_of_nonneg_right (Real.log_le_log (hpos x hx) hle) (Real.log_pos hM).le) 1
  have inj : Set.InjOn D (↑S : Set (ℤ × ℤ)) := by
    intro x hx y hy he
    by_contra hh
    rcases le_total |(x.2:ℝ)| |(y.2:ℝ)| with h | h
    · have hg := g x hx y hy hh h
      nlinarith [small x hx,mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ D x by linarith [small x hx])]
    · have hg := g y hy x hx (Ne.symm hh) h
      nlinarith [small y hy,mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ D y by linarith [small y hy])]
  rw [← Finset.card_image_of_injOn inj]
  apply chain_card T b hb
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact small x hx
  · intro v hv w hw hlt
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact g x hx y hy (fun h => hlt.ne (congrArg D h)) (le_of_not_gt (fun h => hlt.not_ge (mono y hy x hx h.le)))
  · intro v hv w hw hlt hcut
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    have hraw := hsize x hx y hy hlt hcut
    have logeq (z : ℤ × ℤ) : Real.log |(z.2:ℝ)| = (D z+1)*Real.log M := by
      dsimp [D,normalizedHeight]
      field_simp [ne_of_gt (Real.log_pos hM)] <;> ring
    rw [logeq y,logeq x] at hraw
    have hh : D y+1 ≤ 172*b^2*(135+D x) := by
      apply le_of_mul_le_mul_right _ (Real.log_pos hM)
      dsimp [b]
      linarith only [hraw]
    have hfac : 172*(135+D x) ≤ 185*D x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hfac (sq_nonneg b)]

/-- The positive and negative fibres for all d roots together. The choice
of root and sign for an original point is a function on that very point. -/
theorem large_signed_card (S : Finset (ℤ × ℤ)) (d : ℕ)
    (tag : ℤ × ℤ → Bool × Fin d)
    (localCount : ∀ i, (S.filter (fun z => tag z = i)).card ≤ 21) :
    S.card ≤ 42*d := by
  classical
  let I : Finset (Bool × Fin d) := Finset.univ
  let T (i : Bool × Fin d) := S.filter (fun z => tag z=i)
  have sub : S ⊆ I.biUnion T := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨tag x,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  calc
    S.card ≤ ∑ i ∈ I, (T i).card := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, 21 := Finset.sum_le_sum (fun i _ => localCount i)
    _ = _ := by simp [I]; omega

end
end E365Global.Stewart
