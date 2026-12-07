/-
Copyright (c) 2026 Chey Loveday. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chey Loveday
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Set.Card.Arithmetic
public import E365Global.Foundation.HeightInfrastructure
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Conditional finite-cover and geometric-chain counts

The spacing and span inequalities are inputs. This file does not prove that
Thue solutions satisfy them. Ordered signed pairs are not identified.
-/

@[expose] public section

namespace StewartFoundation

/-- Rational projection of an ordered pair; applications separately require `y ≠ 0`. -/
def rationalProjection (z : ℤ × ℤ) : ℚ := (z.1 : ℚ) / z.2

/-- Signed primitive representatives in the nonzero-denominator chart. -/
def primitiveRationalFiber (q : ℚ) : Set (ℤ × ℤ) :=
  {z | IsCoprime z.1 z.2 ∧ z.2 ≠ 0 ∧ rationalProjection z = q}

/-- A primitive nonzero-denominator pair is one of the two signed reduced representatives. -/
lemma primitiveRationalFiber_subset_pair (q : ℚ) :
    primitiveRationalFiber q ⊆
      {rationalPair q, (-(rationalPair q).1, -(rationalPair q).2)} := by
  -- Make the denominator positive. Reduced positive representatives are unique.
  rintro z ⟨hz, hy, hq⟩
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have hcanon := rationalPair_eq_of_isCoprime_of_pos (z := (-z.1, -z.2))
      hz.neg_neg (neg_pos.mpr hneg)
    have hquot : (((-z.1 : ℤ) : ℚ) / (-z.2 : ℤ)) = q := by
      simpa [rationalProjection] using hq
    rw [hquot] at hcanon
    apply Set.mem_insert_of_mem
    apply Set.mem_singleton_iff.mpr
    apply Prod.ext
    · simpa using congrArg (fun p : ℤ × ℤ ↦ -p.1) hcanon.symm
    · simpa using congrArg (fun p : ℤ × ℤ ↦ -p.2) hcanon.symm
  · have hcanon := rationalPair_eq_of_isCoprime_of_pos hz hpos
    rw [show ((z.1 : ℚ) / z.2) = q from hq] at hcanon
    exact Or.inl hcanon.symm

/-- Each rational fibre is genuinely finite, independently of a natural-cardinality estimate. -/
lemma primitiveRationalFiber_finite (q : ℚ) : (primitiveRationalFiber q).Finite :=
  (Set.toFinite _).subset (primitiveRationalFiber_subset_pair q)

/-- A rational fibre has at most two ordered signed primitive representatives. -/
lemma primitiveRationalFiber_ncard_le_two (q : ℚ) :
    (primitiveRationalFiber q).ncard ≤ 2 := by
  have hle := Set.ncard_le_ncard (primitiveRationalFiber_subset_pair q) (Set.toFinite _)
  apply hle.trans
  simpa using (Set.ncard_insert_le (rationalPair q)
    ({(-(rationalPair q).1, -(rationalPair q).2)} : Set (ℤ × ℤ)))

/-- The separate zero-denominator chart contains only its two primitive endpoints. -/
def primitiveEndpoints : Set (ℤ × ℤ) := {z | IsCoprime z.1 z.2 ∧ z.2 = 0}

/-- The endpoint description is exact, not just a bound. -/
lemma primitiveEndpoints_eq_pair :
    primitiveEndpoints = {((1, 0) : ℤ × ℤ), (-1, 0)} := by
  ext z
  simp only [primitiveEndpoints, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, hy⟩
    rw [hy, isCoprime_zero_right, Int.isUnit_iff] at hz
    rcases hz with hz | hz
    · left; exact Prod.ext hz hy
    · right; exact Prod.ext hz hy
  · rintro (rfl | rfl) <;> simp [isCoprime_zero_right]

/-- The two zero-denominator endpoints are finite. -/
lemma primitiveEndpoints_finite : primitiveEndpoints.Finite := by
  rw [primitiveEndpoints_eq_pair]
  exact Set.toFinite _

/-- Both endpoint signs remain distinct. -/
lemma primitiveEndpoints_ncard : primitiveEndpoints.ncard = 2 := by
  rw [primitiveEndpoints_eq_pair]
  apply Set.ncard_pair
  norm_num

/-- A finite cover with finite components gives a sum of component bounds. -/
lemma ncard_le_sum_of_finite_cover {α ι : Type*} (S : Set α) (I : Finset ι)
    (A : ι → Set α) (B : ι → ℕ)
    (hfinite : ∀ i ∈ I, (A i).Finite) (hcover : S ⊆ ⋃ i ∈ I, A i)
    (hbound : ∀ i ∈ I, (A i).ncard ≤ B i) :
    S.ncard ≤ ∑ i ∈ I, B i := by
  -- First prove finiteness. Natural cardinality then has its finite meaning.
  have hUnion : (⋃ i ∈ I, A i).Finite := I.finite_toSet.biUnion hfinite
  calc
    S.ncard ≤ (⋃ i ∈ I, A i).ncard := Set.ncard_le_ncard hcover hUnion
    _ ≤ ∑ i ∈ I, (A i).ncard := I.set_ncard_biUnion_le A
    _ ≤ ∑ i ∈ I, B i := Finset.sum_le_sum hbound

/-- The same finite-cover hypotheses also establish finiteness of the covered set. -/
lemma finite_of_finite_cover {α ι : Type*} (S : Set α) (I : Finset ι)
    (A : ι → Set α) (hfinite : ∀ i ∈ I, (A i).Finite)
    (hcover : S ⊆ ⋃ i ∈ I, A i) : S.Finite :=
  (I.finite_toSet.biUnion hfinite).subset hcover

/-- Real-valued component bounds can be summed after finiteness is established. -/
lemma ncard_cast_le_sum_of_finite_cover {α ι : Type*} (S : Set α) (I : Finset ι)
    (A : ι → Set α) (B : ι → ℝ)
    (hfinite : ∀ i ∈ I, (A i).Finite) (hcover : S ⊆ ⋃ i ∈ I, A i)
    (hbound : ∀ i ∈ I, ((A i).ncard : ℝ) ≤ B i) :
    (S.ncard : ℝ) ≤ ∑ i ∈ I, B i := by
  calc
    (S.ncard : ℝ) ≤ ∑ i ∈ I, ((A i).ncard : ℝ) := by
      exact_mod_cast ncard_le_sum_of_finite_cover S I A (fun i ↦ (A i).ncard)
        hfinite hcover (fun _ _ ↦ le_rfl)
    _ ≤ ∑ i ∈ I, B i := Finset.sum_le_sum hbound

/-- The finite union of nonzero-denominator signed fibres has cardinality at most twice the target. -/
lemma rationalFiberUnion_finite_and_ncard_le (Q : Set ℚ) (hQ : Q.Finite) :
    (⋃ q ∈ Q, primitiveRationalFiber q).Finite ∧
      (⋃ q ∈ Q, primitiveRationalFiber q).ncard ≤ 2 * Q.ncard := by
  classical
  refine ⟨hQ.biUnion (fun q _ ↦ primitiveRationalFiber_finite q), ?_⟩
  have hcover : (⋃ q ∈ Q, primitiveRationalFiber q) ⊆
      ⋃ q ∈ hQ.toFinset, primitiveRationalFiber q := by simp
  have hcount := ncard_le_sum_of_finite_cover (⋃ q ∈ Q, primitiveRationalFiber q)
    hQ.toFinset primitiveRationalFiber (fun _ ↦ 2)
    (fun q _ ↦ primitiveRationalFiber_finite q) hcover
    (fun q _ ↦ primitiveRationalFiber_ncard_le_two q)
  simpa [Set.ncard_eq_toFinset_card Q hQ, mul_comm] using hcount

/-- Without endpoints, a finite rational projection gives the exact factor-two adapter. -/
lemma finite_and_ncard_le_of_nonzero_rational_projection (S : Set (ℤ × ℤ)) (Q : Set ℚ)
    (hQ : Q.Finite) (hprimitive : ∀ z ∈ S, IsCoprime z.1 z.2)
    (hdenominator : ∀ z ∈ S, z.2 ≠ 0)
    (hprojection : ∀ z ∈ S, rationalProjection z ∈ Q) :
    S.Finite ∧ S.ncard ≤ 2 * Q.ncard := by
  obtain ⟨hfinite, hcount⟩ := rationalFiberUnion_finite_and_ncard_le Q hQ
  have hcover : S ⊆ ⋃ q ∈ Q, primitiveRationalFiber q := by
    intro z hz
    exact Set.mem_iUnion₂.mpr ⟨rationalProjection z, hprojection z hz,
      hprimitive z hz, hdenominator z hz, rfl⟩
  exact ⟨hfinite.subset hcover, (Set.ncard_le_ncard hcover hfinite).trans hcount⟩

/-- A finite rational target set bounds all its signed fibres and the separate endpoints. -/
lemma finite_and_ncard_le_of_rational_projection (S : Set (ℤ × ℤ)) (Q : Set ℚ)
    (hQ : Q.Finite) (hprimitive : ∀ z ∈ S, IsCoprime z.1 z.2)
    (hprojection : ∀ z ∈ S, z.2 ≠ 0 → rationalProjection z ∈ Q) :
    S.Finite ∧ S.ncard ≤ 2 * Q.ncard + 2 := by
  classical
  -- Separate endpoints from rational fibres. Count a finite union, without quotienting signs.
  let A : Set (ℤ × ℤ) := ⋃ q ∈ Q, primitiveRationalFiber q
  obtain ⟨hA, hcountA⟩ := rationalFiberUnion_finite_and_ncard_le Q hQ
  have hcountA' : A.ncard ≤ 2 * Q.ncard := hcountA
  have hcover : S ⊆ A ∪ primitiveEndpoints := by
    intro z hz
    by_cases hy : z.2 = 0
    · exact Or.inr ⟨hprimitive z hz, hy⟩
    · left
      exact Set.mem_iUnion₂.mpr ⟨rationalProjection z, hprojection z hz hy,
        hprimitive z hz, hy, rfl⟩
  refine ⟨(hA.union primitiveEndpoints_finite).subset hcover, ?_⟩
  calc
    S.ncard ≤ (A ∪ primitiveEndpoints).ncard :=
      Set.ncard_le_ncard hcover (hA.union primitiveEndpoints_finite)
    _ ≤ A.ncard + primitiveEndpoints.ncard := Set.ncard_union_le _ _
    _ ≤ 2 * Q.ncard + 2 := by
      rw [primitiveEndpoints_ncard]
      exact Nat.add_le_add_right hcountA' 2

/-- Iterate a geometric lower bound along a finite prefix. -/
lemma geometric_chain_pow_le {b : ℝ} (hb : 0 ≤ b) (u : ℕ → ℝ) {N j : ℕ}
    (hj : j ≤ N) (hgap : ∀ i < N, b * u i ≤ u (i + 1)) :
    b ^ j * u 0 ≤ u j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjN : j < N := by omega
    calc
      b ^ (j + 1) * u 0 = b * (b ^ j * u 0) := by rw [pow_succ]; ring
      _ ≤ b * u j := mul_le_mul_of_nonneg_left (ih (by omega)) hb
      _ ≤ u (j + 1) := hgap j hjN

/-- A positive geometric chain with a bounded span has a logarithmic gap count. -/
lemma geometric_chain_length_le_log {b C : ℝ} (hb : 1 < b) (u : ℕ → ℝ) (N : ℕ)
    (hpos : 0 < u 0) (hgap : ∀ i < N, b * u i ≤ u (i + 1))
    (hspan : u N ≤ C * u 0) : (N : ℝ) ≤ Real.log C / Real.log b := by
  -- Cancel the positive initial value, then take logarithms in a base greater than one.
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hpow : b ^ N ≤ C :=
    (mul_le_mul_iff_of_pos_right hpos).mp
      ((geometric_chain_pow_le hbpos.le u le_rfl hgap).trans hspan)
  exact (le_div_iff₀ (Real.log_pos hb)).2 (Real.le_log_of_pow_le hbpos hpow)

/-- Count points rather than gaps; this includes the empty chain. -/
lemma geometric_chain_card_le_log {b C : ℝ} (hb : 1 < b) (hC : 1 ≤ C)
    (u : ℕ → ℝ) (N : ℕ) (hpos : N ≠ 0 → 0 < u 0)
    (hgap : ∀ i, i + 1 < N → b * u i ≤ u (i + 1))
    (hspan : N ≠ 0 → u (N - 1) ≤ C * u 0) :
    (N : ℝ) ≤ 1 + Real.log C / Real.log b := by
  -- A nonempty chain has one more point than gaps. An empty chain costs zero.
  cases N with
  | zero =>
    have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
    have hratio := div_nonneg hlog (Real.log_pos hb).le
    simp only [Nat.cast_zero]
    linarith
  | succ N =>
    have hbound := geometric_chain_length_le_log hb u N
      (hpos (by omega)) (fun i hi ↦ hgap i (by omega)) (by simpa using hspan (by omega))
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

/-- Stewart's threshold prefix, using the natural floor of a positive logarithmic ratio. -/
noncomputable def thresholdPrefix (b : ℝ) : ℕ := 1 + ⌊Real.log 1794 / Real.log b⌋₊

/-- The rounded prefix adds at most one to the logarithmic threshold. -/
lemma thresholdPrefix_le (b : ℝ) (hb : 1 < b) :
    (thresholdPrefix b : ℝ) ≤ 1 + Real.log 1794 / Real.log b := by
  have hratio : 0 ≤ Real.log 1794 / Real.log b := by
    exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos hb).le
  simpa [thresholdPrefix] using add_le_add_left (Nat.floor_le hratio) 1

/-- The first tail index has geometric lower bound strictly above the threshold. -/
lemma threshold_lt_pow_thresholdPrefix (b : ℝ) (hb : 1 < b) :
    1794 < b ^ thresholdPrefix b := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hfloor := Nat.lt_floor_add_one (Real.log 1794 / Real.log b)
  have hlog : Real.log 1794 < (thresholdPrefix b : ℝ) * Real.log b := by
    apply (div_lt_iff₀ (Real.log_pos hb)).mp
    simpa [thresholdPrefix, add_comm] using hfloor
  apply (Real.log_lt_log_iff (by norm_num) (pow_pos hbpos _)).mp
  simpa only [Real.log_pow] using hlog

/-- A chain starting at least at one crosses the threshold by the rounded prefix. -/
lemma threshold_lt_of_geometric_chain (b : ℝ) (hb : 1 < b) (u : ℕ → ℝ)
    (hone : 1 ≤ u 0)
    (hgap : ∀ i < thresholdPrefix b, b * u i ≤ u (i + 1)) :
    1794 < u (thresholdPrefix b) := by
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  calc
    1794 < b ^ thresholdPrefix b := threshold_lt_pow_thresholdPrefix b hb
    _ ≤ b ^ thresholdPrefix b * u 0 := le_mul_of_one_le_right (pow_nonneg hbpos.le _) hone
    _ ≤ u (thresholdPrefix b) := geometric_chain_pow_le hbpos.le u le_rfl hgap

/-- The exact arithmetic that combines the threshold and tail-span constants. -/
lemma log_threshold_mul_span (b : ℝ) (hb : 1 < b) :
    Real.log 1794 / Real.log b + Real.log (185 * b ^ 2) / Real.log b =
      2 + Real.log 331890 / Real.log b := by
  have hbne : b ≠ 0 := ne_of_gt (lt_trans zero_lt_one hb)
  have hlogne : Real.log b ≠ 0 := ne_of_gt (Real.log_pos hb)
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hbne), Real.log_pow]
  have hconstant : Real.log (331890 : ℝ) = Real.log 1794 + Real.log 185 := by
    have hm := Real.log_mul (show (1794 : ℝ) ≠ 0 by norm_num)
      (show (185 : ℝ) ≠ 0 by norm_num)
    simpa only [show (1794 : ℝ) * 185 = 331890 by norm_num] using hm
  rw [hconstant]
  field_simp [hlogne]
  ring

/-- Conditional threshold/span count. The empty tail needs no positive initial value. -/
lemma threshold_span_chain_card_le (b : ℝ) (hb : 1 < b) (u : ℕ → ℝ) (N : ℕ)
    (hpos : N ≠ 0 → 0 < u 0)
    (hgap : ∀ i, i + 1 < N → b * u i ≤ u (i + 1))
    (hspan : N ≠ 0 → u (N - 1) ≤ (185 * b ^ 2) * u 0) :
    (thresholdPrefix b + N : ℝ) ≤ 4 + Real.log 331890 / Real.log b := by
  -- Prefix rounding costs one; tail points cost one; the squared span costs two.
  have hbpos : 0 < b := lt_trans zero_lt_one hb
  have hC : 1 ≤ (185 : ℝ) * b ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  have htail := geometric_chain_card_le_log hb hC u N hpos hgap hspan
  have hprefix := thresholdPrefix_le b hb
  have hlogs := log_threshold_mul_span b hb
  linarith

end StewartFoundation
