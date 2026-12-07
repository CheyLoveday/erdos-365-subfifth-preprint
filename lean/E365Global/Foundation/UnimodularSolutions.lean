import E365Global.Foundation.UnimodularPair
import E365Global.Foundation.ThueSolutions

namespace StewartFoundation

/-- An integral unimodular map restricts to a bijection of primitive solution sets. -/
noncomputable def unimodularSolutionsEquiv (F : ℤ × ℤ → ℤ) (h a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    primitiveSolutions (F ∘ Int.unimodularPairEquiv a b c d hdet) h ≃
      primitiveSolutions F h :=
  primitiveSolutionsEquiv F h (Int.unimodularPairEquiv a b c d hdet)
    (Int.unimodularPairEquiv_isCoprime_iff a b c d hdet)

/-- Finiteness is transported, not assumed or inferred from natural cardinality. -/
theorem primitiveSolutions_unimodular_finite_iff (F : ℤ × ℤ → ℤ) (h a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (primitiveSolutions (F ∘ Int.unimodularPairEquiv a b c d hdet) h).Finite ↔
      (primitiveSolutions F h).Finite :=
  primitiveSolutions_finite_iff F h (Int.unimodularPairEquiv a b c d hdet)
    (Int.unimodularPairEquiv_isCoprime_iff a b c d hdet)

/-- Unimodular substitution preserves natural cardinality. -/
theorem primitiveSolutions_unimodular_ncard_eq (F : ℤ × ℤ → ℤ) (h a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (primitiveSolutions (F ∘ Int.unimodularPairEquiv a b c d hdet) h).ncard =
      (primitiveSolutions F h).ncard :=
  primitiveSolutions_ncard_eq F h (Int.unimodularPairEquiv a b c d hdet)
    (Int.unimodularPairEquiv_isCoprime_iff a b c d hdet)

/-- Unimodular substitution preserves extended cardinality, including infinity. -/
theorem primitiveSolutions_unimodular_encard_eq (F : ℤ × ℤ → ℤ) (h a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (primitiveSolutions (F ∘ Int.unimodularPairEquiv a b c d hdet) h).encard =
      (primitiveSolutions F h).encard :=
  primitiveSolutions_encard_eq F h (Int.unimodularPairEquiv a b c d hdet)
    (Int.unimodularPairEquiv_isCoprime_iff a b c d hdet)

end StewartFoundation
