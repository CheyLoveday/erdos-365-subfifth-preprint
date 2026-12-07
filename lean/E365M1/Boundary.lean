import E365M1.Source
import Mathlib.Tactic.LinearCombination

/-! Integral boundary arithmetic from M1.06. -/

namespace E365M1

/-- Coefficient of (w^k) in the cusp restriction. Only the twelve
coefficients with (0 \le i \le 3) and (0 \le j \le 2) are read. -/
def cuspCoefficient (c : ℕ → ℕ → ℤ) (k : ℕ) : ℤ :=
  ((List.range 4).flatMap fun i =>
      (List.range 3).map fun j => if 2 * i + 3 * j = k then c i j else 0).sum

theorem high_cusp_coefficients (c : ℕ → ℕ → ℤ) :
    cuspCoefficient c 8 = c 1 2 ∧ cuspCoefficient c 9 = c 3 1 ∧
    cuspCoefficient c 10 = c 2 2 ∧ cuspCoefficient c 12 = c 3 2 := by
  simp [cuspCoefficient, List.range_succ]

def denominatorSection (c : ℕ → ℕ → ℤ) (j : ℕ) (b d : ℤ) : ℤ :=
  d ^ 3 * c 0 j + b * d ^ 2 * c 1 j + b ^ 2 * d * c 2 j + b ^ 3 * c 3 j

/-- Integer evaluation after multiplication by (d^3u^2). -/
def homogeneous32 (c : ℕ → ℕ → ℤ) (b d u v : ℤ) : ℤ :=
  denominatorSection c 2 b d * v ^ 2 +
  denominatorSection c 1 b d * (u * v) + denominatorSection c 0 b d * u ^ 2

theorem fixed_denominator {c : ℕ → ℕ → ℤ} {b d u v : ℤ}
    (h : homogeneous32 c b d u v = 0)
    (h31 : c 3 1 = 0) (h32 : c 3 2 = 0)
    (hdb : IsCoprime d b) (hdu : IsCoprime d u) : d ∣ c 3 0 := by
  have he : c 3 0 * (b ^ 3 * u ^ 2) = d *
      -((d ^ 2 * c 0 2 + b * d * c 1 2 + b ^ 2 * c 2 2) * v ^ 2 +
      (d ^ 2 * c 0 1 + b * d * c 1 1 + b ^ 2 * c 2 1) * (u * v) +
      (d ^ 2 * c 0 0 + b * d * c 1 0 + b ^ 2 * c 2 0) * u ^ 2) := by
    simp only [homogeneous32, denominatorSection, h31, h32, mul_zero, add_zero] at h
    linear_combination h
  exact ((hdb.pow_right : IsCoprime d (b ^ 3)).mul_right
    (hdu.pow_right : IsCoprime d (u ^ 2))).dvd_of_dvd_mul_right ⟨_, he⟩

theorem quadratic_leading_divisible {A B C u v : ℤ}
    (hc : IsCoprime u v) (h : A * v ^ 2 + B * (u * v) + C * u ^ 2 = 0) :
    u ∣ A := by
  apply (hc.pow_right : IsCoprime u (v ^ 2)).dvd_of_dvd_mul_right
  refine ⟨-(B * v + C * u), ?_⟩
  linear_combination h

theorem fixed_multiplier {c : ℕ → ℕ → ℤ} {b d u v : ℤ}
    (h : homogeneous32 c b d u v = 0)
    (h12 : c 1 2 = 0) (h22 : c 2 2 = 0) (h32 : c 3 2 = 0)
    (hud : IsCoprime u d) (huv : IsCoprime u v) : u ∣ c 0 2 := by
  have ha := quadratic_leading_divisible huv h
  simp only [denominatorSection, h12, h22, h32, mul_zero, add_zero] at ha
  exact (hud.pow_right : IsCoprime u (d ^ 3)).dvd_of_dvd_mul_left ha

/-- The cleared quadratic produces a square integer discriminant, including
when the leading coefficient vanishes at the particular evaluation point. -/
theorem square_discriminant {A B C u v : ℤ}
    (hu : u ≠ 0) (hc : IsCoprime u v)
    (h : A * v ^ 2 + B * (u * v) + C * u ^ 2 = 0) :
    ∃ m : ℤ, B ^ 2 - 4 * A * C = m ^ 2 := by
  obtain ⟨a, rfl⟩ := quadratic_leading_divisible hc h
  have hh : u * (a * v ^ 2 + B * v + C * u) = 0 := by
    linear_combination h
  have hz := (mul_eq_zero.mp hh).resolve_left hu
  refine ⟨2 * a * v + B, ?_⟩
  linear_combination -4 * a * hz

theorem source_fixed_denominator {c : ℕ → ℕ → ℤ} {n b d u v : ℕ} {η : ℤ}
    (hs : OrientedSource n b d u v η) (he : homogeneous32 c b d u v = 0)
    (h31 : cuspCoefficient c 9 = 0) (h32 : cuspCoefficient c 12 = 0) :
    (d : ℤ) ∣ c 3 0 := by
  obtain ⟨_, h9, _, htop⟩ := high_cusp_coefficients c
  have hcross := (oriented_coprime n b d u v η hs).symm
  exact fixed_denominator he (h9 ▸ h31) (htop ▸ h32)
    (Nat.Coprime.of_dvd (dvd_mul_right d v) (dvd_mul_right b u) hcross).isCoprime
    (Nat.Coprime.of_dvd (dvd_mul_right d v) (dvd_mul_left u b) hcross).isCoprime

theorem source_fixed_multiplier {c : ℕ → ℕ → ℤ} {n b d u v : ℕ} {η : ℤ}
    (hs : OrientedSource n b d u v η) (he : homogeneous32 c b d u v = 0)
    (h12 : cuspCoefficient c 8 = 0) (h22 : cuspCoefficient c 10 = 0)
    (h32 : cuspCoefficient c 12 = 0) : (u : ℤ) ∣ c 0 2 := by
  obtain ⟨h8, _, h10, htop⟩ := high_cusp_coefficients c
  have hcross := oriented_coprime n b d u v η hs
  exact fixed_multiplier he (h8 ▸ h12) (h10 ▸ h22) (htop ▸ h32)
    (Nat.Coprime.of_dvd (dvd_mul_left u b) (dvd_mul_right d v) hcross).isCoprime
    (Nat.Coprime.of_dvd (dvd_mul_left u b) (dvd_mul_left v d) hcross).isCoprime

theorem source_square_discriminant {c : ℕ → ℕ → ℤ} {n b d u v : ℕ} {η : ℤ}
    (hs : OrientedSource n b d u v η) (he : homogeneous32 c b d u v = 0) :
    ∃ m : ℤ, denominatorSection c 1 b d ^ 2 -
      4 * denominatorSection c 2 b d * denominatorSection c 0 b d = m ^ 2 := by
  have hcross := oriented_coprime n b d u v η hs
  have hu : 0 < u := hs.elim (fun hp => hp.2.2.2.1) (fun hp => hp.2.2.2.2.1)
  exact square_discriminant (by exact_mod_cast hu.ne')
    (Nat.Coprime.of_dvd (dvd_mul_left u b) (dvd_mul_left v d) hcross).isCoprime he

end E365M1
