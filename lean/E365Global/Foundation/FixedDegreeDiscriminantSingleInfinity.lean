import E365Global.Foundation.FixedDegreeDiscriminantResultant

namespace Polynomial

variable {R : Type*} [CommRing R]

private lemma det_sparse_row {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (i c : Fin (m + 1)) (r : R) (h : ∀ j, A i j = if j = c then r else 0) :
    A.det = (-1) ^ (i.val + c.val) * r * (A.submatrix i.succAbove c.succAbove).det := by
  rw [Matrix.det_succ_row A i]
  simp_rw [h]
  rw [Finset.sum_eq_single c]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- A division-free sparse-border determinant calculation. The two bottom rows meet only
the distinguished column and final column. -/
private lemma det_two_sparse_bottom_rows {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (c : Fin (m + 1)) (a u v : R)
    (hpen : ∀ j, A (Fin.last m).castSucc j =
      (if j = c.castSucc then a else 0) + (if j = Fin.last (m + 1) then u * a else 0))
    (hfin : ∀ j, A (Fin.last (m + 1)) j =
      (if j = c.castSucc then 1 else 0) + (if j = Fin.last (m + 1) then v else 0)) :
    A.det = (-1) ^ (m + c.val) * a * (v - u) *
      (A.submatrix (fun i : Fin m ↦ i.castSucc.castSucc)
        (fun j : Fin m ↦ (c.succAbove j).castSucc)).det := by
  let p : Fin (m + 2) := (Fin.last m).castSucc
  let z : Fin (m + 2) := Fin.last (m + 1)
  have hpz : p ≠ z := Fin.castSucc_ne_last _
  have hcz : c.castSucc ≠ z := Fin.castSucc_ne_last _
  let B := A.updateRow p (A p + (-a) • A z)
  have hdet : B.det = A.det := Matrix.det_updateRow_add_smul_self A hpz (-a)
  have hB : ∀ j, B p j = if j = z then (u - v) * a else 0 := by
    intro j
    simp only [B, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      p, z, hpen, hfin]
    split_ifs with hc hz <;> simp_all [p, z] <;> ring
  let N := B.submatrix p.succAbove z.succAbove
  have hN : ∀ j, N (Fin.last m) j = if j = c then 1 else 0 := by
    intro j
    have hlast : p.succAbove (Fin.last m) = z := by
      apply Fin.ext
      simp [p, z, Fin.succAbove]
    simp only [N, Matrix.submatrix_apply, hlast, z, Fin.succAbove_last]
    rw [show B (Fin.last (m + 1)) = A (Fin.last (m + 1)) by
      exact Matrix.updateRow_ne hpz.symm]
    rw [hfin]
    simp
  have hcore : N.submatrix (Fin.last m).succAbove c.succAbove =
      A.submatrix (fun i : Fin m ↦ i.castSucc.castSucc)
        (fun j : Fin m ↦ (c.succAbove j).castSucc) := by
    ext i j
    simp only [N, Matrix.submatrix_apply, z, Fin.succAbove_last]
    have hrow : p.succAbove i.castSucc = i.castSucc.castSucc :=
      Fin.succAbove_castSucc_of_lt (Fin.last m) i.castSucc (Fin.castSucc_lt_last i)
    rw [hrow]
    have hne : i.castSucc.castSucc ≠ p := by
      apply Fin.ne_of_val_ne
      simpa [p] using ne_of_lt i.isLt
    exact congrFun (Matrix.updateRow_ne hne) _
  have hsign : (-1 : R) ^ (p.val + z.val) = -1 := by
    simp only [p, z, Fin.val_castSucc, Fin.val_last]
    rw [show m + (m + 1) = 2 * m + 1 by omega, pow_add, pow_mul]
    simp
  rw [← hdet, det_sparse_row B p z _ hB, det_sparse_row N (Fin.last m) c _ hN,
    hcore, hsign]
  simp only [Fin.val_last, mul_one]
  ring

private lemma fixedDegreeSylvesterDeriv_penultimate {k : ℕ} {f : R[X]}
    (hf : f.natDegree = k + 1) (j : Fin ((k + 2) - 1 + (k + 2))) :
    fixedDegreeSylvesterDeriv f (k + 2) ⟨k + (k + 1), by omega⟩ j =
      (if j.val = k then f.coeff (k + 1) else 0) +
        (if j.val = k + (k + 1) + 1 then (k + 1 : R) * f.coeff (k + 1) else 0) := by
  have hn0 : k + 2 ≠ 0 := by omega
  have hi : (⟨k + (k + 1), by omega⟩ : Fin ((k + 2) - 1 + (k + 2))) ≠
      ⟨2 * (k + 2) - 2, by omega⟩ := by
    apply Fin.ne_of_val_ne
    change k + (k + 1) ≠ 2 * (k + 2) - 2
    omega
  rw [fixedDegreeSylvesterDeriv, dite_eq_right hn0, Matrix.updateRow_ne hi]
  induction j using Fin.addCases with
  | left j =>
    have hj := j.isLt
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.val_castAdd]
    by_cases h : j.val = k
    · have hlast : k ≠ k + (k + 1) + 1 := by omega
      simp [h, hlast]
    · have hzero : f.coeff (k + (k + 1) - j.val) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have hlast : j.val ≠ k + (k + 1) + 1 := by omega
      simp [hzero, h, hlast]
  | right j =>
    have hj := j.isLt
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Fin.val_natAdd]
    by_cases h : j.val = k + 1
    · have hfirst : k + (k + 1) + 1 ≠ k := by omega
      have hlast : (k + 1) + (k + 1) = k + (k + 1) + 1 := by omega
      simp [h, hfirst, hlast, coeff_derivative, mul_comm]
    · have hzero : f.coeff (k + (k + 1) - j.val + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have hfirst : (k + 1) + j.val ≠ k := by omega
      have hlast : (k + 1) + j.val ≠ k + (k + 1) + 1 := by omega
      simp [coeff_derivative, hzero, hfirst, hlast]

private lemma fixedDegreeSylvesterDeriv_core {k : ℕ} {f : R[X]}
    (hf : f.natDegree = k + 1) :
    let m := k + (k + 1)
    let e : Fin (m + 2) ≃ Fin ((k + 2) - 1 + (k + 2)) := finCongr (by omega)
    let c : Fin (m + 1) := ⟨k, by omega⟩
    ((fixedDegreeSylvesterDeriv f (k + 2)).submatrix e e).submatrix
      (fun i : Fin m ↦ i.castSucc.castSucc)
      (fun j : Fin m ↦ (c.succAbove j).castSucc) = f.derivative.sylvester f k (k + 1) := by
  dsimp only
  ext i j
  simp only [Matrix.submatrix_apply]
  have hi : (finCongr (by omega) i.castSucc.castSucc : Fin ((k + 2) - 1 + (k + 2))) ≠
      ⟨2 * (k + 2) - 2, by omega⟩ := by
    apply Fin.ne_of_val_ne
    simp only [finCongr_apply, Fin.val_cast, Fin.val_castSucc]
    have := i.isLt
    omega
  rw [fixedDegreeSylvesterDeriv, dite_eq_right (by omega), Matrix.updateRow_ne hi]
  induction j using Fin.addCases with
  | left j =>
    have hj := j.isLt
    have hcol : (finCongr (by omega)
        ((⟨k, by omega⟩ : Fin (k + (k + 1) + 1)).succAbove
          (j.castAdd (k + 1))).castSucc : Fin ((k + 2) - 1 + (k + 2))) =
        j.castSucc.castAdd (k + 2) := by
      apply Fin.ext
      simp [Fin.succAbove, Fin.lt_def, hj]
    rw [hcol]
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, finCongr_apply, Fin.val_cast,
      Fin.val_castSucc]
    split_ifs with hbig hsmall
    · rfl
    · have hz : f.coeff (i.val - j.val) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simp only [Set.mem_Icc] at hbig hsmall; omega)
      exact hz
    · simp_all only [Set.mem_Icc, true_and]
      omega
    · rfl
  | right j =>
    have hj := j.isLt
    have hcol : (finCongr (by omega)
        ((⟨k, by omega⟩ : Fin (k + (k + 1) + 1)).succAbove
          (j.natAdd k)).castSucc : Fin ((k + 2) - 1 + (k + 2))) =
        j.castSucc.natAdd ((k + 2) - 1) := by
      apply Fin.ext
      simp [Fin.succAbove, Fin.lt_def]
      omega
    rw [hcol]
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right, finCongr_apply, Fin.val_cast,
      Fin.val_castSucc]
    split_ifs with hbig hsmall
    · rfl
    · have hz : f.coeff (i.val - j.val + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simp only [Set.mem_Icc] at hbig hsmall; omega)
      simp [coeff_derivative, hz]
    · simp_all only [Set.mem_Icc, true_and]
      omega
    · rfl

private lemma fixedDegreeSylvesterDeriv_det_of_natDegree_eq_succ {k : ℕ} {f : R[X]}
    (hf : f.natDegree = k + 1) :
    (fixedDegreeSylvesterDeriv f (k + 2)).det =
      (-1) ^ (k + 1) * f.leadingCoeff * resultant f.derivative f k (k + 1) := by
  let m := k + (k + 1)
  let e : Fin (m + 2) ≃ Fin ((k + 2) - 1 + (k + 2)) := finCongr (by omega)
  let c : Fin (m + 1) := ⟨k, by omega⟩
  let A := (fixedDegreeSylvesterDeriv f (k + 2)).submatrix e e
  have hpen : ∀ j, A (Fin.last m).castSucc j =
      (if j = c.castSucc then f.coeff (k + 1) else 0) +
        (if j = Fin.last (m + 1) then (k + 1 : R) * f.coeff (k + 1) else 0) := by
    intro j
    have hp : e (Fin.last m).castSucc =
        (⟨k + (k + 1), by omega⟩ : Fin ((k + 2) - 1 + (k + 2))) := by
      apply Fin.ext
      simp [e, m]
      omega
    change fixedDegreeSylvesterDeriv f (k + 2) (e (Fin.last m).castSucc) (e j) = _
    rw [hp]
    simpa [A, e, c, m, Matrix.submatrix_apply, Fin.ext_iff] using
      fixedDegreeSylvesterDeriv_penultimate hf (e j)
  have hfin : ∀ j, A (Fin.last (m + 1)) j =
      (if j = c.castSucc then 1 else 0) +
        (if j = Fin.last (m + 1) then (k + 2 : R) else 0) := by
    intro j
    have hz : e (Fin.last (m + 1)) =
        (⟨2 * (k + 2) - 2, by omega⟩ : Fin ((k + 2) - 1 + (k + 2))) := by
      apply Fin.ext
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, m]
      omega
    simp only [A, Matrix.submatrix_apply, hz, fixedDegreeSylvesterDeriv,
      show k + 2 ≠ 0 by omega, ↓reduceDIte, Matrix.updateRow_self]
    simp only [e, c, m, finCongr_apply, Fin.val_cast, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_last, Nat.add_sub_cancel]
    rw [show 2 * (k + 2) - 2 = k + (k + 1) + 1 by omega]
    split_ifs <;> simp_all
    omega
  have hcore := fixedDegreeSylvesterDeriv_core hf
  have hdet := det_two_sparse_bottom_rows A c (f.coeff (k + 1))
    (k + 1 : R) (k + 2 : R) hpen hfin
  rw [hcore] at hdet
  have hsign : (-1 : R) ^ (m + c.val) = (-1) ^ (k + 1) := by
    change (-1 : R) ^ (k + (k + 1) + k) = (-1) ^ (k + 1)
    rw [show k + (k + 1) + k = 2 * k + (k + 1) by omega, pow_add, pow_mul]
    simp
  have hdiff : (k + 2 : R) - (k + 1 : R) = 1 := by ring
  simpa [A, Matrix.det_submatrix_equiv_self, hsign, hdiff, resultant,
    ← hf, coeff_natDegree] using hdet

/-- A single affine degree drop contributes the square leading-coefficient correction.
The determinant proof uses no cancellation and is valid in every commutative ring. -/
theorem fixedDegreeDiscr_of_natDegree_eq_pred {f : R[X]} {n : ℕ} (hn : 2 ≤ n)
    (hf : f.natDegree = n - 1) :
    fixedDegreeDiscr f n = f.leadingCoeff ^ 2 * f.discr := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have hn_eq : n = k + 2 := by omega
  clear hk
  subst n
  have hf' : f.natDegree = k + 1 := by omega
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hres : resultant f.derivative f k (k + 1) =
      (-1) ^ ((k + 1) * k / 2) * f.leadingCoeff * f.discr := by
    rw [resultant_comm, (Nat.even_mul_succ_self k).neg_one_pow, one_mul]
    simpa [hf'] using resultant_deriv hpos
  have hsum : k + 1 + ((k + 1) * k / 2) + ((k + 2) * (k + 1) / 2) =
      (k + 1) * (k + 2) := by
    have h1 := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
    have h2 := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one (k + 1))
    rw [mul_comm k (k + 1)] at h1
    rw [mul_comm (k + 1) (k + 1 + 1)] at h2
    rw [show k + 1 + 1 = k + 2 by omega] at h2
    nlinarith
  have hsign : (-1 : R) ^ (k + 1) * (-1) ^ ((k + 1) * k / 2) *
      (-1) ^ ((k + 2) * (k + 1) / 2) = 1 := by
    rw [← pow_add, ← pow_add, hsum]
    exact (Nat.even_mul_succ_self (k + 1)).neg_one_pow
  rw [fixedDegreeDiscr, fixedDegreeSylvesterDeriv_det_of_natDegree_eq_succ hf', hres,
    show k + 2 - 1 = k + 1 by omega]
  calc
    _ = ((-1 : R) ^ (k + 1) * (-1) ^ ((k + 1) * k / 2) *
        (-1) ^ ((k + 2) * (k + 1) / 2)) * (f.leadingCoeff ^ 2 * f.discr) := by ring
    _ = _ := by rw [hsign, one_mul]

end Polynomial
