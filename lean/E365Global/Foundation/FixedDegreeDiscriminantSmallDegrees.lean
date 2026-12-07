import E365Global.Foundation.FixedDegreeDiscriminant

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- The binary quadratic formula also applies when the top coefficient vanishes. -/
theorem fixedDegreeDiscr_two (f : R[X]) :
    fixedDegreeDiscr f 2 = f.coeff 1 ^ 2 - 4 * f.coeff 0 * f.coeff 2 := by
  have hmatrix : fixedDegreeSylvesterDeriv f 2 =
      !![f.coeff 0, f.coeff 1, 0;
        f.coeff 1, 2 * f.coeff 2, f.coeff 1;
        1, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fixedDegreeSylvesterDeriv, sylvester, coeff_derivative, Fin.addCases,
        one_add_one_eq_two, Fin.cast, mul_comm]
  rw [fixedDegreeDiscr, hmatrix]
  simp [Matrix.det_fin_three]
  ring

/-- The binary cubic formula retains all four coefficients, even at an infinity root. -/
theorem fixedDegreeDiscr_three (f : R[X]) :
    fixedDegreeDiscr f 3 = f.coeff 2 ^ 2 * f.coeff 1 ^ 2
      - 4 * f.coeff 3 * f.coeff 1 ^ 3 - 4 * f.coeff 2 ^ 3 * f.coeff 0
      - 27 * f.coeff 3 ^ 2 * f.coeff 0 ^ 2
      + 18 * f.coeff 3 * f.coeff 2 * f.coeff 1 * f.coeff 0 := by
  have hmatrix : fixedDegreeSylvesterDeriv f 3 =
      !![f.coeff 0, 0, f.coeff 1, 0, 0;
        f.coeff 1, f.coeff 0, 2 * f.coeff 2, f.coeff 1, 0;
        f.coeff 2, f.coeff 1, 3 * f.coeff 3, 2 * f.coeff 2, f.coeff 1;
        f.coeff 3, f.coeff 2, 0, 3 * f.coeff 3, 2 * f.coeff 2;
        0, 1, 0, 0, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fixedDegreeSylvesterDeriv, sylvester, coeff_derivative, Fin.addCases,
        one_add_one_eq_two, Fin.cast, mul_comm, (by norm_num : (2 : R) + 1 = 3)]
  rw [fixedDegreeDiscr, hmatrix]
  simp [Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3),
    Fin.succAbove, Matrix.det_fin_three, Finset.sum_fin_eq_sum_range,
    Finset.sum_range_succ]
  ring

/-- The one-infinity quadratic chart has the square leading-coefficient correction. -/
theorem fixedDegreeDiscr_two_of_natDegree_eq_one {f : R[X]} (hf : f.natDegree = 1) :
    fixedDegreeDiscr f 2 = f.leadingCoeff ^ 2 * f.discr := by
  have h2 : f.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h1 : f.coeff 1 = f.leadingCoeff := by
    rw [← hf, coeff_natDegree]
  have hd : f.degree = 1 := (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1)).mpr hf
  rw [fixedDegreeDiscr_two, h2, h1, discr_of_degree_eq_one hd]
  ring

/-- The one-infinity cubic chart has the same square leading-coefficient correction. -/
theorem fixedDegreeDiscr_three_of_natDegree_eq_two {f : R[X]} (hf : f.natDegree = 2) :
    fixedDegreeDiscr f 3 = f.leadingCoeff ^ 2 * f.discr := by
  have h3 : f.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : f.coeff 2 = f.leadingCoeff := by
    rw [← hf, coeff_natDegree]
  have hd : f.degree = 2 := (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 2)).mpr hf
  rw [fixedDegreeDiscr_three, h3, discr_of_degree_eq_two hd, h2]
  ring

end Polynomial
