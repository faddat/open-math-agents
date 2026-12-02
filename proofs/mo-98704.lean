import OMAStatements.S_mo_98704
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_98704.main := by
  refine ⟨!![Complex.I, 0; 0, 1], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.conj_I]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.conj_I]
  · intro h
    have := congrFun (congrFun h (0, 1)) (0, 1)
    simp [OMA.S_mo_98704.averaged, Matrix.mul_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_I] at this
