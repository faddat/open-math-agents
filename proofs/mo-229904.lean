import OMAStatements.S_mo_229904
import Mathlib

open OMA.S_mo_229904 in
theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  constructor
  · intro H
    have := congrFun (congrFun (H 1 1 0 (by norm_num)) 0) 1
    simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] at this
    try norm_num at this
  · intro a b c h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x₁, x₂, Matrix.mul_apply, Fin.sum_univ_three] <;> (try field_simp) <;> ring
