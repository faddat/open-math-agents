import OMAStatements.S_mo_496974
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_496974.main := by
  intro A hA hAA
  have hdet : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 hA).2
  rw [Matrix.det_fin_two] at hdet
  have e00 := congrFun (congrFun hAA 0) 0
  have e01 := congrFun (congrFun hAA 0) 1
  have e10 := congrFun (congrFun hAA 1) 0
  have e11 := congrFun (congrFun hAA 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at e00 e01 e10 e11
  have hps : A 0 0 * (A 0 0 + A 1 1) = 2 := by linear_combination e00 + hdet
  have hsum : A 0 0 + A 1 1 ≠ 0 := by
    intro h; rw [h, mul_zero] at hps; norm_num at hps
  have hq : A 0 1 = 0 := by
    have : A 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination e01
    exact (mul_eq_zero.1 this).resolve_right hsum
  have hr : A 1 0 = 0 := by
    have : A 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination e10
    exact (mul_eq_zero.1 this).resolve_right hsum
  rw [hq, hr] at e00 hdet
  have hp2 : (A 0 0 - 1) * (A 0 0 + 1) = 0 := by linear_combination e00
  have hp0 : A 0 0 ≠ 0 := by intro h; rw [h] at hdet; simp at hdet
  have hs : A 1 1 = A 0 0 := by
    have : A 0 0 * (A 1 1 - A 0 0) = 0 := by linear_combination hdet - e00
    exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hp0))
  rcases mul_eq_zero.1 hp2 with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq, hr, hs] <;> linear_combination h
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hq, hr, hs] <;> linear_combination h
