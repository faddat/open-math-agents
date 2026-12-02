import OMAStatements.S_mo_243099
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  refine ⟨-1, 1, !![0, -1; 1, 0], ?_, Matrix.isSymm_one, ?_, ?_, ?_⟩
  · intro i j hij
    simp [Matrix.one_apply, hij]
  · simp [Matrix.det_fin_two]
  · apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨H, hH⟩
    have := congrFun (congrFun hH 0) 0
    simp at this
    norm_num at this
