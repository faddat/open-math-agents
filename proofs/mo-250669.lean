import OMAStatements.S_mo_250669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  refine ⟨1 / 2, 1 / 2, 0, 0, 2, -1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun t => by simp; ring, fun t => by simp; ring⟩
