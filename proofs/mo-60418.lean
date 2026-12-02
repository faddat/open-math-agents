import OMAStatements.S_mo_60418
import Mathlib

open OMA.S_mo_60418 

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60418.main) := by
  intro h
  have := h Bool (fun b => if b then 9 / 10 else 1 / 10) (by intro s; split_ifs <;> norm_num)
    (by simp [Fintype.sum_bool]; norm_num) 1 (3 / 5)
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp] at this
  simp [Fintype.sum_bool, Fin.forall_fin_one] at this
  norm_num at this
