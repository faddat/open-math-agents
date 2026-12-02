import OMAStatements.S_mo_423682
import Mathlib

open OMA.S_mo_423682 

theorem OMA.solution : type_of% @OMA.S_mo_423682.main :=
  fun _ f g => Finset.sum_mul_sq_le_sq_mul_sq _ f g
