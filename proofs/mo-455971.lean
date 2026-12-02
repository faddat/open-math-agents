import OMAStatements.S_mo_455971
import Mathlib

open OMA.S_mo_455971 

theorem OMA.solution : type_of% @OMA.S_mo_455971.main :=
  fun _ f g => Finset.sum_mul_sq_le_sq_mul_sq _ f g
