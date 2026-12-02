import OMAStatements.S_mo_402136
import Mathlib

open OMA.S_mo_402136 

theorem OMA.solution : type_of% @OMA.S_mo_402136.main :=
  fun _ _ _ A B C => Finset.ruzsa_triangle_inequality_sub_sub_sub A B C
