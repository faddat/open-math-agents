import OMAStatements.S_mo_41573
import Mathlib

open OMA.S_mo_41573 

theorem OMA.solution : type_of% @OMA.S_mo_41573.main :=
  fun _ ho hd => dense_iInter_of_isOpen_nat ho hd
