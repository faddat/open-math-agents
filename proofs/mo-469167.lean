import OMAStatements.S_mo_469167
import Mathlib

open OMA.S_mo_469167 

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_469167.main := by
  constructor
  · decide +kernel
  · decide +kernel
