import OMAStatements.S_oeis_a020769
import Mathlib

-- A finite computation of the first 99 digits, evaluated by the kernel.

theorem OMA.solution : type_of% @OMA.S_oeis_a020769.main := by
  decide +kernel
