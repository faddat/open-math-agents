import OMAStatements.S_mo_161824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA h2
  simpa using hA.four_dvd_card (by simpa using h2)
