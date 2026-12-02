import OMAStatements.S_oeis_a282794
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a282794.main := by
  intro k _
  unfold OMA.S_oeis_a282794.P
  constructor <;> intro h <;> omega
