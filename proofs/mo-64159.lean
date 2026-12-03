import OMAStatements.S_mo_64159
import Mathlib

open OMA.S_mo_64159


theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y h1 h2
  have hx : x = 1 := by linear_combination h2
  subst hx
  have hy : y ^ 2 = 0 := by linear_combination h1
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hy
  subst this
  norm_num
