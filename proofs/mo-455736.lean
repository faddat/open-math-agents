import OMAStatements.S_mo_455736
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hm hpl
  have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases this with h | h | h
  · right
    omega
  · exfalso
    have h3 : 3 ∣ 2 * p + 1 := by omega
    have := Nat.Prime.eq_one_or_self_of_dvd hpl 3 h3
    omega
  · left
    have h3 : 3 ∣ 2 * p - 1 := by omega
    have := Nat.Prime.eq_one_or_self_of_dvd hm 3 h3
    omega
