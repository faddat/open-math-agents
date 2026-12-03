import OMAStatements.S_mo_203822
import Mathlib

open OMA.S_mo_203822


theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ hR hσ
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [integral_id]
  have h2 : (Real.sqrt 2 / 2)^2 = 1/2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · intro h
    have h3 : (σ - Real.sqrt 2/2) * (σ + Real.sqrt 2/2) = 0 := by linear_combination h - h2
    rcases mul_eq_zero.mp h3 with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> linear_combination h2
