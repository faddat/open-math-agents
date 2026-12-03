import OMAStatements.S_mo_487403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  have h1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have h37 : Real.arctan (1/3) + Real.arctan (1/7) = Real.arctan (1/2) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have h23 : Real.arctan (1/2) + Real.arctan (1/3) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have i2 : Real.arctan 2 = Real.pi / 2 - Real.arctan (1/2) := by
    have := Real.arctan_inv_of_pos (by norm_num : (0:ℝ) < 2); rw [one_div]; linarith
  have i3 : Real.arctan 3 = Real.pi / 2 - Real.arctan (1/3) := by
    have := Real.arctan_inv_of_pos (by norm_num : (0:ℝ) < 3); rw [one_div]; linarith
  have i7 : Real.arctan 7 = Real.pi / 2 - Real.arctan (1/7) := by
    have := Real.arctan_inv_of_pos (by norm_num : (0:ℝ) < 7); rw [one_div]; linarith
  rw [i2, i3, i7, h1]
  have e2 : Real.arctan (1/2) = Real.pi / 4 - Real.arctan (1/3) := by linarith
  have e7 : Real.arctan (1/7) = Real.pi / 4 - 2 * Real.arctan (1/3) := by linarith
  rw [e2, e7]
  ring
