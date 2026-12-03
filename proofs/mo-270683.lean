import OMAStatements.S_mo_270683
import Mathlib

open OMA.S_mo_270683


theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  refine ⟨fun x y hxy => by nlinarith [mul_lt_mul_of_pos_left hxy (by linarith : (0:ℝ) < a)],
    fun x hx => ⟨by nlinarith, by linarith, by linarith [Real.sqrt_nonneg x]⟩, ?_⟩
  have h := (tendsto_const_nhds (x := a)).sub tendsto_inv_atTop_zero
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with x hx
  rw [sub_div, mul_div_assoc, div_self hx.ne', mul_one, one_div]
