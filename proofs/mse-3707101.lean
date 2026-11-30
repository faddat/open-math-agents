import OMAStatements.S_mse_3707101
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3707101.main := by
  intro x y t hx hy
  refine ⟨?_, fun h => ?_⟩
  · have := (hx.pow 2).add (hy.pow 2)
    refine this.congr_deriv ?_
    push_cast
    ring
  · have hpos : 0 < (x t) ^ 2 + (y t) ^ 2 := by
      rcases h with h | h
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
      · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
    refine ⟨hpos, ?_⟩
    have h4 : 0 < (x t) ^ 4 + (y t) ^ 4 := by
      rcases h with h | h
      · have : 0 < (x t) ^ 4 := by positivity
        positivity
      · have : 0 < (y t) ^ 4 := by positivity
        positivity
    linarith
