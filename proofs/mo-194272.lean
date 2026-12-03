import OMAStatements.S_mo_194272
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  refine ⟨fun v hv => ?_, fun a b => ?_⟩
  · rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hv with h | h
    · left
      exact h
    · right
      exact h
  · rw [Real.volume_Icc]
    congr 1
    rcases le_total (-a) b with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]
      ring
