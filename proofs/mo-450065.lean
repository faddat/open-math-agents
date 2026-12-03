import OMAStatements.S_mo_450065
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  intro X
  refine ⟨by simp [X], by norm_num [X], fun t ht => ?_⟩
  have hm : max (t-1) 0 = 0 := max_eq_right (by linarith [ht.2])
  rw [hm]
  refine ⟨by simp [X], ?_⟩
  exact (((hasDerivAt_id t).const_mul (9/4:ℝ)).const_sub (1/2:ℝ)).congr_deriv (by simp [X]; norm_num)
