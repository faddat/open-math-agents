import OMAStatements.S_mo_417156
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos r dr
  have hS : HasDerivAt (fun s => (x s) ^ 2 + (y s) ^ 2) (2 * x t * dx + 2 * y t * dy) t :=
    ((hx.pow 2).add (hy.pow 2)).congr_deriv (by first | ring1 | (norm_num; ring1))
  have hR : HasDerivAt (fun s => Real.sqrt ((x s) ^ 2 + (y s) ^ 2))
      ((2 * x t * dx + 2 * y t * dy) / (2 * Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) t :=
    hS.sqrt hpos.ne'
  have hr : 0 < Real.sqrt ((x t) ^ 2 + (y t) ^ 2) := Real.sqrt_pos.mpr hpos
  refine ⟨hx.div hR hr.ne', hy.div hR hr.ne', ?_⟩
  have hr2 : r ^ 2 = (x t) ^ 2 + (y t) ^ 2 := Real.sq_sqrt hpos.le
  rw [div_pow, div_pow, ← add_div, hr2, div_self hpos.ne']
