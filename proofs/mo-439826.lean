import OMAStatements.S_mo_439826
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  refine ⟨fun v h1 h3 h => ?_, fun m hm v h1 h3 => ⟨mul_left_cancel₀ hm (by rw [h1]; ring), mul_left_cancel₀ hm (by rw [h3]; ring)⟩⟩
  rw [h1, h3, show 2*(v 0*(2*v 0)+v 2*(-2*v 2)) = 4 * (v 0 * v 0 - v 2 * v 2) by ring] at h
  generalize v 0 * v 0 - v 2 * v 2 = k at h
  omega
