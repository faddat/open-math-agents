import OMAStatements.S_mo_441973
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · have : (fun x : ℝ => (0 : ℝ)^2 - x^2 * (x - 1)) = fun x => x^2 - x^3 := by funext x; ring
    rw [this]
    exact ((hasDerivAt_pow 2 (0:ℝ)).sub (hasDerivAt_pow 3 (0:ℝ))).congr_deriv (by simp)
  · have : (fun y : ℝ => y^2 - (0 : ℝ)^2 * (0 - 1)) = fun y => y^2 := by funext y; ring
    rw [this]
    exact (hasDerivAt_pow 2 (0:ℝ)).congr_deriv (by simp)
