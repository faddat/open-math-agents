import OMAStatements.S_mo_247882
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨fun x y u v hx1 hx2 hy1 hy2 hu1 hu2 hv1 hv2 => ?_, by norm_num⟩
  have h1 : (x - u) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x + u) (by linarith : (0 : ℝ) ≤ x - u + 1)]
  have h2 : (y - v) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - y + v) (by linarith : (0 : ℝ) ≤ y - v + 1)]
  linarith
