import OMAReductions.R_oeis_a077510_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a077510_R2.H1 := by
  intro k hk
  have hk' : (17 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have h1 := Chebyshev.psi_ge k
  have h2 := Chebyshev.psi_le_primeCounting_mul_log k
  have hl2 := Real.log_two_gt_d9
  have ht0 : (0.3598 : ℝ) * k ≤ (k : ℝ) * (Real.log 2 - 1 / 3) := by nlinarith
  have hexp : (k : ℝ) + 1 ≤ Real.exp ((k : ℝ) * (Real.log 2 - 1 / 3)) := by
    have := Real.quadratic_le_exp_of_nonneg (x := (k : ℝ) * (Real.log 2 - 1 / 3)) (by nlinarith)
    nlinarith
  have hlog1 : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) * (Real.log 2 - 1 / 3) := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact hexp
  rw [div_le_iff₀ (by positivity)]
  nlinarith
