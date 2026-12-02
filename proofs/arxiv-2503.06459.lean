import OMAStatements.S_arxiv_2503_06459
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := by
  intro z hz
  have hez : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < 1 - Real.exp (-z) := by linarith
  have hlt : 1 - Real.exp (-z) < 1 := by linarith [Real.exp_pos (-z)]
  rw [abs_of_neg (Real.log_neg hpos hlt)]
  rcases le_or_gt z 1 with hz1 | hz1
  · apply le_max_of_le_right
    have hw : z / 2 ≤ 1 - Real.exp (-z) := by
      have hz' : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
      have hp := Real.exp_pos (-z)
      nlinarith [mul_le_mul_of_nonneg_left hz' hp.le]
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.2 hpos)
    rw [inv_eq_one_div, div_le_div_iff₀ hpos hz]
    linarith
  · apply le_max_of_le_left
    have he : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by nlinarith [Real.exp_pos (-1)]
    have h4 : Real.exp (-1) ≤ 1 - Real.exp (-z) := by linarith
    have := Real.log_le_log (Real.exp_pos _) h4
    rw [Real.log_exp] at this
    linarith
