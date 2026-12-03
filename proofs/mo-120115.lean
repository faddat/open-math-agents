import OMAStatements.S_mo_120115
import Mathlib
open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  constructor
  · simp
  · have h := integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (by norm_num : (0:ℝ) < 1)
    have h1 : (∫ t : ℝ in Ioi (1:ℝ), 1/t^2) = ∫ t : ℝ in Ioi (1:ℝ), t ^ (-2:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := lt_trans one_pos ht
      simp only
      rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg ht'.le, Real.rpow_natCast, one_div]
    rw [h1, h]
    norm_num
