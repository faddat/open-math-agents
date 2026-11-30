import OMAStatements.S_mo_133708
import Mathlib


open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_133708.main := by
  intro s hs
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have : (0 : ℝ) < (Nat.factorial n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    positivity
  · have e : ∀ n : ℕ, ‖(1 : ℝ) / (Nat.factorial (n + 1) : ℝ) ^ s‖ /
        ‖(1 : ℝ) / (Nat.factorial n : ℝ) ^ s‖ = ((n : ℝ) + 1) ^ (-s) := by
      intro n
      have h0 : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) h0.le, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity), Real.rpow_neg h1.le]
      push_cast
      have : (0 : ℝ) < (Nat.factorial n : ℝ) ^ s := Real.rpow_pos_of_pos h0 s
      have : (0 : ℝ) < ((n : ℝ) + 1) ^ s := Real.rpow_pos_of_pos h1 s
      field_simp
    simp_rw [e]
    exact (tendsto_rpow_neg_atTop hs).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
