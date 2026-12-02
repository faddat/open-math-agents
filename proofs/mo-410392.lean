import OMAStatements.S_mo_410392
import Mathlib

-- mo-410392: the four corners of the unit square, and 5 / pi < 2.

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro k l hkl
    rw [Real.one_le_sqrt]
    fin_cases k <;> fin_cases l <;> simp at hkl ⊢ <;> norm_num
  · have hpi := Real.pi_gt_three
    have h : (1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2) < 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have : Int.floor ((1 + 4 * 1 : ℝ) / (Real.pi * 1 ^ 2)) < 2 := by
      rw [Int.floor_lt]; exact_mod_cast h
    omega
