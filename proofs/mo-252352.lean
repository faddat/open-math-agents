import OMAStatements.S_mo_252352
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hne : ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))) ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hdeg : ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))).natDegree = 2 * 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hcomp : ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))).comp (-X) = (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
    rw [mul_comp, sub_comp, sub_comp, X_comp, C_comp, C_comp]; simp only [map_neg]
    ring
  have hroots : ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))).roots.card =
      ((X - C (1 : ℝ)) * (X - C (-1 : ℝ))).natDegree := by
    rw [hdeg, roots_mul hne, roots_X_sub_C, roots_X_sub_C]
    rfl
  obtain ⟨q, -, -, hq⟩ := h 1 _ one_pos hdeg hcomp hroots
  have h0 := congrArg (eval 0) hq
  simp [eval_comp] at h0
  nlinarith [sq_nonneg (eval 0 q)]
