import OMAStatements.S_mo_219223
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  have hd : dist ((![0, ε / 2] : Fin 2 → ℝ) 0) ((![0, ε / 2] : Fin 2 → ℝ) 1) = ε / 2 := by
    simp [Real.dist_eq, abs_of_pos (half_pos hε), hε.le]
  have hd' : dist ((![0, ε / 2] : Fin 2 → ℝ) 1) ((![0, ε / 2] : Fin 2 → ℝ) 0) = ε / 2 := by
    rw [dist_comm]
    exact hd
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), fun hsub => ?_⟩
  have hx : (![0, ε / 2] : Fin 2 → ℝ) ∈ OMA.S_mo_219223.config 0 := by
    intro i j hij
    have hc : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hd]; positivity
    · rw [hd']; positivity
  have := hsub hx 0 1 (by decide)
  rw [hd] at this
  linarith
