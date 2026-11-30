import OMAStatements.S_mo_262346

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block
  simp only
  refine ⟨Matrix.PosSemidef.one.submatrix block, ?_, fun i => by simp, fun i j h => ?_⟩
  · have e : (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block block =
        (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block id *
          (1 : Matrix (Fin q) (Fin q) ℝ).submatrix id block := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [e]
    refine (Matrix.rank_mul_le_right _ _).trans ?_
    simpa using Matrix.rank_le_card_height ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix id block)
  · simp [Matrix.one_apply_ne h]
