import OMAStatements.S_mo_344894

open OMA.S_mo_344894

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hdet hdiv T
  choose U hU using fun i => hdiv (Matrix.det P) hdet (T i)
  refine ⟨fun i => ∑ j, Matrix.adjugate P i j • U j, ?_⟩
  funext i
  simp only [matVecMul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ k, ∑ j, P i j * Matrix.adjugate P j k = (P * Matrix.adjugate P) i k :=
    fun k => (Matrix.mul_apply).symm
  simp_rw [h, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact hU i
