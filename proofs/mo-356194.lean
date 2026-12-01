import OMAStatements.S_mo_356194

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨M⟩
    letI := M
    have key : ∀ (r : R) (n : ℤ), r • n = n * (r • (1 : ℤ)) := by
      intro r n
      have h := map_zsmul (DistribMulAction.toAddMonoidHom ℤ r) n (1 : ℤ)
      simp only [DistribMulAction.toAddMonoidHom_apply, zsmul_eq_mul, mul_one] at h
      exact h
    exact ⟨{ toFun := fun r => r • (1 : ℤ)
             map_one' := one_smul R (1 : ℤ)
             map_mul' := fun r s => by
               show (r * s) • (1 : ℤ) = r • (1 : ℤ) * s • (1 : ℤ)
               rw [mul_smul, key r (s • (1 : ℤ)), mul_comm]
             map_zero' := zero_smul R (1 : ℤ)
             map_add' := fun r s => add_smul r s (1 : ℤ) }⟩
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩
