import OMAStatements.S_mo_152939

-- Credit: @faddat

theorem OMA.solution : type_of% @OMA.S_mo_152939.main := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨n, F, G, -, -, eq⟩ := Module.Finite.exists_comp_eq_id_of_projective B C
  refine ⟨n, fun i => h ∘ₗ ((LinearMap.toSpanSingleton B C (F (Pi.single i 1))).restrictScalars A),
    fun i => (LinearMap.proj i) ∘ₗ G, ?_⟩
  ext c
  have h1 : F (G c) = c := by
    have := congrArg (fun L => L c) eq
    simpa using this
  have h2 := LinearMap.pi_apply_eq_sum_univ F (G c)
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_restrictScalars, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply]
  rw [← map_sum]
  congr 1
  have h3 : ∀ i : Fin n, (Pi.single i (1 : B) : Fin n → B) = fun j => if i = j then 1 else 0 := by
    intro i
    funext j
    simp [Pi.single_apply, eq_comm]
  calc c = F (G c) := h1.symm
    _ = _ := h2
    _ = _ := by simp only [h3]
