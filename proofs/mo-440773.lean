import OMAStatements.S_mo_440773
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  let g : ConnectedComponents X → ℝ := fun c => f (Function.surjInv ConnectedComponents.surjective_coe c)
  apply (Set.finite_range g).subset
  rintro _ ⟨x, rfl⟩
  refine ⟨(x : ConnectedComponents X), ?_⟩
  have h := Function.surjInv_eq ConnectedComponents.surjective_coe (x : ConnectedComponents X)
  rw [ConnectedComponents.coe_eq_coe] at h
  exact hf _ _ (h ▸ mem_connectedComponent)
