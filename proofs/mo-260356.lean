import OMAStatements.S_mo_260356
import Mathlib

open OMA.S_mo_260356 in
theorem OMA.solution : type_of% @OMA.S_mo_260356.main := by
  intro V W G H
  let Φ : ((G ≃g G) × (H ≃g H)) → (tensorGraph G H ≃g tensorGraph G H) := fun a =>
    { toFun := fun p => (a.1 p.1, a.2 p.2)
      invFun := fun p => (a.1.symm p.1, a.2.symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, tensorGraph]
        rw [a.1.map_adj_iff, a.2.map_adj_iff] }
  refine ⟨Φ, fun a x y => rfl, fun a b => rfl, ?_⟩
  intro hV hW a b hab
  obtain ⟨v⟩ := hV
  obtain ⟨w⟩ := hW
  have h1 : ∀ x, a.1 x = b.1 x := fun x => congrArg Prod.fst (RelIso.ext_iff.mp hab (x, w))
  have h2 : ∀ y, a.2 y = b.2 y := fun y => congrArg Prod.snd (RelIso.ext_iff.mp hab (v, y))
  exact Prod.ext (RelIso.ext h1) (RelIso.ext h2)
