import OMAStatements.S_mo_406751
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  rw [Multiset.map_id', show Finset.image (⇑π) S = S.map π.toEmbedding from by
    ext x; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]]
  constructor
  · intro h
    apply Finset.val_injective
    rw [Finset.map_val]
    exact h.symm
  · intro h
    have := congrArg Finset.val h
    rw [Finset.map_val] at this
    exact this.symm
