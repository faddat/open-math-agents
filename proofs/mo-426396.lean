import OMAStatements.S_mo_426396
import Mathlib

open OMA.S_mo_426396 

theorem OMA.solution : type_of% @OMA.S_mo_426396.main := by
  intro n hn
  let e : {π : Nat.Partition n // 1 ∈ π.parts} ≃ Nat.Partition (n - 1) :=
  { toFun := fun π => ⟨π.1.parts.erase 1, fun hi => π.1.parts_pos (Multiset.mem_of_mem_erase hi), by
        have h := π.1.parts_sum
        have h2 := Multiset.sum_erase π.2
        omega⟩
    invFun := fun σ => ⟨⟨1 ::ₘ σ.parts, fun hi => by
        rcases Multiset.mem_cons.mp hi with h | h
        · omega
        · exact σ.parts_pos h, by rw [Multiset.sum_cons, σ.parts_sum]; omega⟩,
        Multiset.mem_cons_self _ _⟩
    left_inv := fun π => by
      apply Subtype.ext
      apply Nat.Partition.ext
      simp [Multiset.cons_erase π.2]
    right_inv := fun σ => by
      apply Nat.Partition.ext
      simp }
  rw [← Fintype.card_congr e, Fintype.card_subtype_compl]
  have := Fintype.card_subtype_le (fun π : Nat.Partition n => 1 ∈ π.parts)
  omega
