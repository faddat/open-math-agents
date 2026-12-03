import OMAStatements.S_mo_286594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  by_contra hcon
  push Not at hcon
  have hdis : Disjoint s (s.image compl) := by
    rw [Finset.disjoint_left]
    intro a ha hab
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hab
    obtain ⟨i, hi⟩ := hcon b hb bᶜ ha
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Finset.mem_compl.1 h2) h1
    · exact h2 (Finset.mem_compl.2 h1)
  have hcard : (s ∪ s.image compl).card ≤ 2 ^ n := by
    calc (s ∪ s.image compl).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
          Finset.card_le_univ _
      _ = 2 ^ n := by simp
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ compl_injective] at hcard
  omega
