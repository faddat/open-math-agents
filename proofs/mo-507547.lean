import OMAStatements.S_mo_507547
import Mathlib

open OMA.S_mo_507547

theorem OMA.solution : type_of% @OMA.S_mo_507547.main := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact ⟨190, by decide⟩ | exact ⟨395, by decide⟩ | exact ⟨430, by decide⟩
      | exact ⟨878, by decide⟩ | exact ⟨421, by decide⟩ | exact ⟨454, by decide⟩
      | exact ⟨890, by decide⟩ | exact ⟨571, by decide⟩ | exact ⟨955, by decide⟩
      | exact ⟨970, by decide⟩
  · intro A hA
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    by_contra hab
    have h := (hA a ha.1 b hb.1 hab).nonneg
    linarith [ha.2, hb.2]
