import OMAStatements.S_mo_416529
import Mathlib

open OMA.S_mo_416529

theorem s1 : samples (Fin 2) 1 = {{0}, {1}} := by
  unfold samples; decide

theorem s2 : samples (Fin 2) 2 = {Finset.univ} := by
  unfold samples; decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416529.main) := by
  intro h
  have key := h (Fin 2) 1 (1 / 2) (fun u => if u = 1 then 1 else 0)
    (fun S u => if u ∈ S then 1 else 0) (fun _ u => if u = 1 then 1 else 0)
    (by norm_num) (by simp) (by norm_num) (by norm_num)
    (fun u => by fin_cases u <;> simp)
    (by
      intro S hS
      rw [s1] at hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl <;> refine ⟨fun u => by split_ifs <;> norm_num, ?_⟩ <;>
        simp [Fin.sum_univ_two])
    (by
      intro S hS
      rw [s2] at hS
      simp only [Finset.mem_singleton] at hS
      subst hS
      refine ⟨fun u => by split_ifs <;> norm_num, ?_⟩
      simp [Fin.sum_univ_two])
    (by
      unfold successMass goodBest
      rw [s1]
      simp [Fin.sum_univ_two]
      norm_num)
    (by
      unfold successMass goodHalf
      rw [s2]
      simp only [Finset.sum_singleton, Fin.sum_univ_two]
      split_ifs with h1 h2 h3
      all_goals first
        | (rename_i hl; exact absurd ⟨Finset.mem_univ _, Finset.one_le_card.2 ⟨0, by simp⟩⟩ hl)
        | (norm_num; done))
  unfold meanOutput at key
  rw [s1, s2] at key
  simp [Finset.filter_insert, Finset.filter_singleton] at key
