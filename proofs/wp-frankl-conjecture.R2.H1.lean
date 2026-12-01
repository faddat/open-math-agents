import OMAReductions.R_wp_frankl_conjecture_R2
import Mathlib

-- Step wp-frankl-conjecture.R2.H1: if the singleton {x} is in the union-closed family, then
-- A ↦ A ∪ {x} injects the members avoiding x into the members containing x.

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R2.H1 := by
  intro α F hU _ hx
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, ?_⟩
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun A : Set α => x ∈ A)
  have hle : (F.filter (fun A : Set α => ¬ x ∈ A)).card ≤ (F.filter (fun A : Set α => x ∈ A)).card := by
    apply Finset.card_le_card_of_injOn (fun A => A ∪ {x})
    · intro A hA
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA ⊢
      exact ⟨hU A hA.1 {x} hx, Or.inr rfl⟩
    · intro A hA B hB hAB
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA hB
      ext y
      by_cases hy : y = x
      · subst hy; exact ⟨fun h => absurd h hA.2, fun h => absurd h hB.2⟩
      · have := congrArg (fun S : Set α => y ∈ S) hAB
        simp only [Set.mem_union, Set.mem_singleton_iff, hy, or_false] at this
        exact Iff.of_eq this
  have heq : (@Finset.filter _ (fun A => x ∈ A) (fun _ => Classical.propDecidable _) F) =
      F.filter (fun A : Set α => x ∈ A) := by
    ext A; simp
  rw [heq]
  omega
