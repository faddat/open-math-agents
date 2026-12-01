import OMAStatements.S_oeis_a059799
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a059799.main := by
  refine ⟨{n | Nat.Prime n ∧ ∃ k : ℕ, k ^ 2 = n + OMA.S_oeis_a059799.reverseDecimal n},
    fun n => Iff.rfl, ?_⟩
  intro s hs
  ext n
  exact hs n
