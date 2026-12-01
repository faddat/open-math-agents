import OMAReductions.R_ProthPrime_infinitely_many_proth_primes_R1
import Mathlib

/-! A set of naturals with unboundedly many elements below some bound is infinite. -/

namespace OMA.ProthR1H1

theorem infinite_of_counts (S : Set ℕ) (h : ∀ m : ℕ, ∃ N : ℕ, m ≤ (S ∩ Set.Iio N).ncard) :
    S.Infinite := by
  intro hS
  obtain ⟨N, hN⟩ := h (S.ncard + 1)
  have : (S ∩ Set.Iio N).ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_left hS
  omega

end OMA.ProthR1H1

theorem OMA.solution : OMA.R_ProthPrime_infinitely_many_proth_primes_R1.H1 := by
  intro h
  exact OMA.ProthR1H1.infinite_of_counts _ h
