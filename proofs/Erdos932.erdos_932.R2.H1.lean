import OMAReductions.R_Erdos932_erdos_932_R2
import Mathlib

/-! Bridge: a finite set `S` has `#(S ∩ [0,N)) ≤ #S` for every `N`, which fails at `m = #S + 1`. -/

namespace E932R2H1

theorem bridge (S : Set ℕ) (h : ∀ m : ℕ, ∃ N : ℕ, m ≤ (S ∩ Set.Iio N).ncard) : S.Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := h (S.ncard + 1)
  have hle : (S ∩ Set.Iio N).ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_left hfin
  omega

end E932R2H1

theorem OMA.solution : OMA.R_Erdos932_erdos_932_R2.H1 := by
  intro h
  exact E932R2H1.bridge _ h
