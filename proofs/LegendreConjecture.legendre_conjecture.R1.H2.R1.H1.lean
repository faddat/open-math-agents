import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1
import Mathlib

/-! Bridge: a prime `n ^ 2 + d` with `1 ≤ d ≤ 2 n` lies strictly between `n ^ 2` and `(n + 1) ^ 2`. -/

namespace LegendreR1H2R1H1

theorem bridge (h : ∀ n : ℕ, 1000 < n → ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * n ∧ (n + d) % 2 = 1 ∧ (n ^ 2 + d).Prime) :
    ∀ n : ℕ, 1000 < n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p := by
  intro n hn
  obtain ⟨d, hd1, hd2, -, hp⟩ := h n hn
  refine ⟨n ^ 2 + d, ⟨by omega, ?_⟩, hp⟩
  have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  omega

end LegendreR1H2R1H1

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1.H1 := by
  intro h
  exact LegendreR1H2R1H1.bridge h
