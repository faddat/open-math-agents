import OMAStatements.S_mo_134653
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_134653.main := by
  intro R _ x u h0 h1 hrec
  have P : ∀ m, (∀ n, u (m + n + 2) = u (m + 1) * u (n + 1) - u m * u n) ∧
      (∀ n, u (m + 1 + n + 2) = u (m + 1 + 1) * u (n + 1) - u (m + 1) * u n) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun n => ?_, fun n => ?_⟩
      · rw [show 0 + n + 2 = n + 2 by ring, hrec n, h0, h1]; ring
      · rw [show 0 + 1 + n + 2 = (n + 1) + 2 by ring, hrec (n + 1), hrec n,
          show 0 + 1 + 1 = 0 + 2 by ring, hrec 0, h0, h1]
        ring
    | succ m ih =>
      refine ⟨ih.2, fun n => ?_⟩
      rw [show m + 1 + 1 + n + 2 = (m + n + 2) + 2 by ring, hrec (m + n + 2),
        show m + n + 2 + 1 = m + 1 + n + 2 by ring, ih.2 n, ih.1 n,
        show m + 1 + 1 + 1 = (m + 1) + 2 by ring, hrec (m + 1),
        show m + 1 + 1 = m + 2 by ring, hrec m]
      ring
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) = j + j + 2 by ring, (P j).1 j, show j + 1 - 1 = j by omega]
  ring
