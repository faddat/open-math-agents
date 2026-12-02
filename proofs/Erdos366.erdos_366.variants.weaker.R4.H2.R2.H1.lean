import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R2.H1 := by
  intro A B X Y W ε k hx hy
  have h := (ε ^ k).prop
  rw [hx, hy] at h
  have h' : ((W ^ 2 : ℕ) : ℤ) = (((A * B) * (2 * A * B * X * Y) ^ 2 + 1 : ℕ) : ℤ) := by
    push_cast at h ⊢
    linarith
  exact_mod_cast h'
