import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R5
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R5.H2
-- Credit: @faddat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R5.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R5.H2
  intro p n r _ h
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [Nat.zero_le (n % p ^ r), Nat.zero_le (p ^ r)]
