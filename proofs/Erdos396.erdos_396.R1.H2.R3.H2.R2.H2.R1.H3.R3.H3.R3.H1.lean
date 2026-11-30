import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R3
import Mathlib

/-! At a prime `p`, the exponent of `p` in the factorization of `m` is `padicValNat p m`;
this is `Nat.factorization_def`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R3.H1 := by
  intro p m hp
  exact Nat.factorization_def m hp
