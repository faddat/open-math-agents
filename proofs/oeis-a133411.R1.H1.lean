import OMAReductions.R_oeis_a133411_R1
import Mathlib

-- Step oeis-a133411.R1.H1: base case, both sequences start with 1 at index 1.

theorem OMA.solution : OMA.R_oeis_a133411_R1.H1 := by
  simp [OMA.R_oeis_a133411_R1.H1, OMA.S_oeis_a133411.a, OMA.S_oeis_a133411.b]
