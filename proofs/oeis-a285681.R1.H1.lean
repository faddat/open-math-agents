import OMAReductions.R_oeis_a285681_R1
import Mathlib

/-!
# Proof of `oeis-a285681.R1.H1`

With `s = √5`, `s^2 = 5`: `1/t = (15 - s)/22`, `1/u = (4 - s)/11`, `1/v = (3s - 1)/22`, which add
up to `1`.
-/

open OMA.S_oeis_a285681 in
theorem OMA.solution : OMA.R_oeis_a285681_R1.H1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have ht : (15 + Real.sqrt 5) / 10 ≠ 0 := by positivity
  have hu : 4 + Real.sqrt 5 ≠ 0 := by positivity
  have hv : (1 + 3 * Real.sqrt 5) / 2 ≠ 0 := by positivity
  rw [OMA.R_oeis_a285681_R1.H1, t, u, v]
  have h1 : (15 + Real.sqrt 5) ≠ 0 := by positivity
  have h2 : (1 + 3 * Real.sqrt 5) ≠ 0 := by positivity
  field_simp
  nlinarith [hs]
