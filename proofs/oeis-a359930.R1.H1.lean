import OMAReductions.R_oeis_a359930_R1
import Mathlib

/-!
# Proof of `oeis-a359930.R1.H1`

Bridge: if `P n ^ (1/n) ≤ P (n+1) ^ (1/(n+1))`, raising both sides to the power `n (n+1)` gives
`P n ^ (n+1) ≤ P (n+1) ^ n`, contradicting the integer inequality.
-/

open OMA.S_oeis_a359930 in
theorem OMA.solution : OMA.R_oeis_a359930_R1.H1 := by
  intro h n hn
  have h1 := h n hn
  have hR : ((P (n + 1) : ℕ) : ℝ) ^ n < ((P n : ℕ) : ℝ) ^ (n + 1) := by exact_mod_cast h1
  by_contra hle
  push_neg at hle
  have ha : (0 : ℝ) ≤ (P (n + 1) : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ (P n : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have key : ((P n : ℝ) ^ (1 / (n : ℝ))) ^ ((n : ℝ) * ((n : ℝ) + 1)) ≤
      ((P (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1))) ^ ((n : ℝ) * ((n : ℝ) + 1)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hb _) hle (by positivity)
  rw [← Real.rpow_mul hb, ← Real.rpow_mul ha] at key
  have e1 : 1 / (n : ℝ) * ((n : ℝ) * ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) := by
    push_cast
    first
      | (field_simp; done)
      | (field_simp; ring)
  have e2 : 1 / ((n : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) + 1)) = ((n : ℕ) : ℝ) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast] at key
  linarith
