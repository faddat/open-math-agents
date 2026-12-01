import OMAReductions.R_oeis_a258670_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a258670_R1.H1 := by
  intro h
  refine h (fun n => Nat.factorial (2 * n)) ⟨1, one_pos, 4, fun n hn => ?_⟩
  have key : n ^ 4 ≤ Nat.factorial (2 * n) :=
    calc n ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (n + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
      _ ≤ Nat.factorial n * (n + 1) ^ n := Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)
      _ ≤ Nat.factorial (n + n) := Nat.factorial_mul_pow_le_factorial
      _ = Nat.factorial (2 * n) := by rw [two_mul]
  rw [one_mul]
  exact_mod_cast key
