import OMAStatements.S_mo_235369
import Mathlib

open OMA.S_mo_235369 in
theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hyx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have hrec : ∀ k : ℕ, ∀ z : ℝ,
      H (k + 2) z = 2 * z * H (k + 1) z - 2 * ((k : ℝ) + 1) * H k z := fun k z => rfl
  induction n with
  | zero =>
    have h2x : H 2 x = 2 * x * (2 * x) - 2 * 1 := by
      have := hrec 0 x; simpa [H] using this
    have h2y : H 2 y = 2 * y * (2 * y) - 2 * 1 := by
      have := hrec 0 y; simpa [H] using this
    have h1x : H 1 x = 2 * x := rfl
    have h1y : H 1 y = 2 * y := rfl
    have h0y : H 0 y = 1 := rfl
    simp only [Finset.sum_range_one, zero_add, Nat.factorial_zero, Nat.cast_one, pow_zero,
      Nat.cast_zero, h1x, h1y, h0y, h2x, h2y, one_add_one_eq_two]
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have r3x : H (n + 3) x = 2 * x * H (n + 2) x - 2 * (((n + 1 : ℕ) : ℝ) + 1) * H (n + 1) x :=
      hrec (n + 1) x
    have r3y : H (n + 3) y = 2 * y * H (n + 2) y - 2 * (((n + 1 : ℕ) : ℝ) + 1) * H (n + 1) y :=
      hrec (n + 1) y
    have r2y := hrec n y
    push_cast at r3x r3y
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hHn : H n y = (2 * y * H (n + 1) y - H (n + 2) y) / (2 * ((n : ℝ) + 1)) := by
      field_simp
      linarith [r2y]
    simp only [add_assoc, Nat.reduceAdd, Nat.factorial_succ]
    push_cast
    rw [r3x, r3y, hHn]
    field_simp
    ring
