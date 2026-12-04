import OMAStatements.S_arxiv_2405_00996
import Mathlib

open OMA.S_arxiv_2405_00996 in
lemma oma2405_step (m s : ℕ) : satakeCoeff (2 * m + 2 + s) (m + 1) =
    ((2 * m + 2 + s).choose (m + 1) : ℚ) - ((2 * m + 2 + s).choose m : ℚ) := by
  rw [Nat.cast_choose ℚ (by omega : m + 1 ≤ 2 * m + 2 + s),
    Nat.cast_choose ℚ (by omega : m ≤ 2 * m + 2 + s)]
  unfold satakeCoeff
  rw [show 2 * m + 2 + s - 2 * (m + 1) + 1 = s + 1 by omega,
    show 2 * m + 2 + s - (m + 1) + 1 = m + s + 1 + 1 by omega,
    show 2 * m + 2 + s - (m + 1) = m + s + 1 by omega,
    show 2 * m + 2 + s - m = m + s + 1 + 1 by omega]
  rw [Nat.factorial_succ (m + s + 1), Nat.factorial_succ m]
  have h1 : ((m + s + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

open OMA.S_arxiv_2405_00996 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00996.main := by
  intro k
  have key : ∀ m, m ≤ k / 2 →
      ∑ j ∈ Finset.range (m + 1), satakeCoeff k j = (k.choose m : ℚ) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      rw [Finset.sum_range_one]
      simp only [satakeCoeff, mul_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
        Nat.choose_zero_right]
      rw [Nat.factorial_succ]
      push_cast
      field_simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      obtain ⟨s, hs⟩ : ∃ s, k = 2 * m + 2 + s := ⟨k - (2 * m + 2), by omega⟩
      subst hs
      rw [oma2405_step]
      ring
  rw [key _ le_rfl, Nat.cast_choose ℚ (Nat.div_le_self k 2), show k - k / 2 = (k + 1) / 2 by omega,
    mul_comm ((k / 2).factorial : ℚ)]
