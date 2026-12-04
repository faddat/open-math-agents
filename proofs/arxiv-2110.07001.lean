import OMAStatements.S_arxiv_2110_07001
import Mathlib

open OMA.S_arxiv_2110_07001
open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_07001.main := by
  have hrec : ∀ n, numerator (n + 1) =
      C ((n : ℂ) + 1) * (X * numerator n) + X * (numerator n).derivative
        - X * (X * (numerator n).derivative) := by
    intro n
    rw [numerator]
    have : (n + 1 : ℂ[X]) = C ((n : ℂ) + 1) := by simp
    rw [this]; ring
  have hdeg : ∀ n, (numerator n).natDegree ≤ n + 1 := by
    intro n
    induction n with
    | zero => simp [numerator]
    | succ n ih =>
      rw [hrec]
      have hd : (numerator n).derivative.natDegree ≤ n :=
        (natDegree_derivative_le _).trans (by omega)
      have hX : ∀ q : ℂ[X], (X * q).natDegree ≤ q.natDegree + 1 := fun q =>
        (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact (natDegree_C_mul_le _ _).trans ((hX _).trans (by omega))
      · exact (hX _).trans (by omega)
      · exact (hX _).trans (by have := hX (derivative (numerator n)); omega)
  have hc0 : ∀ n, (numerator n).coeff 0 = 0 := by
    intro n
    cases n with
    | zero => simp [numerator]
    | succ n => rw [hrec]; simp
  refine fun n => ⟨hdeg n, hc0 n, ?_⟩
  intro i hi hin
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [hrec]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative]
  cases j with
  | zero => simp [hc0 n]
  | succ j =>
    simp only [coeff_X_mul, coeff_derivative, Nat.add_sub_cancel]
    have : ((n + 2 - (j + 1 + 1) : ℕ) : ℂ) = (n : ℂ) - j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; push_cast; ring
