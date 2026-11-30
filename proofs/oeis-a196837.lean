import OMAStatements.S_oeis_a196837
import Mathlib

open Polynomial OMA.S_oeis_a196837

private theorem rev_lin (k : ℤ) : (X - C k : ℤ[X]).reverse = 1 - k • X := by
  have h : (X - C k : ℤ[X]).natDegree = 1 := natDegree_X_sub_C k
  rw [reverse, h, sub_eq_add_neg, reflect_add, ← C_neg, reflect_C]
  have : reflect 1 (X : ℤ[X]) = 1 := by
    have h := reflect_monomial (R := ℤ) 1 1
    rw [revAt_le le_rfl] at h
    rw [pow_one, pow_zero] at h
    exact h
  rw [this]
  simp [sub_eq_add_neg, smul_eq_C_mul]

private theorem rev_prod (s : Finset ℕ) :
    (∏ k ∈ s, (X - C (k : ℤ) : ℤ[X])).reverse = ∏ k ∈ s, (1 - (k : ℤ) • X : ℤ[X]) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, reverse_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, reverse_mul_of_domain, ih, rev_lin]

private theorem Pform (n : ℕ) :
    P n = (n : ℤ[X]) * (∏ k ∈ Finset.Icc 1 n, (1 - (k : ℤ) • X : ℤ[X]))
      - X * derivative (∏ k ∈ Finset.Icc 1 n, (1 - (k : ℤ) • X : ℤ[X])) := by
  classical
  rw [derivative_prod_finset, Finset.mul_sum, P]
  have hn : (n : ℤ[X]) = ∑ _j ∈ Finset.Icc 1 n, (1 : ℤ[X]) := by simp
  rw [hn, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase _ _ hj]
  simp only [smul_eq_C_mul, derivative_sub, derivative_one, derivative_mul, derivative_C,
    derivative_X]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a196837.main := by
  intro n hn m hm
  rw [T, Pform, coeff_sub]
  have hc : ((n : ℤ[X]) * (∏ k ∈ Finset.Icc 1 n, (1 - (k : ℤ) • X : ℤ[X]))).coeff m
      = (n : ℤ) * (∏ k ∈ Finset.Icc 1 n, (1 - (k : ℤ) • X : ℤ[X])).coeff m := by
    rw [← C_eq_natCast, coeff_C_mul]
  have hd : (X * derivative (∏ k ∈ Finset.Icc 1 n, (1 - (k : ℤ) • X : ℤ[X]))).coeff m
      = (m : ℤ) * (∏ k ∈ Finset.Icc 1 n, (1 - (k : ℤ) • X : ℤ[X])).coeff m := by
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  rw [hc, hd, ← sub_mul]
  congr 1
  rw [← rev_prod, coeff_reverse, natDegree_finsetProd_X_sub_C_eq_card, Nat.card_Icc,
    Nat.add_sub_cancel, revAt_le hm.le, s1]
  have : (∏ j ∈ Finset.range (n + 1), (X - C (j : ℤ) : ℤ[X]))
      = X * ∏ k ∈ Finset.Icc 1 n, (X - C (k : ℤ) : ℤ[X]) := by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · rw [Finset.range_eq_Ico, Finset.prod_Ico_add' (fun k : ℕ => (X - C ((k : ℕ) : ℤ) : ℤ[X])) 0 n 1]
      congr 1
  rw [this]
  have e : n + 1 - m = (n - m) + 1 := by omega
  rw [e, coeff_X_mul]
