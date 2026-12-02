import OMAStatements.S_mo_487465
import Mathlib

namespace OMA.P487465
open Polynomial

lemma key (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), ((-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2) = 0 := by
  have h := Finset.sum_range_reflect (fun i => (-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2) (d + 1)
  have h2 : ∑ j ∈ Finset.range (d + 1), (fun i => (-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2) (d + 1 - 1 - j)
      = -∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j ≤ d := by simp at hj; omega
    simp only [Nat.add_sub_cancel, Nat.choose_symm hjd]
    have h3 : (-1 : ℤ) ^ (d - j) * (-1) ^ j = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hjd, hd.neg_one_pow]
    have hsq : ((-1 : ℤ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    have h1 : (-1 : ℤ) ^ (d - j) = -(-1) ^ j := by
      calc (-1 : ℤ) ^ (d - j) = (-1) ^ (d - j) * ((-1) ^ j) ^ 2 := by rw [hsq, mul_one]
        _ = ((-1) ^ (d - j) * (-1) ^ j) * (-1) ^ j := by ring
        _ = -(-1) ^ j := by rw [h3]; ring
    rw [h1]; ring
  linarith [h, h2]

lemma ev {R : Type} [CommRing R] (y : R) (d : ℕ) (hd : Odd d) :
    ∑ i ∈ Finset.range (d + 1), ((d.choose i * d.choose i : ℕ) : R) * y ^ (d - i) * (-y) ^ i = 0 := by
  have : ∀ i ∈ Finset.range (d + 1), ((d.choose i * d.choose i : ℕ) : R) * y ^ (d - i) * (-y) ^ i
      = y ^ d * ((((-1 : ℤ) ^ i * (d.choose i : ℤ) ^ 2 : ℤ)) : R) := by
    intro i hi
    have hid : i ≤ d := by simp at hi; omega
    rw [show y ^ d = y ^ (d - i) * y ^ i by rw [← pow_add, Nat.sub_add_cancel hid], neg_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ← Int.cast_sum, key d hd, Int.cast_zero, mul_zero]

end OMA.P487465

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by
  intro R _ y1 y2 d hd
  constructor
  · rw [show (X + C y2 : R[X]) = X - C (-y2) by rw [map_neg, sub_neg_eq_add], dvd_iff_isRoot]
    simp only [OMA.S_mo_487465.P, IsRoot, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simpa using OMA.P487465.ev y2 d hd
  · rw [show (X + C y1 : R[X]) = X - C (-y1) by rw [map_neg, sub_neg_eq_add], dvd_iff_isRoot]
    simp only [OMA.S_mo_487465.P, IsRoot, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    simpa using OMA.P487465.ev y1 d hd
