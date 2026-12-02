import OMAReductions.R_oeis_a350577_R1
import Mathlib

namespace A350577W
open Finset

lemma pop_double (m : ℕ) : (Nat.digits 2 (2 * m)).count 1 = (Nat.digits 2 m).count 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * m)]
    rw [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]
    simp

lemma pop_double_add_one (m : ℕ) :
    (Nat.digits 2 (2 * m + 1)).count 1 = (Nat.digits 2 m).count 1 + 1 := by
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * m + 1)]
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
  simp

lemma sum_split (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ range (2 * N), f m = ∑ m ∈ range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma W (n : ℕ) :
    ∑ m ∈ range (2 ^ n), ((1 : ℝ) / 2) ^ ((Nat.digits 2 m).count 1) = ((3 : ℝ) / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_comm (2 ^ n) 2, sum_split]
    simp only [pop_double, pop_double_add_one]
    have : ∀ m ∈ range (2 ^ n), ((1 : ℝ) / 2) ^ ((Nat.digits 2 m).count 1) +
        ((1 : ℝ) / 2) ^ ((Nat.digits 2 m).count 1 + 1) =
        ((3 : ℝ) / 2) * ((1 : ℝ) / 2) ^ ((Nat.digits 2 m).count 1) := by
      intro m _; rw [pow_succ]; ring
    rw [sum_congr rfl this, ← mul_sum, ih, pow_succ]
    ring

end A350577W

theorem OMA.solution : OMA.R_oeis_a350577_R1.H2 := by
  intro s
  set A := (Finset.range (2 ^ (3 * s))).filter (fun m : ℕ => (Nat.digits 2 m).count 1 < s) with hAdef
  have hA : ∀ m ∈ A, 2 * ((1 : ℝ) / 2) ^ s ≤ ((1 : ℝ) / 2) ^ ((Nat.digits 2 m).count 1) := by
    intro m hm
    have hlt := (Finset.mem_filter.mp hm).2
    have : ((1 : ℝ) / 2) ^ s ≤ ((1 : ℝ) / 2) ^ ((Nat.digits 2 m).count 1 + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at this
    linarith
  have h1 := Finset.card_nsmul_le_sum A _ _ hA
  rw [nsmul_eq_mul] at h1
  have h2 : ∑ m ∈ A, ((1 : ℝ) / 2) ^ ((Nat.digits 2 m).count 1) ≤
      ∑ m ∈ Finset.range (2 ^ (3 * s)), ((1 : ℝ) / 2) ^ ((Nat.digits 2 m).count 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  rw [A350577W.W] at h2
  have h3 : (A.card : ℝ) * (2 * ((1 : ℝ) / 2) ^ s) * 8 ^ s ≤ ((3 : ℝ) / 2) ^ (3 * s) * 8 ^ s :=
    mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  have e1 : ((1 : ℝ) / 2) ^ s * 8 ^ s = 4 ^ s := by rw [← mul_pow]; norm_num
  have e2 : ((3 : ℝ) / 2) ^ (3 * s) * 8 ^ s = 27 ^ s := by
    rw [pow_mul, ← mul_pow]; norm_num
  have key : (4 : ℝ) ^ s * A.card ≤ 27 ^ s := by
    have : (A.card : ℝ) * (2 * ((1 : ℝ) / 2) ^ s) * 8 ^ s = 2 * ((4 : ℝ) ^ s * A.card) := by
      rw [← e1]; ring
    rw [this, e2] at h3
    have : 0 ≤ (4 : ℝ) ^ s * A.card := by positivity
    linarith
  exact_mod_cast key
