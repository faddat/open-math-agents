import OMAReductions.R_oeis_a210394_R1
import Mathlib

open OMA.S_oeis_a210394

namespace OMA.P_oeis_a210394_R1_H2

lemma bert (k : ℕ) : Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  obtain ⟨q, hq, h1, h2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) (Nat.prime_nth_prime k).ne_zero
  by_contra hc
  push Not at hc
  have := Nat.le_nth_of_lt_nth_succ (by omega : q < Nat.nth Nat.Prime (k + 1)) hq
  omega

lemma S_succ (k : ℕ) : S (k + 1) = S k + Nat.nth Nat.Prime k := by
  simp [S, Finset.sum_range_succ]

lemma p_le_S (k : ℕ) (hk : 2 ≤ k) : Nat.nth Nat.Prime k ≤ S k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ k hk ih =>
    rw [S_succ]
    have := bert k
    omega

lemma S_ge (k : ℕ) (hk : 3 ≤ k) : 10 ≤ S k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ k hk ih =>
    rw [S_succ]
    omega

lemma dvd_fact (a b N : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ N) : a * b ∣ N.factorial := by
  have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial ha (by omega)
  have h3 : a * b ∣ b.factorial := by
    rw [← Nat.mul_factorial_pred (by omega : b ≠ 0), mul_comm a b]
    exact Nat.mul_dvd_mul_left b h1
  exact h3.trans (Nat.factorial_dvd_factorial hb)

end OMA.P_oeis_a210394_R1_H2

open OMA.P_oeis_a210394_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a210394_R1.H2 := by
  intro n m hn h1 h2 hm
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 ⊢
  rw [S_succ] at h2
  have hp := p_le_S K (by omega)
  have hS := S_ge K (by omega)
  have hm0 : 0 < m := by omega
  have hm1 : m ≠ 1 := by omega
  set a := m.minFac with ha_def
  have hapr : a.Prime := Nat.minFac_prime hm1
  have ha2 : 2 ≤ a := hapr.two_le
  have hsq : a ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hm
  have hdvd : a ∣ m := Nat.minFac_dvd m
  obtain ⟨b, hb⟩ := hdvd
  have hab : a ≤ b := by
    by_contra hc
    push Not at hc
    have : a * b < a * a := Nat.mul_lt_mul_of_pos_left hc (by omega)
    nlinarith
  rcases Nat.lt_or_eq_of_le hab with hlt | heq
  · have hbS : b ≤ S K := by nlinarith
    rw [hb]
    exact dvd_fact a b _ (by omega) hlt hbS
  · subst heq
    have h2a : 2 * a ≤ S K := by nlinarith
    rw [hb]
    have := dvd_fact a (2 * a) (S K) (by omega) (by omega) h2a
    exact (Nat.mul_dvd_mul_left a (Dvd.intro_left 2 rfl)).trans this
