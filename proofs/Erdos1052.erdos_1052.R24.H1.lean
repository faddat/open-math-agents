import OMAReductions.R_Erdos1052_erdos_1052_R24
import Mathlib

namespace OMAProofE1052R24

theorem mod3_pos (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) (h : q % 3 = 2 ∧ Odd e) :
    3 ∣ 1 + q ^ e := by
  obtain ⟨h2, m, rfl⟩ := h
  have : q ^ (2 * m + 1) % 3 = 2 := by
    rw [Nat.pow_mod, h2, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

theorem mod3_zero (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) (h : ¬ (q % 3 = 2 ∧ Odd e)) :
    ¬ 3 ∣ 1 + q ^ e := by
  have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hq3 with h0 | h1 | h2
  · have hq3' : q = 3 := by
      have h3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3).symm
    subst hq3'
    have : 3 ^ e % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    omega
  · have : q ^ e % 3 = 1 := by rw [Nat.pow_mod, h1]; simp
    omega
  · have hev : ¬ Odd e := fun ho => h ⟨h2, ho⟩
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨m, rfl⟩ := hev
    have : q ^ (m + m) % 3 = 1 := by
      rw [Nat.pow_mod, h2, ← two_mul, pow_mul]
      norm_num [Nat.pow_mod]
    omega

end OMAProofE1052R24

open OMAProofE1052R24 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R24.H1 := by
  have partA : ∀ q e : ℕ, q.Prime → 1 ≤ e →
      ((q % 3 = 2 ∧ Odd e) → 1 ≤ (1 + q ^ e).factorization 3) ∧
      (¬ (q % 3 = 2 ∧ Odd e) → (1 + q ^ e).factorization 3 = 0) := by
    intro q e hq he
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) (mod3_pos q e hq he h)
    · exact Nat.factorization_eq_zero_of_not_dvd (mod3_zero q e hq he h)
  refine ⟨partA, ?_⟩
  intro n hn hprod
  intro D₃
  have hfac : ∀ q ∈ n.primeFactors, 1 ≤ n.factorization q := fun q hq =>
    (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hq)
  have hv : n.factorization 3 =
      ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization 3 := by
    have h1 : (2 * n).factorization 3 = n.factorization 3 := by
      rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), zero_add]
    rw [← h1, ← hprod, Nat.factorization_prod (fun q _ => by positivity),
      Finsupp.finset_sum_apply]
  have hv2 : n.factorization 3 = ∑ q ∈ D₃, (1 + q ^ n.factorization q).factorization 3 := by
    rw [hv, ← Finset.sum_filter_add_sum_filter_not n.primeFactors
      (fun q => q % 3 = 2 ∧ Odd (n.factorization q))]
    have hz : ∑ q ∈ n.primeFactors.filter (fun q => ¬ (q % 3 = 2 ∧ Odd (n.factorization q))),
        (1 + q ^ n.factorization q).factorization 3 = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      rw [Finset.mem_filter] at hq
      exact (partA q _ (Nat.prime_of_mem_primeFactors hq.1) (hfac q hq.1)).2 hq.2
    rw [hz, add_zero]
  have hcard : D₃.card ≤ n.factorization 3 := by
    rw [hv2]
    have := Finset.card_nsmul_le_sum D₃ (fun q => (1 + q ^ n.factorization q).factorization 3) 1
      (fun q hq => by
        rw [Finset.mem_filter] at hq
        exact (partA q _ (Nat.prime_of_mem_primeFactors hq.1) (hfac q hq.1)).1 hq.2)
    simpa using this
  refine ⟨hv2, hcard, ?_⟩
  constructor
  · intro h3
    have h0 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
    rw [h0] at hcard
    exact Finset.card_eq_zero.mp (by omega)
  · intro hD h3
    have hpos := Nat.prime_three.factorization_pos_of_dvd hn.ne' h3
    rw [hv2, hD, Finset.sum_empty] at hpos
    omega
