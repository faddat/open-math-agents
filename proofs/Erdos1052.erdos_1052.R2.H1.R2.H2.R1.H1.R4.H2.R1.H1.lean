import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H2.R1.H1
-- Proof: for a counted q, Fermat gives p | 1 + q^(v_q n), so p^(count) divides the unitary divisor product,
-- which equals 2n (sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod from reduction Erdos1052.erdos_1052.R2);
-- since p is odd, p^(count) divides n.

namespace OMA.Step_Erdos1052_R2_R4_R1_H1

theorem dvdIffZ (p a : ℕ) [NeZero p] : p ∣ a ↔ (a : ZMod p) = 0 := by
  first
    | exact (ZMod.natCast_eq_zero_iff_dvd a p).symm
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd a p).symm
    | exact (ZMod.natCast_eq_zero_iff a p).symm

theorem countLe (n p : ℕ) (hn : n ≠ 0)
    (hbal : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n) (hp : p.Prime) (hp2 : p ≠ 2) :
    (n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤
      n.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  set S := n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1))) with hS
  have hq : ∀ q ∈ S, p ∣ 1 + q ^ n.factorization q := by
    intro q hqS
    obtain ⟨hqn, hqp, hd⟩ := Finset.mem_filter.1 hqS
    have hqprime := Nat.prime_of_mem_primeFactors hqn
    have hq0 : (q : ZMod p) ≠ 0 := by
      rw [Ne, ← dvdIffZ]
      intro h
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hqprime).1 h).symm
    rw [dvdIffZ] at hd ⊢
    push_cast at hd ⊢
    rw [← Nat.div_add_mod (n.factorization q) (p - 1), pow_add, pow_mul,
      ZMod.pow_card_sub_one_eq_one hq0, one_pow, one_mul]
    exact hd
  have hdvd : p ^ S.card ∣ ∏ q ∈ S, (1 + q ^ n.factorization q) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hq
  have h2 : ∏ q ∈ S, (1 + q ^ n.factorization q) ∣ 2 * n := by
    rw [← hbal]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hcop : Nat.Coprime (p ^ S.card) 2 :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  have h3 : p ^ S.card ∣ n := hcop.dvd_of_dvd_mul_left (hdvd.trans h2)
  exact (hp.pow_dvd_iff_le_factorization hn).1 h3

end OMA.Step_Erdos1052_R2_R4_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1.H1 := by
  intro n p hn hp hp2
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact OMA.Step_Erdos1052_R2_R4_R1_H1.countLe n p hpos.ne'
    ((OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hsum) hp hp2
