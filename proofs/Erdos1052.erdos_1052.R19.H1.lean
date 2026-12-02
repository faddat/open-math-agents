import OMAReductions.R_Erdos1052_erdos_1052_R19
import Mathlib

/-!
Step H1 of reduction Erdos1052.erdos_1052.R19: the dyadic valuation of `1 + p ^ e` for an odd prime `p`
is exactly one unless `p % 4 = 3` and `e` is odd, in which case it is at least two; the surplus
accounting over `Q₄` then follows by splitting each summand as `1 + (v - 1)`.
-/

namespace OMA.Erdos1052R19H1

lemma v2_eq_one {m : ℕ} (h : m % 4 = 2) : m.factorization 2 = 1 := by
  have hm : m ≠ 0 := by omega
  rw [Nat.factorization_def m Nat.prime_two]
  have h1 : 1 ≤ padicValNat 2 m := by
    rw [← padicValNat_dvd_iff_le hm]
    exact Nat.dvd_of_mod_eq_zero (by rw [pow_one]; omega)
  have h2 : ¬ 2 ≤ padicValNat 2 m := by
    rw [← padicValNat_dvd_iff_le hm]
    intro hd
    have := Nat.mod_eq_zero_of_dvd (show 4 ∣ m from hd)
    omega
  omega

lemma v2_ge_two {m : ℕ} (h : m % 4 = 0) (hm : m ≠ 0) : 2 ≤ m.factorization 2 := by
  rw [Nat.factorization_def m Nat.prime_two, ← padicValNat_dvd_iff_le hm]
  exact (show 4 ∣ m from Nat.dvd_of_mod_eq_zero h)

lemma pe_mod (p e : ℕ) (hp : p % 2 = 1) :
    (p ^ e % 4 = 1 ∧ (p % 4 = 1 ∨ Even e)) ∨ (p ^ e % 4 = 3 ∧ p % 4 = 3 ∧ Odd e) := by
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hsq : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    rcases h4 with h | h <;> rw [h]
  have hk : ∀ k : ℕ, (p ^ 2) ^ k % 4 = 1 := fun k => by
    rw [Nat.pow_mod, hsq, one_pow]
    norm_num
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    refine ⟨?_, Or.inr ⟨k, rfl⟩⟩
    rw [← two_mul, pow_mul]
    exact hk k
  · have he : p ^ (2 * k + 1) % 4 = p % 4 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, hk k, one_mul, Nat.mod_mod]
    rcases h4 with h | h
    · left
      exact ⟨by rw [he, h], Or.inl h⟩
    · right
      exact ⟨by rw [he, h], h, ⟨k, rfl⟩⟩

lemma partA : ∀ p e : ℕ, p.Prime → p ≠ 2 → 1 ≤ e →
    ((1 + p ^ e).factorization 2 = 1 ↔ (p % 4 = 1 ∨ Even e)) ∧
    (2 ≤ (1 + p ^ e).factorization 2 ↔ (p % 4 = 3 ∧ Odd e)) := by
  intro p e hp hp2 _
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rcases pe_mod p e hodd with ⟨hm, hc⟩ | ⟨hm, h3, ho⟩
  · have hv := v2_eq_one (m := 1 + p ^ e) (by omega)
    refine ⟨⟨fun _ => hc, fun _ => hv⟩, ⟨fun h => by omega, fun ⟨h3, ho⟩ => ?_⟩⟩
    rcases hc with h | h
    · omega
    · exact absurd ho (Nat.not_odd_iff_even.mpr h)
  · have hv := v2_ge_two (m := 1 + p ^ e) (by omega) (by omega)
    refine ⟨⟨fun h => by omega, fun hc => ?_⟩, ⟨fun _ => ⟨h3, ho⟩, fun _ => hv⟩⟩
    rcases hc with h | h
    · omega
    · exact absurd ho (Nat.not_odd_iff_even.mpr h)

end OMA.Erdos1052R19H1

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R19.H1 := by
  refine ⟨OMA.Erdos1052R19H1.partA, ?_⟩
  intro n hn hsum
  simp only []
  have hmem : ∀ p ∈ n.primeFactors.erase 2,
      p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hp' := Finset.mem_of_mem_erase hp
    have hpr := Nat.prime_of_mem_primeFactors hp'
    exact ⟨hpr, Finset.ne_of_mem_erase hp,
      hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp')⟩
  have key : ∀ p ∈ n.primeFactors.erase 2,
      (1 + p ^ n.factorization p).factorization 2 =
        1 + (if (p % 4 = 3 ∧ Odd (n.factorization p))
          then (1 + p ^ n.factorization p).factorization 2 - 1 else 0) := by
    intro p hp
    obtain ⟨hpr, hp2, he⟩ := hmem p hp
    obtain ⟨hA1, hA2⟩ := OMA.Erdos1052R19H1.partA p _ hpr hp2 he
    split_ifs with hq
    · have := hA2.mpr hq
      omega
    · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
      have : p % 4 = 1 ∨ Even (n.factorization p) := by
        by_cases h3 : p % 4 = 3
        · right
          exact Nat.not_odd_iff_even.mp (fun ho => hq ⟨h3, ho⟩)
        · left
          omega
      rw [hA1.mpr this]
  have hsum2 : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      (n.primeFactors.erase 2).card +
        ∑ p ∈ (n.primeFactors.erase 2).filter
          (fun p => p % 4 = 3 ∧ Odd (n.factorization p)),
          ((1 + p ^ n.factorization p).factorization 2 - 1) := by
    rw [Finset.sum_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl key
  have hQ : ((n.primeFactors.erase 2).filter
        (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      ∑ p ∈ (n.primeFactors.erase 2).filter
          (fun p => p % 4 = 3 ∧ Odd (n.factorization p)),
          ((1 + p ^ n.factorization p).factorization 2 - 1) := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpS, hq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hp2, he⟩ := hmem p hpS
    have := ((OMA.Erdos1052R19H1.partA p _ hpr hp2 he).2).mpr hq
    omega
  have htot := hsum.trans hsum2
  refine ⟨htot, by omega, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h, Finset.sum_empty] at htot
    omega
  · have h0 : ((n.primeFactors.erase 2).filter
        (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card = 0 := by omega
    exact Finset.card_eq_zero.mp h0
