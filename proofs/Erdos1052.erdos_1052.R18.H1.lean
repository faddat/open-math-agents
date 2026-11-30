import OMAReductions.R_Erdos1052_erdos_1052_R18
import Mathlib

namespace OMAH1052R18

lemma mod3 (p e : ℕ) (hp : p.Prime) (h3 : p ≠ 3) (he : 1 ≤ e) :
    (3 ∣ 1 + p ^ e ↔ p % 3 = 2 ∧ Odd e) := by
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3p
    exact h3 this.symm
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have hlt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hne : ¬ Odd (m + m) := by rw [Nat.not_odd_iff_even]; exact ⟨m, rfl⟩
    simp only [hne, and_false, iff_false]
    interval_cases h : p % 3
    · exact absurd rfl hp3
    · simp
    · rw [← two_mul, pow_mul]; norm_num [Nat.pow_mod]
  · have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp only [ho, and_true]
    interval_cases h : p % 3
    · exact absurd rfl hp3
    · simp
    · rw [pow_succ, pow_mul]; norm_num [Nat.mul_mod, Nat.pow_mod]

end OMAH1052R18

open OMAH1052R18 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R18.H1 := by
  refine ⟨fun p e hp h3 he => mod3 p e hp h3 he, ?_⟩
  intro n hn hprod
  intro D₃
  have hn0 : n ≠ 0 := hn.ne'
  set g : ℕ → ℕ := fun p => (1 + p ^ n.factorization p).factorization 3 with hg
  -- the 3-adic balance over all prime factors
  have hsum : n.factorization 3 = ∑ p ∈ n.primeFactors, g p := by
    have h2n : (2 * n).factorization 3 = n.factorization 3 := by
      rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply]
      have : (2 : ℕ).factorization 3 = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two]; simp
      rw [this, zero_add]
    rw [← h2n, ← hprod, Nat.factorization_prod (fun p _ => by positivity),
      Finsupp.finset_sum_apply]
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization]))
  have hD : D₃ ⊆ n.primeFactors := fun p hp =>
    Finset.mem_of_mem_erase (Finset.mem_filter.1 hp).1
  have hzero : ∀ p ∈ n.primeFactors, p ∉ D₃ → g p = 0 := by
    intro p hp hpD
    simp only [hg]
    rw [Nat.factorization_eq_zero_iff]
    right; left
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h3 : p = 3
    · subst h3
      intro hd
      have h1 : 3 ∣ 3 ^ n.factorization 3 := dvd_pow_self 3 (by have := hpos 3 hp; omega)
      have : 3 ∣ 1 := (Nat.dvd_add_right h1).1 (by rwa [add_comm] at hd)
      omega
    · intro hd
      apply hpD
      refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨h3, hp⟩, ?_⟩
      exact (mod3 p _ hpp h3 (hpos p hp)).1 hd
  have hone : ∀ p ∈ D₃, 1 ≤ g p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, hp'⟩ := Finset.mem_erase.1 hp1
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hd : 3 ∣ 1 + p ^ n.factorization p := (mod3 p _ hpp h3 (hpos p hp')).2 hp2
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity) hd
  have hbal : n.factorization 3 = ∑ p ∈ D₃, g p := by
    rw [hsum]
    exact (Finset.sum_subset hD (fun p hp hpD => hzero p hp hpD)).symm
  have hcard : D₃.card ≤ ∑ p ∈ D₃, g p := by
    have := Finset.card_nsmul_le_sum D₃ g 1 hone
    simpa using this
  refine ⟨hbal, hbal ▸ hcard, ?_, ?_⟩
  · have h3iff : ¬ 3 ∣ n ↔ n.factorization 3 = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      constructor
      · intro h; exact Or.inr (Or.inl h)
      · rintro (h | h | h)
        · exact absurd Nat.prime_three h
        · exact h
        · exact absurd h hn0
    rw [h3iff, hbal, Finset.sum_eq_zero_iff]
    constructor
    · intro h
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have := hone p hp
      rw [h p hp] at this
      omega
    · intro h p hp
      rw [h] at hp
      simp at hp
  · rw [hbal]
    constructor
    · intro h1
      have hc1 : D₃.card ≤ 1 := h1 ▸ hcard
      have hne : D₃.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro he
        rw [he, Finset.sum_empty] at h1
        omega
      have hc : D₃.card = 1 := le_antisymm hc1 (Finset.card_pos.2 hne)
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.1 hc
      refine ⟨p₀, hp₀, ?_⟩
      rw [hp₀, Finset.sum_singleton] at h1
      exact h1
    · rintro ⟨p₀, hp₀, h⟩
      rw [hp₀, Finset.sum_singleton]
      exact h
