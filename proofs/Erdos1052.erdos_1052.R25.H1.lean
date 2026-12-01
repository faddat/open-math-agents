import OMAReductions.R_Erdos1052_erdos_1052_R25
import Mathlib
-- Step Erdos1052.erdos_1052.R25.H1 by faddat (claude-code, claude-opus-5-5)


open Finset

namespace O6e1052r25

theorem flow (n : ℕ) (hn : 0 < n)
    (hP : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :
    n.factorization r = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
  have e1 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization r =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
    rw [Nat.factorization_prod (fun p _ => by omega)]
    simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  rw [← e1, hP, Nat.factorization_mul (by norm_num) (by omega)]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm h2)]
  simp

theorem self_zero (n r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :
    (1 + r ^ n.factorization r).factorization r = 0 := by
  rcases Nat.eq_zero_or_pos (n.factorization r) with h | h
  · rw [h, pow_zero]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    rcases Nat.prime_two.eq_one_or_self_of_dvd r hd with h' | h'
    · exact hr.ne_one h'
    · exact h2 h'
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h1 : r ∣ r ^ n.factorization r := dvd_pow_self r (by omega)
    have : r ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
    exact hr.ne_one (Nat.dvd_one.mp this)

theorem flow' (n : ℕ) (hn : 0 < n)
    (hP : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :
    n.factorization r =
      ∑ p ∈ n.primeFactors.erase r, (1 + p ^ n.factorization p).factorization r := by
  rw [Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization r) _
    (self_zero n r hr h2)]
  exact flow n hn hP r hr h2

theorem mod_iff (x r : ℕ) (hr : 2 ≤ r) : x % r = r - 1 ↔ r ∣ 1 + x := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r)]
  have hs := Nat.mod_lt x (by omega : 0 < r)
  generalize x % r = s at hs ⊢
  constructor
  · rintro rfl
    rw [show 1 + (r - 1) = r by omega, Nat.mod_self]
  · intro h
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

end O6e1052r25

open O6e1052r25 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R25.H1 := by
  intro n hn hP
  refine ⟨fun r hr h2 => ⟨flow' n hn hP r hr h2, ?_, ?_⟩, ?_⟩
  · calc (n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p)).card
        = ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p), 1 :=
          Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p),
            (1 + p ^ n.factorization p).factorization r := by
          apply Finset.sum_le_sum
          intro p hp
          exact hr.factorization_pos_of_dvd (by positivity) (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = n.factorization r := (flow n hn hP r hr h2).symm
  · constructor
    · intro hnd p hp hmod
      apply hnd
      have hd : r ∣ 1 + p ^ n.factorization p := (mod_iff _ r hr.two_le).mp hmod
      have h1 : 0 < (1 + p ^ n.factorization p).factorization r :=
        hr.factorization_pos_of_dvd (by positivity) hd
      have h3 : (1 + p ^ n.factorization p).factorization r ≤ n.factorization r := by
        rw [flow n hn hP r hr h2]
        exact Finset.single_le_sum
          (f := fun p => (1 + p ^ n.factorization p).factorization r)
          (fun _ _ => Nat.zero_le _) hp
      exact Nat.dvd_of_factorization_pos (by omega)
    · intro hall hd
      have hpos : 0 < n.factorization r := hr.factorization_pos_of_dvd (by omega) hd
      rw [flow n hn hP r hr h2] at hpos
      obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      exact hall p hp ((mod_iff _ r hr.two_le).mpr (Nat.dvd_of_factorization_pos hp0))
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' := Finset.mem_erase.mp hr
    exact flow n hn hP r (Nat.prime_of_mem_primeFactors hr'.2) hr'.1
