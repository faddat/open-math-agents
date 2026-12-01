import OMAReductions.R_oeis_a193072_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a193072_R2.H1 := by
  intro N hN
  obtain ⟨_, hq, h1, hnp⟩ := hN
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge 1 N with h | h
    · exact h
    · interval_cases N <;> simp at h1
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hp' : p.Prime := hp.nat_prime
    rw [← pow_mul, ArithmeticFunction.sigma_one_apply_prime_pow hp'] at hq hnp
    have hcop : Nat.Coprime (∑ i ∈ Finset.range (k * 2 + 1), p ^ i) (p ^ (k * 2)) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp'.coprime_iff_not_dvd]
      intro hd
      rw [Finset.sum_range_succ'] at hd
      have hs : p ∣ ∑ i ∈ Finset.range (k * 2), p ^ (i + 1) :=
        Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
      have : p ∣ p ^ 0 := (Nat.dvd_add_right hs).mp hd
      rw [pow_zero] at this
      exact hp'.one_lt.ne' (Nat.dvd_one.mp this)
    rw [Nat.Coprime.gcd_eq_one hcop, Nat.div_one] at hq
    exact hnp hq
