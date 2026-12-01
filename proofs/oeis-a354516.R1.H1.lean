import OMAReductions.R_oeis_a354516_R1
import Mathlib

/-! For `k > 0`, a solution `m` of `m - gpf m = k` is `k + p` with `p = gpf m` a prime factor of `k`
and `gpf (k + p) = p`; conversely such `p` give the solution `k + p`. For `k = 0` every prime is a
solution. -/

namespace A354516H1

open OMA.S_oeis_a354516

theorem gpf_mem {m : ℕ} (hm : 2 ≤ m) : gpf m ∈ m.primeFactors := by
  obtain ⟨i, hi, he⟩ :=
    Finset.exists_mem_eq_sup m.primeFactors
      (Nat.nonempty_primeFactors.mpr (by omega : 1 < m)) (id : ℕ → ℕ)
  unfold gpf
  rw [he]
  exact hi

theorem gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  unfold gpf
  rw [hp.primeFactors]
  simp

end A354516H1

open OMA.S_oeis_a354516 in
theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  split_ifs with hk
  · subst hk
    unfold numSol
    rw [Set.encard_eq_top_iff]
    refine Set.Infinite.mono ?_ Nat.infinite_setOf_prime
    intro p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    exact ⟨hp.two_le, by rw [A354516H1.gpf_prime hp]; simp⟩
  · unfold numSol
    have hset : {m : ℕ | 2 ≤ m ∧ m - gpf m = k} =
        (fun p => k + p) '' {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p} := by
      ext m
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨hm, he⟩
        have hmem := A354516H1.gpf_mem hm
        rw [Nat.mem_primeFactors] at hmem
        obtain ⟨hp, hdvd, -⟩ := hmem
        have hle : gpf m ≤ m := Nat.le_of_dvd (by omega) hdvd
        have hmk : m = k + gpf m := by omega
        refine ⟨gpf m, ⟨hp, ?_, ?_⟩, hmk.symm⟩
        · have h2 : gpf m ∣ k + gpf m := by rw [← hmk]; exact hdvd
          exact (Nat.dvd_add_left (dvd_refl _)).mp h2
        · rw [← hmk]
      · rintro ⟨p, ⟨hp, hpk, hg⟩, rfl⟩
        refine ⟨by have := hp.two_le; omega, ?_⟩
        rw [hg]
        omega
    rw [hset, Set.InjOn.encard_image]
    intro a _ b _ h
    simpa using h
