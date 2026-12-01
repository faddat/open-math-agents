import OMAReductions.R_oeis_a156642_R1
import Mathlib

-- Step oeis-a156642.R1.H1: 4n + 2 is a sum of two primes that are 3 mod 4, for 1 <= n <= 300.
-- Proof: an explicit table of p indexed by n, with q = 4n + 2 - p, checked by the kernel.

namespace OMA.Step_oeis_a156642_R1_H1

def wl : List ℕ := [0, 3, 3, 3, 7, 3, 3, 7, 3, 7, 11, 3, 3, 7, 11, 3, 7, 3, 3, 7, 3, 3, 7, 11, 19, 19, 3, 3, 7, 11, 19, 19, 3, 3, 7, 3, 7, 11, 3, 7, 11, 3, 3, 7, 11, 3, 7, 11, 3, 7, 3, 7, 11, 3, 7, 11, 3, 3, 7, 11, 3, 7, 11, 3, 7, 11, 3, 7, 3, 7, 11, 3, 7, 11, 47, 19, 23, 3, 3, 7, 11, 19, 19, 3, 7, 11, 83, 3, 7, 11, 3, 7, 3, 7, 11, 3, 3, 7, 11, 19, 19, 23, 31, 31, 59, 3, 7, 11, 3, 7, 3, 3, 7, 11, 19, 19, 3, 3, 7, 11, 3, 7, 3, 3, 7, 3, 3, 7, 11, 19, 19, 3, 7, 11, 47, 19, 23, 3, 7, 11, 59, 3, 7, 3, 7, 11, 23, 3, 7, 11, 3, 7, 3, 7, 11, 3, 7, 11, 3, 7, 11, 3, 3, 7, 11, 3, 7, 11, 31, 19, 23, 3, 7, 3, 7, 11, 23, 19, 23, 59, 3, 7, 3, 7, 11, 3, 3, 7, 3, 7, 11, 23, 19, 23, 59, 31, 43, 3, 7, 11, 59, 19, 23, 3, 7, 11, 3, 3, 7, 11, 3, 7, 11, 31, 19, 3, 3, 7, 11, 19, 19, 3, 3, 7, 11, 19, 19, 3, 3, 7, 3, 7, 11, 23, 19, 23, 59, 3, 7, 11, 43, 19, 3, 3, 7, 11, 3, 7, 3, 7, 11, 23, 19, 23, 47, 3, 7, 11, 3, 7, 3, 7, 11, 3, 7, 11, 3, 7, 11, 47, 19, 23, 3, 3, 7, 11, 3, 7, 11, 31, 19, 3, 7, 11, 47, 19, 23, 47, 3, 7, 11, 3, 7, 3, 7, 11, 23, 3, 7, 11, 31]

def ok (n : ℕ) : Bool :=
  let p := wl.getD n 0
  Nat.Prime p && Nat.Prime (4 * n + 2 - p) && p % 4 == 3 && (4 * n + 2 - p) % 4 == 3 && decide (p ≤ 4 * n + 2)

theorem chk : ∀ n < 301, 1 ≤ n → ok n = true := by decide +kernel

end OMA.Step_oeis_a156642_R1_H1

theorem OMA.solution : OMA.R_oeis_a156642_R1.H1 := by
  intro n hn h1
  have h := OMA.Step_oeis_a156642_R1_H1.chk n (by omega) h1
  simp only [OMA.Step_oeis_a156642_R1_H1.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, hp4⟩, hq4⟩, hle⟩ := h
  exact ⟨_, _, hp, hq, hp4, hq4, by omega⟩
