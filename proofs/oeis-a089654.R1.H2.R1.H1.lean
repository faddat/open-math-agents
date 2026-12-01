import OMAReductions.R_oeis_a089654_R1_H2_R1
import Mathlib

/-!
# oeis-a089654.R1.H2.R1.H1: the finite range 19 ≤ n ≤ 2054

For each n in the range other than 22 and 37 with the stated residues, some row entry 2n + 1 - 2^k
with k < 12 is composite. A Boolean search with a trial-division primality test, run by the kernel.
-/

namespace A089654F

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

/-- Some row entry with exponent below 12 fails the primality test. -/
def bad (n : ℕ) : Bool :=
  (List.range 12).any fun k => decide (1 ≤ k) && decide (2 ^ k < 2 * n + 1) && !ptest (2 * n + 1 - 2 ^ k)

def cond (n : ℕ) : Bool :=
  decide ((2 * n + 1) % 15 = 0) &&
    (decide ((2 * n + 1) % 7 = 3) || decide ((2 * n + 1) % 7 = 5) || decide ((2 * n + 1) % 7 = 6))

def allok : Bool := (List.range 2055).all fun n =>
  decide (n < 19) || !cond n || n == 22 || n == 37 || bad n

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A089654F

open OMA.S_oeis_a089654 in
theorem OMA.solution : OMA.R_oeis_a089654_R1_H2_R1.H1 := by
  intro n h19 h2054 hrow h15 h7
  have h := A089654F.allok_true
  simp only [A089654F.allok, List.all_eq_true, List.mem_range] at h
  have hn := h n (by omega)
  have hc : A089654F.cond n = true := by
    simp only [A089654F.cond, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨h15, by omega⟩
  simp only [hc, Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hn
  rcases hn with ((h1 | h1) | h1) | h1
  · omega
  · exact Or.inl h1
  · exact Or.inr h1
  · simp only [A089654F.bad, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at h1
    obtain ⟨k, -, ⟨hk1, hk2⟩, hp⟩ := h1
    have := (A089654F.ptest_iff _).mpr (hrow k hk1 hk2)
    rw [hp] at this
    exact absurd this Bool.false_ne_true
