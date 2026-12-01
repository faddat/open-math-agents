import OMAReductions.R_oeis_a090688_R1
import Mathlib

/-!
# oeis-a090688.R1.H1: the finite range k ≤ 400

For every 1 ≤ k ≤ 400 that is not a square above 2, some 1 ≤ x < 63 makes k x^2 - 1 prime: a Boolean
search with a trial-division primality test proved equal to Nat.Prime, checked by the kernel.
-/

namespace A090688F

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

def wit (k : ℕ) : Bool := (List.range 63).any fun x => decide (1 ≤ x) && ptest (k * x ^ 2 - 1)

def allok : Bool := (List.range 401).all fun k =>
  k == 0 || (decide (2 < k) && Nat.sqrt k * Nat.sqrt k == k) || wit k

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A090688F

theorem OMA.solution : OMA.R_oeis_a090688_R1.H1 := by
  intro k hk hk1 hsq
  have h := A090688F.allok_true
  simp only [A090688F.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h k (by omega) with (h1 | ⟨h2, h3⟩) | h1
  · omega
  · exact absurd ⟨h2, ⟨Nat.sqrt k, h3.symm⟩⟩ hsq
  · simp only [A090688F.wit, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨x, -, hx1, hp⟩ := h1
    exact ⟨x, hx1, (A090688F.ptest_iff _).mp hp⟩
