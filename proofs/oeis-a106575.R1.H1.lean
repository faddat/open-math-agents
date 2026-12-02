import OMAReductions.R_oeis_a106575_R1
import Mathlib

/-!
# oeis-a106575.R1.H1: the finite range m ≤ 150

For every 1 ≤ m ≤ 150 a prime p < 100 has (2m)^2 - p prime, and a prime q < 100 has q + (2m)^2
prime: a Boolean search with a trial-division primality test proved equal to Nat.Prime, checked by
the kernel.
-/

namespace A106575F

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


def good (m : ℕ) : Bool :=
  (List.range 100).any (fun p => ptest p && ptest ((2 * m) ^ 2 - p) && decide (p < (2 * m) ^ 2)) &&
  (List.range 100).any (fun q => ptest q && ptest (q + (2 * m) ^ 2))

def allok : Bool := (List.range 151).all fun m => m == 0 || good m

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A106575F

theorem OMA.solution : OMA.R_oeis_a106575_R1.H1 := by
  intro m hm h0
  have h := A106575F.allok_true
  simp only [A106575F.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h m (by omega) with h | h
  · omega
  · simp only [A106575F.good, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨⟨p, -, ⟨hp, hq⟩, hlt⟩, ⟨q, -, hq', hp'⟩⟩ := h
    exact ⟨⟨p, (2 * m) ^ 2 - p, (A106575F.ptest_iff _).mp hp, (A106575F.ptest_iff _).mp hq,
      by omega⟩, ⟨q + (2 * m) ^ 2, q, (A106575F.ptest_iff _).mp hp', (A106575F.ptest_iff _).mp hq',
      rfl⟩⟩
