import OMAReductions.R_oeis_a087811_R1
import Mathlib

namespace A087811W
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


def ok (n : ℕ) : Bool :=
  (List.range' (n * (n - 1) + 1) (n - 1)).any ptest &&
    (List.range' (n ^ 2 + 1) (n - 1)).any ptest

lemma all_ok : (List.range' 2 199).all ok = true := by decide +kernel

lemma ok_spec (n : ℕ) (h : ok n = true) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  rw [ok, Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at h
  obtain ⟨⟨p, hp, hpt⟩, ⟨q, hq, hqt⟩⟩ := h
  rw [List.mem_range'_1] at hp hq
  rcases n with _ | k
  · omega
  have e1 : (k + 1) * (k + 1 - 1) + 1 + (k + 1 - 1) = (k + 1) ^ 2 := by
    simp only [Nat.add_sub_cancel]; ring
  have e2 : (k + 1) ^ 2 + 1 + (k + 1 - 1) = (k + 1) * (k + 1 + 1) := by
    simp only [Nat.add_sub_cancel]; ring
  exact ⟨⟨p, (ptest_iff p).mp hpt, by omega, by omega⟩, ⟨q, (ptest_iff q).mp hqt, by omega, by omega⟩⟩

end A087811W

theorem OMA.solution : OMA.R_oeis_a087811_R1.H1 := by
  intro n hn h1
  apply A087811W.ok_spec
  have := A087811W.all_ok
  rw [List.all_eq_true] at this
  exact this n (by rw [List.mem_range'_1]; omega)
