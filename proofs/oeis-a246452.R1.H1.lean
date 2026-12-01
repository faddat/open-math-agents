import OMAReductions.R_oeis_a246452_R1
import Mathlib

namespace A246452W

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


def ok (m : ℕ) : Bool :=
  !(ptest (m ^ 2 + 1)) || decide (m ≤ 1) ||
    (List.range (m + 1)).any (fun a => decide (a ≤ m - a) && ptest (a ^ 2 + 1) && ptest ((m - a) ^ 2 + 1))

lemma all_ok : ∀ m < 401, ok m = true := by decide +kernel

end A246452W

open OMA.S_oeis_a246452 A246452W in
theorem OMA.solution : OMA.R_oeis_a246452_R1.H1 := by
  intro m hm hA h1
  have hp : ptest (m ^ 2 + 1) = true := (ptest_iff _).mpr hA
  have h := all_ok m (by omega)
  simp only [ok, hp, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
  rcases h with h | ⟨a, ha, ⟨hle, hpa⟩, hpb⟩
  · omega
  · exact ⟨a, m - a, (ptest_iff _).mp hpa, (ptest_iff _).mp hpb, hle, by omega⟩
