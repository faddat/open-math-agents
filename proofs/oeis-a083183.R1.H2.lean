import OMAReductions.R_oeis_a083183_R1
import Mathlib

/-! Finite half: each prime `p ≤ 41` is the digit sum of the listed palindromic prime with digits
in 2, 3, 5, 7 (2, 3, 5, 7, 353, 373, 33533, 757, 35753, 75557, 77377, 3773773, 377232773). -/

namespace A083183R1H2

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



theorem c (q p : ℕ) (L : List ℕ) (hL : Nat.digits 10 q = L) (hq : q.Prime) (hpal : L.reverse = L)
    (hd : ∀ d ∈ L, d ∈ ({2, 3, 5, 7} : Finset ℕ)) (hs : L.sum = p) :
    q.Prime ∧ (Nat.digits 10 q).Palindrome ∧
      (∀ d ∈ Nat.digits 10 q, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 q).sum = p := by
  subst hL
  exact ⟨hq, List.Palindrome.iff_reverse_eq.mpr hpal, hd, hs⟩

theorem d2 : Nat.digits 10 2 = [2] := by norm_num

theorem p2 : Nat.Prime 2 := by norm_num

theorem w2 : Nat.Prime 2 ∧ (Nat.digits 10 2).Palindrome ∧
    (∀ d ∈ Nat.digits 10 2, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 2).sum = 2 :=
  c 2 2 [2] d2 p2 rfl (by decide) rfl

theorem d3 : Nat.digits 10 3 = [3] := by norm_num

theorem p3 : Nat.Prime 3 := by norm_num

theorem w3 : Nat.Prime 3 ∧ (Nat.digits 10 3).Palindrome ∧
    (∀ d ∈ Nat.digits 10 3, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 3).sum = 3 :=
  c 3 3 [3] d3 p3 rfl (by decide) rfl

theorem d5 : Nat.digits 10 5 = [5] := by norm_num

theorem p5 : Nat.Prime 5 := by norm_num

theorem w5 : Nat.Prime 5 ∧ (Nat.digits 10 5).Palindrome ∧
    (∀ d ∈ Nat.digits 10 5, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 5).sum = 5 :=
  c 5 5 [5] d5 p5 rfl (by decide) rfl

theorem d7 : Nat.digits 10 7 = [7] := by norm_num

theorem p7 : Nat.Prime 7 := by norm_num

theorem w7 : Nat.Prime 7 ∧ (Nat.digits 10 7).Palindrome ∧
    (∀ d ∈ Nat.digits 10 7, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 7).sum = 7 :=
  c 7 7 [7] d7 p7 rfl (by decide) rfl

theorem d353 : Nat.digits 10 353 = [3, 5, 3] := by norm_num

theorem p353 : Nat.Prime 353 := by norm_num

theorem w353 : Nat.Prime 353 ∧ (Nat.digits 10 353).Palindrome ∧
    (∀ d ∈ Nat.digits 10 353, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 353).sum = 11 :=
  c 353 11 [3, 5, 3] d353 p353 rfl (by decide) rfl

theorem d373 : Nat.digits 10 373 = [3, 7, 3] := by norm_num

theorem p373 : Nat.Prime 373 := by norm_num

theorem w373 : Nat.Prime 373 ∧ (Nat.digits 10 373).Palindrome ∧
    (∀ d ∈ Nat.digits 10 373, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 373).sum = 13 :=
  c 373 13 [3, 7, 3] d373 p373 rfl (by decide) rfl

theorem d33533 : Nat.digits 10 33533 = [3, 3, 5, 3, 3] := by norm_num

theorem p33533 : Nat.Prime 33533 := by norm_num

theorem w33533 : Nat.Prime 33533 ∧ (Nat.digits 10 33533).Palindrome ∧
    (∀ d ∈ Nat.digits 10 33533, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 33533).sum = 17 :=
  c 33533 17 [3, 3, 5, 3, 3] d33533 p33533 rfl (by decide) rfl

theorem d757 : Nat.digits 10 757 = [7, 5, 7] := by norm_num

theorem p757 : Nat.Prime 757 := by norm_num

theorem w757 : Nat.Prime 757 ∧ (Nat.digits 10 757).Palindrome ∧
    (∀ d ∈ Nat.digits 10 757, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 757).sum = 19 :=
  c 757 19 [7, 5, 7] d757 p757 rfl (by decide) rfl

theorem d35753 : Nat.digits 10 35753 = [3, 5, 7, 5, 3] := by norm_num

theorem p35753 : Nat.Prime 35753 := by norm_num

theorem w35753 : Nat.Prime 35753 ∧ (Nat.digits 10 35753).Palindrome ∧
    (∀ d ∈ Nat.digits 10 35753, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 35753).sum = 23 :=
  c 35753 23 [3, 5, 7, 5, 3] d35753 p35753 rfl (by decide) rfl

theorem d75557 : Nat.digits 10 75557 = [7, 5, 5, 5, 7] := by norm_num

theorem p75557 : Nat.Prime 75557 := by norm_num

theorem w75557 : Nat.Prime 75557 ∧ (Nat.digits 10 75557).Palindrome ∧
    (∀ d ∈ Nat.digits 10 75557, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 75557).sum = 29 :=
  c 75557 29 [7, 5, 5, 5, 7] d75557 p75557 rfl (by decide) rfl

theorem d77377 : Nat.digits 10 77377 = [7, 7, 3, 7, 7] := by norm_num

theorem p77377 : Nat.Prime 77377 := by norm_num

theorem w77377 : Nat.Prime 77377 ∧ (Nat.digits 10 77377).Palindrome ∧
    (∀ d ∈ Nat.digits 10 77377, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 77377).sum = 31 :=
  c 77377 31 [7, 7, 3, 7, 7] d77377 p77377 rfl (by decide) rfl

theorem d3773773 : Nat.digits 10 3773773 = [3, 7, 7, 3, 7, 7, 3] := by norm_num

theorem p3773773 : Nat.Prime 3773773 := by norm_num

theorem w3773773 : Nat.Prime 3773773 ∧ (Nat.digits 10 3773773).Palindrome ∧
    (∀ d ∈ Nat.digits 10 3773773, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 3773773).sum = 37 :=
  c 3773773 37 [3, 7, 7, 3, 7, 7, 3] d3773773 p3773773 rfl (by decide) rfl

theorem d377232773 : Nat.digits 10 377232773 = [3, 7, 7, 2, 3, 2, 7, 7, 3] := by norm_num

theorem p377232773 : Nat.Prime 377232773 := (ptest_iff _).mp (by decide +kernel)

theorem w377232773 : Nat.Prime 377232773 ∧ (Nat.digits 10 377232773).Palindrome ∧
    (∀ d ∈ Nat.digits 10 377232773, d ∈ ({2, 3, 5, 7} : Finset ℕ)) ∧ (Nat.digits 10 377232773).sum = 41 :=
  c 377232773 41 [3, 7, 7, 2, 3, 2, 7, 7, 3] d377232773 p377232773 rfl (by decide) rfl

end A083183R1H2

open A083183R1H2 in
theorem OMA.solution : OMA.R_oeis_a083183_R1.H2 := by
  intro p hp hp41
  interval_cases p <;> first
    | (exfalso; norm_num at hp; done)
    | exact ⟨2, by simp, w2⟩
    | exact ⟨3, by simp, w3⟩
    | exact ⟨5, by simp, w5⟩
    | exact ⟨7, by simp, w7⟩
    | exact ⟨353, by simp, w353⟩
    | exact ⟨373, by simp, w373⟩
    | exact ⟨33533, by simp, w33533⟩
    | exact ⟨757, by simp, w757⟩
    | exact ⟨35753, by simp, w35753⟩
    | exact ⟨75557, by simp, w75557⟩
    | exact ⟨77377, by simp, w77377⟩
    | exact ⟨3773773, by simp, w3773773⟩
    | exact ⟨377232773, by simp, w377232773⟩
