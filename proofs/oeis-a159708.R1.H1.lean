import OMAReductions.R_oeis_a159708_R1
import Mathlib

namespace A159708W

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


open OMA.S_oeis_a159708

def sexyB (x : ℕ) : Bool :=
  (ptest x && ptest (x + 6) && (List.range 5).all (fun i => !ptest (x + 1 + i))) ||
  (decide (6 ≤ x) && ptest (x - 6) && ptest x && (List.range 5).all (fun i => !ptest (x - 5 + i)))

def betweenB (p q : ℕ) : Bool := (List.range (q - p - 1)).any (fun i => ptest (p + 1 + i))

def condP (n p : ℕ) : Bool :=
  decide (p < 2 * n - p) && ptest p && ptest (2 * n - p) && sexyB p && sexyB (2 * n - p) &&
    betweenB p (2 * n - p)

def search (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, p => condP n p || search n f (p + 1)

lemma search_sound (n : ℕ) : ∀ f p, search n f p = true → ∃ q, condP n q = true := by
  intro f
  induction f with
  | zero => intro p h; simp [search] at h
  | succ f ih =>
    intro p h
    simp only [search, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, h⟩
    · exact ih _ h

lemma all_ok : (List.range 207).all (fun i => search (4094 + i) 4300 0) = true := by decide +kernel

lemma cons_of (a : ℕ) (ha : ptest a = true) (hb : ptest (a + 6) = true)
    (hm : (List.range 5).all (fun i => !ptest (a + 1 + i)) = true) :
    IsConsecutiveSexyPair a (a + 6) := by
  refine ⟨⟨(ptest_iff _).mp ha, (ptest_iff _).mp hb, by omega, ?_⟩, rfl⟩
  intro z hz haz
  by_contra hlt
  push_neg at hlt
  have hi : z - (a + 1) < 5 := by omega
  have := List.all_eq_true.mp hm (z - (a + 1)) (List.mem_range.mpr hi)
  rw [show a + 1 + (z - (a + 1)) = z by omega, (ptest_iff z).mpr hz] at this
  simp at this

lemma sexy_sound (x : ℕ) (h : sexyB x = true) : HasConsecutiveSexyNeighbor x := by
  simp only [sexyB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩⟩ | ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩
  · exact ⟨x, x + 6, cons_of x h1 h2 h3, Or.inl rfl⟩
  · have e : x - 6 + 6 = x := by omega
    refine ⟨x - 6, x, ?_, Or.inr rfl⟩
    have := cons_of (x - 6) h1 (by rw [e]; exact h2)
      (by rw [show x - 6 + 1 = x - 5 by omega]; exact h3)
    rw [e] at this
    exact this

lemma between_sound (p q : ℕ) (h : betweenB p q = true) : ¬ ConsecutivePrimes p q := by
  rintro ⟨-, -, -, hc⟩
  obtain ⟨i, hi, hp⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hi
  have := hc (p + 1 + i) ((ptest_iff _).mp hp) (by omega)
  omega

end A159708W

open A159708W OMA.S_oeis_a159708 in
theorem OMA.solution : OMA.R_oeis_a159708_R1.H1 := by
  intro n hn1 hn2
  have h := List.all_eq_true.mp all_ok (n - 4094) (List.mem_range.mpr (by omega))
  rw [show 4094 + (n - 4094) = n by omega] at h
  obtain ⟨p, hb⟩ := search_sound n _ _ h
  simp only [condP, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hb
  refine ⟨p, 2 * n - p, (ptest_iff _).mp h1, (ptest_iff _).mp h2, h0, by omega,
    between_sound _ _ h5, sexy_sound _ h3, sexy_sound _ h4⟩
