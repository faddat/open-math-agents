import OMAReductions.R_oeis_a318202_R1
import Mathlib

/-!
# oeis-a318202.R1.H1: every prime 11 ≤ p ≤ 400 is a sum of three twin primes

A Boolean search over pairs of twin primes below p, with a trial-division primality test proved equal
to Nat.Prime, checked by the kernel.
-/

namespace A318202F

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

def tw (q : ℕ) : Bool := ptest q && (ptest (q + 2) || ptest (q - 2))

lemma tw_sound (q : ℕ) (h : tw q = true) : OMA.S_oeis_a318202.Twin q := by
  simp only [tw, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2 | h2⟩ := h
  · exact ⟨(ptest_iff _).mp h1, Or.inl ((ptest_iff _).mp h2)⟩
  · exact ⟨(ptest_iff _).mp h1, Or.inr ((ptest_iff _).mp h2)⟩

def chk (p : ℕ) : Bool :=
  (List.range (p + 1)).any fun a => tw a && (List.range (p + 1)).any fun b =>
    tw b && decide (a + b ≤ p) && tw (p - a - b)

def allok : Bool := (List.range 401).all fun p => !ptest p || decide (p < 11) || chk p

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A318202F

theorem OMA.solution : OMA.R_oeis_a318202_R1.H1 := by
  intro p hp hpr h11
  have h := A318202F.allok_true
  simp only [A318202F.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h p (by omega) with (h1 | h1) | h1
  · rw [(A318202F.ptest_iff p).mpr hpr] at h1
    exact absurd h1 (by decide)
  · omega
  · simp only [A318202F.chk, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨a, -, ha, b, -, ⟨⟨hb, hab⟩, hc⟩⟩ := h1
    exact ⟨a, b, p - a - b, A318202F.tw_sound a ha, A318202F.tw_sound b hb,
      A318202F.tw_sound _ hc, by omega⟩
