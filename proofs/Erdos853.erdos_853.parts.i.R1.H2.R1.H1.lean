import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R1
import Mathlib

/-!
# Erdos853.erdos_853.parts.i.R1.H2.R1.H1: prime gaps 74, 76, ..., 106 occur

For each k from 37 to 53 a table gives the first prime p followed by a gap of exactly 2k (found by a
sieve). The kernel checks with trial division that p and p + 2k are prime and every number strictly
between is composite.
-/

namespace E853F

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

/-- The first prime starting a gap of 2k, for k = 37, ..., 53. -/
def tab : List (ℕ × ℕ) := [(37, 404597), (38, 212701), (39, 188029), (40, 542603), (41, 265621), (42, 461717), (43, 155921), (44, 544279), (45, 404851), (46, 927869), (47, 1100977), (48, 360653), (49, 604073), (50, 396733), (51, 1444309), (52, 1388483), (53, 1098847)]

/-- Every m with p < m < p + 2k fails the primality test. -/
def gapok (k p : ℕ) : Bool :=
  ptest p && ptest (p + 2 * k) && (List.range (2 * k - 1)).all fun i => !ptest (p + 1 + i)

def allok : Bool := tab.all fun e => gapok e.1 e.2

set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

lemma gapok_sound (k p : ℕ) (hk : 1 ≤ k) (h : gapok k p = true) :
    p.Prime ∧ (p + 2 * k).Prime ∧ ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime := by
  simp only [gapok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨(ptest_iff _).mp h1, (ptest_iff _).mp h2, fun m hm1 hm2 hp => ?_⟩
  have := h3 (m - p - 1) (by omega)
  rw [show p + 1 + (m - p - 1) = m by omega, (ptest_iff m).mpr hp] at this
  exact Bool.noConfusion this

end E853F

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1.H1 := by
  intro k hk1 hk2
  have h := E853F.allok_true
  simp only [E853F.allok, List.all_eq_true] at h
  have hmem : ∃ p, (k, p) ∈ E853F.tab := by
    interval_cases k <;> simp [E853F.tab]
  obtain ⟨p, hp⟩ := hmem
  exact ⟨p, E853F.gapok_sound k p (by omega) (h _ hp)⟩
