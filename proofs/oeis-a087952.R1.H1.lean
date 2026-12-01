import OMAReductions.R_oeis_a087952_R1
import Mathlib

/-!
# Proof of `oeis-a087952.R1.H1`

For each `2 ≤ n ≤ 250` an explicit prime `p ≡ 1 (mod n)` with `n^2 < p < 2 n^2`, checked in the
kernel with a trial-division primality test proved equivalent to `Nat.Prime`.
-/

namespace OMA.A087952R1H1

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

def W : List ℕ := [5, 13, 17, 31, 37, 71, 73, 109, 101, 199, 157, 313, 197, 241, 257, 307, 379, 419, 401, 463, 617, 599, 577, 701, 677, 757, 953, 929, 991, 1117, 1153, 1123, 1259, 1471, 1297, 1481, 1483, 1873, 1601, 1723, 1933, 1979, 2069, 2161, 2347, 2351, 2593, 2549, 2551, 2857, 2861, 2969, 2917, 3191, 3137, 3307, 3539, 3541, 4021, 4027, 3907, 4159, 4289, 4421, 4357, 4691, 5101, 4831, 5531, 5113, 5689, 5987, 5477, 5701, 6689, 6007, 6163, 6637, 6481, 6967, 6971, 8467, 7057, 7481, 7741, 8179, 8009, 8011, 8101, 8737, 8741, 8929, 8837, 9311, 9601, 10477, 10193, 9901, 10301, 10303, 10711, 11743, 12377, 11131, 12721, 12413, 12097, 14389, 12101, 12433, 13217, 13109, 13339, 14951, 13457, 13807, 14633, 14281, 14401, 15731, 15373, 15991, 15377, 16001, 15877, 18289, 17921, 17029, 16901, 17293, 18217, 18089, 17957, 19441, 19993, 19181, 19183, 19739, 20021, 20023, 21017, 20593, 21169, 21751, 21317, 21757, 22349, 25033, 22501, 23557, 23561, 23563, 24179, 24181, 24337, 25121, 25439, 25759, 25601, 26083, 26407, 27059, 27061, 28051, 28387, 28057, 28393, 35153, 28901, 30097, 31477, 30103, 31147, 31151, 30977, 32569, 33287, 32579, 32401, 35839, 34217, 34039, 33857, 34781, 35527, 35531, 35533, 35911, 36671, 38201, 37057, 39373, 37831, 38611, 39397, 40189, 39799, 40597, 40801, 41809, 41411, 41413, 41617, 42641, 42437, 45127, 43889, 43891, 44101, 48109, 46853, 46861, 46439, 46441, 47521, 47741, 47743, 48619, 50821, 54367, 50839, 52183, 50177, 52201, 52433, 55843, 53353, 53129, 52901, 53593, 54521, 55921, 55927, 55931, 55697, 57829, 58073, 57839, 57601, 60251, 60017, 59779, 60757, 60271, 60763, 61751, 62497, 63247, 62501]

def ok (n p : ℕ) : Bool := ptest p && p % n == 1 && n ^ 2 < p && p < 2 * n ^ 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hW : ∀ n < 251, 1 < n → ok n (W.getD (n - 2) 0) = true := by decide +kernel

end OMA.A087952R1H1

theorem OMA.solution : OMA.R_oeis_a087952_R1.H1 := by
  intro n hn h1
  have h := OMA.A087952R1H1.hW n (by omega) h1
  generalize OMA.A087952R1H1.W.getD (n - 2) 0 = p at h
  simp only [OMA.A087952R1H1.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hmod⟩, hlo⟩, hhi⟩ := h
  exact ⟨p, (OMA.A087952R1H1.ptest_iff p).1 hp, hmod, hlo, hhi⟩
