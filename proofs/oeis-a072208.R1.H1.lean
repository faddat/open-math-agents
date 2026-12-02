import OMAReductions.R_oeis_a072208_R1
import Mathlib

namespace OMA.A072208P

def cnt (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else (if n % 10 = d then 1 else 0) + cnt d f (n / 10)

lemma cnt_eq (d : ℕ) : ∀ f n, n ≤ f → cnt d f n = (Nat.digits 10 n).count d := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp [cnt]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [cnt]
    · rw [cnt, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), List.count_cons,
        ih (n / 10) (by omega)]
      by_cases h : n % 10 = d
      · simp [h]; ring
      · simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table : ∀ k < 400, cnt 8 (Nat.factorial k) (Nat.factorial k) ≠ 54 := by decide +kernel

end OMA.A072208P

theorem OMA.solution : OMA.R_oeis_a072208_R1.H1 := by
  intro k hk
  rw [← OMA.A072208P.cnt_eq 8 _ _ le_rfl]
  exact OMA.A072208P.table k hk
