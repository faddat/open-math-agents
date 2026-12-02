import OMAReductions.R_oeis_a131280_R1
import Mathlib

/-!
# oeis-a131280.R1.H1: every n ≤ 300 is a sum of 7 octahedral numbers

A depth-7 Boolean search over x ≤ 8 is evaluated by the kernel.
-/

namespace A131280H1

def oc (x : ℕ) : ℕ := x * (2 * x ^ 2 + 1) / 3

def rep : ℕ → ℕ → Bool
  | 0, n => n == 0
  | k + 1, n => (List.range 9).reverse.any fun x => decide (oc x ≤ n) && rep k (n - oc x)

lemma rep_sound : ∀ k n, rep k n = true → ∃ p : Fin k → ℕ, ∑ i, oc (p i) = n := by
  intro k
  induction k with
  | zero =>
    intro n h
    simp only [rep, beq_iff_eq] at h
    exact ⟨Fin.elim0, by simp [h]⟩
  | succ k ih =>
    intro n h
    simp only [rep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨x, -, hle, hr⟩ := h
    obtain ⟨q, hs⟩ := ih _ hr
    refine ⟨Fin.cons x q, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

def allok : Bool := (List.range 301).all fun n => rep 7 n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

end A131280H1

theorem OMA.solution : OMA.R_oeis_a131280_R1.H1 := by
  intro n h300
  have h := A131280H1.allok_true
  simp only [A131280H1.allok, List.all_eq_true, List.mem_range] at h
  exact A131280H1.rep_sound 7 n (h n (by omega))
