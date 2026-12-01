import OMAStatements.S_mo_96347
import Mathlib

namespace OMA.P96347

open OMA.S_mo_96347

lemma entropy_append (l1 l2 : List ℝ) : entropy (l1 ++ l2) = entropy l1 + entropy l2 := by
  induction l1 with
  | nil => simp [entropy]
  | cons x xs ih => simp only [List.cons_append, entropy, ih]; ring

lemma entropy_map (c : ℝ) (hc : 0 < c) (w : List ℝ) (hw : ∀ x ∈ w, 0 < x) :
    entropy (w.map (c * ·)) = c * entropy w - c * Real.log c * w.sum := by
  induction w with
  | nil => simp [entropy]
  | cons x xs ih =>
    have hx : 0 < x := hw x (by simp)
    have ih' := ih (fun y hy => hw y (by simp [hy]))
    simp only [List.map_cons, entropy, List.sum_cons, ih']
    rw [Real.log_mul hc.ne' hx.ne']
    ring

lemma weights_pos (p : ℝ) (hp : 0 < p) (hp' : p < 1) : ∀ n, ∀ x ∈ weights p n, 0 < x := by
  intro n
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    intro x hx
    simp only [weights, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact mul_pos (by linarith) (ih y hy)
    · exact mul_pos hp (ih y hy)

theorem solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
    obtain ⟨hs, he⟩ := ih
    have hpos := weights_pos p hp hp' n
    have hq : 0 < 1 - p := by linarith
    constructor
    · rw [weights, List.sum_append, List.sum_map_mul_left, List.sum_map_mul_left, List.map_id', hs]
      ring
    · simp only [weights]
      rw [entropy_append, entropy_map _ hq _ hpos, entropy_map _ hp _ hpos, hs, he]
      push_cast
      ring

end OMA.P96347

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := OMA.P96347.solution
