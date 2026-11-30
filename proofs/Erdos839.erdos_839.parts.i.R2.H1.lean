import OMAReductions.R_Erdos839_erdos_839_parts_i_R2
import Mathlib

-- Step Erdos839.erdos_839.parts.i.R2.H1: the ENNReal bridge from integer bounds to limsup = top.

open Filter

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R2.H1 := by
  unfold OMA.R_Erdos839_erdos_839_parts_i_R2.H1
  intro h a h1 hmono hfree
  have key := h a h1 hmono hfree
  have hM : ∀ M : ℕ, (M : ENNReal) ≤ atTop.limsup (fun n : ℕ => (a n : ENNReal) / n) := by
    intro M
    apply Filter.le_limsup_of_frequently_le
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hle⟩ := key M (max N 1)
      refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
      have hn1 : n ≠ 0 := by have := le_trans (le_max_right N 1) hn; omega
      rw [ENNReal.le_div_iff_mul_le]
      · exact_mod_cast hle
      · left; exact_mod_cast hn1
      · left; exact ENNReal.natCast_ne_top n
    · isBoundedDefault
  refine ENNReal.eq_top_of_forall_nnreal_le (fun r => ?_)
  refine le_trans ?_ (hM ⌈(r : ℝ)⌉₊)
  have : (r : ℝ) ≤ (⌈(r : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : r ≤ (⌈(r : ℝ)⌉₊ : NNReal) := by exact_mod_cast this
  exact_mod_cast h2
