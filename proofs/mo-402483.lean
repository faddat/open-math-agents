import OMAStatements.S_mo_402483
import Mathlib

open OMA.S_mo_402483


theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hfx hf hg
  have hf0 : f x ≠ 0 := hfx.ne'
  refine ⟨hf.inv hf0, ?_, ?_⟩
  · have := hg.neg.div (hf.pow 2) (pow_ne_zero 2 hf0)
    exact this.congr_deriv (by
      simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, show (2:ℕ)-1 = 1 from rfl, pow_one]
      rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hf0)) (pow_ne_zero 3 hf0)]; ring)
  · rw [le_div_iff₀ (pow_pos hfx 3), zero_mul, sub_nonneg]
