import OMAStatements.S_mo_334657
import Mathlib

open Polynomial OMA.S_mo_334657 in
theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  have hP : ∀ c : ℂ, P.eval c = (c ^ 5 - c) ^ 4 := by
    intro c; simp [P]
  have hd : ∀ c : ℂ, (derivative P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
    intro c
    simp only [P, derivative_pow, derivative_sub, derivative_X_pow, derivative_X, eval_mul,
      eval_pow, eval_sub, eval_X, eval_C, eval_natCast, eval_one, eval_ofNat]
    push_cast
    ring
  have key : ∀ c : ℂ, (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 := fun c => by ring
  refine ⟨?_, fun x hx => ?_⟩
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, h1, rfl⟩
      rw [hd] at h1
      rw [hP]
      rcases mul_eq_zero.mp h1 with h | h
      · left
        rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · have : c ^ 5 - c = 0 := pow_eq_zero_iff (by norm_num) |>.mp h'
          rw [this]; norm_num
      · right
        have h4 : c ^ 4 = 1 / 5 := by
          field_simp
          linear_combination h
        rw [key, h4]
        norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by rw [hd]; ring, by rw [hP]; ring⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (by norm_num : 0 < 4)
        refine ⟨c, ?_, ?_⟩
        · rw [hd, hc]; ring
        · rw [hP, key, hc]; norm_num
  · rw [hP]
    have : x ^ 5 - x = 1 := by linear_combination hx
    rw [this]; norm_num
