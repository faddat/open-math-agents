import OMAStatements.S_mo_287040
import Mathlib

theorem OMA.S_mo_287040_rep1 :
    OMA.S_mo_287040.Representations 1 =
      ((({(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)} : Finset (ℤ × ℤ × ℤ))) : Set (ℤ × ℤ × ℤ)) := by
  ext ⟨a, b, c⟩
  simp only [OMA.S_mo_287040.Representations, Set.mem_setOf_eq, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    push_cast at h
    have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a - 1)]
    have ha2 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg (a + 1)]
    have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg (b - 1)]
    have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg (b + 1)]
    have hc1 : c ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (c - 1)]
    have hc2 : -1 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (c + 1)]
    interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h <;> norm_num
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287040.main) := by
  intro h
  have h1 := h 1 one_pos
  rw [OMA.S_mo_287040_rep1, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
  have hc : ({(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)} : Finset (ℤ × ℤ × ℤ)).card = 4 := by
    decide
  rw [hc] at h1
  simp [OMA.S_mo_287040.claimedCount] at h1
