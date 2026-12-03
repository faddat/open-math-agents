import OMAStatements.S_mo_434831
import Mathlib

open OMA.S_mo_434831


theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, fun i j hi hj => ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |v i|)
    have hvi : |v i| ≤ 1 := hv i
    rcases le_or_gt 0 (v i) with h | h
    · rw [abs_of_nonneg h] at hvi
      refine ⟨i, 1, Or.inl rfl, by linarith, by linarith, fun j => ?_⟩
      have : |v j| ≤ |v i| := hi j
      rw [abs_of_nonneg h] at this; linarith
    · rw [abs_of_neg h] at hvi
      refine ⟨i, -1, Or.inr rfl, by linarith, by linarith, fun j => ?_⟩
      have : |v j| ≤ |v i| := hi j
      rw [abs_of_neg h] at this; linarith
  · by_contra hij
    have h1 := hi j (Ne.symm hij)
    have h2 := hj i hij
    linarith
