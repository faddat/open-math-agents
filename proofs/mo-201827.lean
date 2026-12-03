import OMAStatements.S_mo_201827
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  have e : ∀ y : ℝ, |y| + s ≤ 1 ↔ -(1 - s) ≤ y ∧ y ≤ 1 - s := fun y => by
    rw [← abs_le]
    constructor <;> intro h <;> linarith
  have e2 : |x - t / 2| + s ≤ 1 - t / 2 ↔ -(1 - s - t / 2) ≤ x - t / 2 ∧ x - t / 2 ≤ 1 - s - t / 2 := by
    rw [← abs_le]
    constructor <;> intro h <;> linarith
  rw [e, e, e2]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    constructor <;> linarith
  · rintro ⟨a, b⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
