import OMAStatements.S_mo_446179
import Mathlib

open OMA.S_mo_446179


theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  refine ⟨⟨fun h => ?_, fun ⟨hp, hq⟩ a b c d => ?_⟩,
    fun a b => ⟨fun h => ⟨by have := h 0 1; linarith, by have := h 1 0; linarith⟩,
      fun ⟨ha, hb⟩ c d => by rw [ha, hb]; ring⟩,
    fun a b => by congr 1; ring⟩
  · have := h 1 0 0 1
    simp only [Prod.mk.injEq] at this
    constructor <;> linarith [this.1, this.2]
  · rw [hp, hq]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
