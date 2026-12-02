import OMAStatements.S_mo_234993
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_234993.main := by
  intro M _
  refine ⟨?_, ?_, ?_⟩
  · intro N _ _ _ f
    refine ⟨by simp, by simp, fun x y => ?_⟩
    simp only [Set.mem_setOf_eq, map_mul]
    exact mul_eq_zero
  · intro P
    constructor
    · rintro ⟨h0, h1, hm⟩
      classical
      refine ⟨{ toFun := fun x => if x ∈ P then 0 else 1,
                map_zero' := if_pos h0,
                map_one' := if_neg h1,
                map_mul' := ?_ }, fun x => ?_⟩
      · intro x y
        by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;>
          simp [hx, hy, (hm x y)]
      · simp only [MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]
        by_cases hx : x ∈ P <;> simp [hx]
    · rintro ⟨χ, hχ⟩
      refine ⟨(hχ 0).1 (map_zero χ), fun h => ?_, fun x y => ?_⟩
      · have := (hχ 1).2 h
        rw [map_one] at this
        exact one_ne_zero this
      · rw [← hχ, ← hχ, ← hχ, map_mul]
        exact mul_eq_zero
  · refine ⟨{x | x.1 = 0}, ⟨by decide, by decide, by decide⟩, (1, 0), (1, 0), (1, 1), ?_⟩
    decide
