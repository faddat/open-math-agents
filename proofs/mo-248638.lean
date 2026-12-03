import OMAStatements.S_mo_248638
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · rintro ⟨t1, h1⟩ ⟨t2, h2⟩ he
      simp only [OMA.S_mo_248638.fiberMap, Subtype.mk.injEq] at he
      obtain ⟨t, _, ht⟩ := h m (d t1) (by rw [comm, h1])
      have e1 := ht t1 ⟨h1, rfl⟩
      have e2 := ht t2 ⟨h2, he.symm⟩
      exact Subtype.ext (e1.trans e2.symm)
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨ht1, ht2⟩, _⟩ := h m u hu
      exact ⟨⟨t, ht1⟩, Subtype.ext ht2⟩
  · intro h m u hu
    obtain ⟨⟨t, ht⟩, htu⟩ := (h m).2 ⟨u, hu⟩
    have htu' : d t = u := congrArg Subtype.val htu
    refine ⟨t, ⟨ht, htu'⟩, fun t' ⟨h1, h2⟩ => ?_⟩
    have e : OMA.S_mo_248638.fiberMap f p q d comm m ⟨t', h1⟩ = OMA.S_mo_248638.fiberMap f p q d comm m ⟨t, ht⟩ :=
      Subtype.ext (h2.trans htu'.symm)
    exact congrArg Subtype.val ((h m).1 e)
