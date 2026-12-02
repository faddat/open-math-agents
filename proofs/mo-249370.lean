import OMAStatements.S_mo_249370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, hup, hinf, hbot, hprime⟩
  set a := sInf F with ha
  have haF : a ∈ F := hinf F le_rfl
  have ha0 : (⊥ : unitInterval) < a := by
    rcases eq_or_lt_of_le (bot_le : (⊥ : unitInterval) ≤ a) with h | h
    · exact absurd (h ▸ haF) hbot
    · exact h
  have hsup : sSup (Set.Iio a) = a := by
    refine le_antisymm (sSup_le (fun b hb => le_of_lt hb)) ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have h2 : c ≤ sSup (Set.Iio a) := le_sSup (show c ∈ Set.Iio a from hc2)
    exact absurd h2 (not_le.mpr hc1)
  obtain ⟨s, hs, hsF⟩ := hprime (Set.Iio a) (by rw [hsup]; exact haF)
  have h1 : a ≤ s := sInf_le hsF
  exact absurd h1 (not_le.mpr hs)
