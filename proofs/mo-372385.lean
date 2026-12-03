import OMAStatements.S_mo_372385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ I ⊔ J := by
    rw [Ideal.mk_ker]; exact le_sup_left
  have hmap : J.map (Ideal.Quotient.mk I) = (I ⊔ J).map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
  have hcomap : (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = I ⊔ J := by
    rw [hmap, Ideal.comap_map_of_surjective' _ hsurj, Ideal.mk_ker, sup_eq_left.mpr le_sup_left]
  constructor
  · constructor
    · intro h
      rw [hmap]
      exact Ideal.map_isPrime_of_surjective hsurj hker
    · intro h
      rw [← hcomap]
      exact Ideal.comap_isPrime _ _
  · constructor
    · intro h
      rw [hmap]
      intro x hx
      obtain ⟨y, rfl⟩ := hsurj x
      obtain ⟨n, hn⟩ := hx
      rw [← map_pow] at hn
      have hn' : y ^ n ∈ I ⊔ J := by
        have : y ^ n ∈ ((I ⊔ J).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := hn
        rwa [Ideal.comap_map_of_surjective' _ hsurj, Ideal.mk_ker, sup_eq_left.mpr le_sup_left] at this
      exact Ideal.mem_map_of_mem _ (h ⟨n, hn'⟩)
    · intro h
      rw [← hcomap]
      exact h.comap _
