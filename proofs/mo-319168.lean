import OMAStatements.S_mo_319168
import Mathlib

namespace OMA.P319168

theorem piece (n d : ℕ) (w : Fin d → Bool) (S : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n → Fin d → Bool)).filter (fun a => ∀ i ∈ S, a i = w)).card ≤
      (2 ^ d) ^ (n - S.card) := by
  classical
  have hc : (Finset.univ : Finset ((Sᶜ : Finset (Fin n)) → Fin d → Bool)).card =
      (2 ^ d) ^ (n - S.card) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_compl]
    simp [Fintype.card_fun]
  rw [← hc]
  refine Finset.card_le_card_of_injOn (fun a => fun i => a i) (fun _ _ => Finset.mem_univ _) ?_
  intro a ha b hb hab
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
  funext i
  by_cases hi : i ∈ S
  · rw [ha i hi, hb i hi]
  · exact congrFun hab ⟨i, Finset.mem_compl.mpr hi⟩

end OMA.P319168

theorem OMA.solution : type_of% @OMA.S_mo_319168.main := by
  classical
  intro n k d hkn
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set T := (Finset.univ : Finset (Fin d → Bool)) ×ˢ
    (Finset.univ : Finset (Fin n)).powersetCard (k + 1) with hT
  have hsub : (Finset.univ.filter fun a : Fin n → Fin d → Bool => ∃ w : Fin d → Bool,
      k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card) ⊆
      T.biUnion (fun p => (Finset.univ : Finset (Fin n → Fin d → Bool)).filter
        (fun a => ∀ i ∈ p.2, a i = p.1)) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨w, hw⟩ := ha
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ _ from hw)
    rw [Finset.mem_biUnion]
    refine ⟨(w, S), ?_, ?_⟩
    · rw [hT, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨Finset.mem_univ _, Finset.subset_univ _, hSc⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      have := hS hi
      simp only [Finset.mem_filter] at this
      exact this.2
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ T, ((Finset.univ : Finset (Fin n → Fin d → Bool)).filter
          (fun a => ∀ i ∈ p.2, a i = p.1)).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ T, (2 ^ d) ^ (n - (k + 1)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [hT, Finset.mem_product, Finset.mem_powersetCard] at hp
        have := OMA.P319168.piece n d p.1 p.2
        rwa [hp.2.2] at this
    _ = _ := by
        rw [Finset.sum_const, smul_eq_mul, hT, Finset.card_product, Finset.card_powersetCard]
        simp [Fintype.card_fun]
