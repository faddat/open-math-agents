import OMAStatements.S_mo_82501
import Mathlib

open OMA.S_mo_82501 Polynomial
open scoped Classical

theorem filt {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree) (p : ℕ)
    (A : Finset (Sym2 (Fin n))) (hA : A ⊆ G.edgeFinset) :
    ((chords G).powersetCard p).filter (fun B => A ⊆ common h B) =
      (covering h A).powersetCard p := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_powersetCard, covering, common, Finset.subset_iff,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨hB, hc⟩, hAB⟩
    exact ⟨fun e he => ⟨hB he, fun u hu => (hAB hu).2 e he⟩, hc⟩
  · rintro ⟨hB, hc⟩
    exact ⟨⟨fun e he => (hB he).1, hc⟩, fun u hu => ⟨hA hu, fun e he => (hB he).2 hu⟩⟩

theorem common_sub {n : ℕ} {G : SimpleGraph (Fin n)} (h : G.IsTree) (B : Finset (Chord n)) :
    common h B ⊆ G.edgeFinset := Finset.filter_subset _ _

theorem OMA.solution : type_of% @OMA.S_mo_82501.main := by
  intro n G h p _ _ Ω denom
  refine ⟨fun k => ?_, ?_⟩
  · congr 1
    have hP : (∑ A ∈ G.edgeFinset.powerset,
        C ((covering h A).card.choose p : ℚ) * (X - 1) ^ A.card) =
        ∑ B ∈ Ω, (X : ℚ[X]) ^ (common h B).card := by
      have e1 : ∀ A ∈ G.edgeFinset.powerset, C ((covering h A).card.choose p : ℚ) * (X - 1) ^ A.card
          = ∑ B ∈ Ω, if A ⊆ common h B then (X - 1 : ℚ[X]) ^ A.card else 0 := by
        intro A hA
        rw [Finset.mem_powerset] at hA
        rw [← Finset.sum_filter, Finset.sum_const, filt h p A hA, Finset.card_powersetCard,
          nsmul_eq_mul, ← C_eq_natCast]
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← Finset.sum_filter]
      have e2 : G.edgeFinset.powerset.filter (fun A => A ⊆ common h B) = (common h B).powerset := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h' => h'.2, fun h' => ⟨h'.trans (common_sub h B), h'⟩⟩
      rw [e2]
      have := Finset.sum_pow_mul_eq_add_pow (X - 1 : ℚ[X]) 1 (common h B)
      simp only [one_pow, mul_one, sub_add_cancel] at this
      exact this
    rw [hP, finset_sum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_boole]
    congr 2
    ext B
    simp [eq_comm]
  · congr 1
    have e3 : ∀ B ∈ Ω, ((common h B).card : ℚ) =
        ∑ u ∈ G.edgeFinset, if u ∈ common h B then (1 : ℚ) else 0 := by
      intro B _
      rw [Finset.sum_boole]
      congr 2
      ext u
      simp only [Finset.mem_filter]
      exact ⟨fun hu => ⟨common_sub h B hu, hu⟩, fun hu => hu.2⟩
    rw [Finset.sum_congr rfl e3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_boole]
    have e4 := filt h p {u} (Finset.singleton_subset_iff.2 hu)
    simp only [Finset.singleton_subset_iff] at e4
    rw [e4, Finset.card_powersetCard]
