import OMAStatements.S_arxiv_2511_16173
import Mathlib

open OMA.S_arxiv_2511_16173

lemma OMAH2511.mem_iff {N : ℕ} (I : Finset (Fin N)) (p : Fin N × Fin N) :
    p ∈ containingDiagonals I ↔ p.1 < p.2 ∧ p.1 ∈ I ∧ p.2 ∈ I := by
  classical
  unfold containingDiagonals
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨-, hlt, hsub⟩
    refine ⟨hlt, ?_, ?_⟩
    · by_contra h1
      let z : Fin N → Option ℂ := fun i => if i = p.1 then some 1 else none
      have hz : z ∈ partialDiagonal I := by
        intro i hi j hj
        have hi' : i ≠ p.1 := fun e => h1 (e ▸ hi)
        have hj' : j ≠ p.1 := fun e => h1 (e ▸ hj)
        simp [z, hi', hj']
      have := hsub hz
      simp only [Set.mem_setOf_eq, z, if_pos rfl, if_neg (ne_of_gt hlt)] at this
      exact Option.some_ne_none _ this
    · by_contra h2
      let z : Fin N → Option ℂ := fun i => if i = p.2 then some 1 else none
      have hz : z ∈ partialDiagonal I := by
        intro i hi j hj
        have hi' : i ≠ p.2 := fun e => h2 (e ▸ hi)
        have hj' : j ≠ p.2 := fun e => h2 (e ▸ hj)
        simp [z, hi', hj']
      have := hsub hz
      simp only [Set.mem_setOf_eq, z, if_pos rfl, if_neg (ne_of_lt hlt)] at this
      exact Option.some_ne_none _ this.symm
  · rintro ⟨hlt, h1, h2⟩
    exact ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt, fun z hz => hz _ h1 _ h2⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16173.main := by
  intro N I hI
  classical
  rw [← Nat.choose_two_right, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_
  · intro p hp
    rw [OMAH2511.mem_iff] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hp.1)⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp.2.1
    · exact hp.2.2
  · intro p hp q hq hpq
    rw [OMAH2511.mem_iff] at hp hq
    have a1 : p.1 ∈ ({q.1, q.2} : Finset (Fin N)) := by
      rw [← hpq]; simp
    have a2 : p.2 ∈ ({q.1, q.2} : Finset (Fin N)) := by
      rw [← hpq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2
    have hp1 := hp.1
    have hq1 := hq.1
    rcases a1 with e1 | e1 <;> rcases a2 with e2 | e2
    · rw [e1, e2] at hp1; exact absurd hp1 (lt_irrefl _)
    · exact Prod.ext e1 e2
    · rw [e1, e2] at hp1; exact absurd (hp1.trans hq1) (lt_irrefl _)
    · rw [e1, e2] at hp1; exact absurd hp1 (lt_irrefl _)
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs.2
    have ha : a ∈ I := hs.1 (by simp)
    have hb : b ∈ I := hs.1 (by simp)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), (OMAH2511.mem_iff I _).2 ⟨h, ha, hb⟩, rfl⟩
    · exact ⟨(b, a), (OMAH2511.mem_iff I _).2 ⟨h, hb, ha⟩, Finset.pair_comm _ _⟩
