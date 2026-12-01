import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3
import Mathlib

/-!
# Erdos564.erdos_564.R1.H1.R3.H1: the Ramsey property passes to larger orders

Restrict a colouring of triples of Fin n to Fin m along the order embedding Fin m ↪ Fin n, find a
monochromatic k-set there, and map it forward.
-/

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3.H1 := by
  intro m n k hmn hm g
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  obtain ⟨S, hS, b, hb⟩ := hm (fun e => g (e.map emb))
  refine ⟨S.map emb, by rw [Finset.card_map, hS], b, ?_⟩
  intro e he he3
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp he
  exact hb u hu (by rw [← he3, Finset.card_map])
