import OMAReductions.R_arxiv_1809_05975_R1
import Mathlib

-- Step arxiv-1809.05975.R1.H1: hypothesis H1 of reduction arxiv-1809.05975.R1

/-!
Greedy colouring of a degenerate graph. If every nonempty vertex set has a vertex with at most
`t - 2` neighbours inside it, remove such a vertex, colour the rest with `t - 1` colours by
induction on the size of the set, and give the removed vertex a colour missing among its at
most `t - 2` neighbours. The minor hypothesis is not needed.
-/

namespace OMAarxiv180905975H1

theorem degen_color {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (t : ℕ) (ht : 2 ≤ t)
    (hdeg : ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter (fun u => G.Adj v u)).card + 2 ≤ t) :
    ∀ n (s : Finset V), s.card = n →
      ∃ c : V → Fin (t - 1), ∀ a ∈ s, ∀ b ∈ s, G.Adj a b → c a ≠ c b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    · obtain ⟨v₀, hv₀, hdg⟩ := hdeg s hne
      have hcard' : (s.erase v₀).card < n := by
        rw [← hs]; exact Finset.card_erase_lt_of_mem hv₀
      obtain ⟨c', hc'⟩ := ih (s.erase v₀).card hcard' (s.erase v₀) rfl
      set Bad := (s.filter (fun w => G.Adj v₀ w)).image c' with hBad
      have hBadcard : Bad.card + 2 ≤ t := le_trans (Nat.add_le_add_right Finset.card_image_le 2) hdg
      obtain ⟨col, hcolBad⟩ : ∃ col : Fin (t - 1), col ∉ Bad := by
        by_contra hcon
        push_neg at hcon
        have hsub : (Finset.univ : Finset (Fin (t - 1))) ⊆ Bad := fun x _ => hcon x
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      refine ⟨Function.update c' v₀ col, ?_⟩
      intro a ha b hb hab
      have hane : a ≠ b := hab.ne
      by_cases haeq : a = v₀
      · subst haeq
        have hbne : b ≠ a := fun h => hane h.symm
        have hc'bBad : c' b ∈ Bad :=
          Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨hb, hab⟩)
        rw [Function.update_self, Function.update_of_ne hbne]
        exact fun h => hcolBad (h ▸ hc'bBad)
      · by_cases hbeq : b = v₀
        · subst hbeq
          have hc'aBad : c' a ∈ Bad :=
            Finset.mem_image_of_mem c' (Finset.mem_filter.mpr ⟨ha, hab.symm⟩)
          rw [Function.update_of_ne haeq, Function.update_self]
          exact fun h => hcolBad (h ▸ hc'aBad)
        · rw [Function.update_of_ne haeq, Function.update_of_ne hbeq]
          exact hc' a (Finset.mem_erase.mpr ⟨haeq, ha⟩) b (Finset.mem_erase.mpr ⟨hbeq, hb⟩) hab

end OMAarxiv180905975H1

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1.H1 := by
  unfold OMA.R_arxiv_1809_05975_R1.H1
  intro t _ V _ G _ _ hdeg
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases ht2 : 2 ≤ t
  · obtain ⟨c, hc⟩ := OMAarxiv180905975H1.degen_color G t ht2 hdeg _ Finset.univ rfl
    exact ⟨SimpleGraph.Coloring.mk c
      (fun {a b} hab => hc a (Finset.mem_univ _) b (Finset.mem_univ _) hab)⟩
  · have hV : IsEmpty V := ⟨fun v => by
      obtain ⟨u, -, hu⟩ := hdeg {v} (Finset.singleton_nonempty v)
      omega⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) (fun {a} => isEmptyElim a)⟩
