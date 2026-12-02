import OMAStatements.S_mo_275093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G hG u w
  have hs : ∀ (a b : V) (p : G.Walk a b),
      OMA.S_mo_275093.walkSign (fun _ _ => -1) p = (-1) ^ p.length := by
    intro a b p
    induction p with
    | nil => rfl
    | cons h p ih =>
      simp only [OMA.S_mo_275093.walkSign, ih, SimpleGraph.Walk.length_cons, pow_succ]
      ring
  rw [hs]
  obtain ⟨c⟩ := hG
  let c' : G.Coloring Bool := SimpleGraph.recolorOfEquiv G finTwoEquiv c
  have he : Even w.length := (c'.even_length_iff_congr w).mpr Iff.rfl
  exact he.neg_one_pow
