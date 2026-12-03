import OMAStatements.S_mo_441345
import Mathlib

namespace O14g

universe u

theorem key {G : Type u} [Nonempty G] (p : List G → G)
    (h1 : ∀ left block right : List G, block ≠ [] →
      p (left ++ block ++ right) = p (left ++ [p block] ++ right))
    (h2 : ∀ (left right : List G) (target : G), left ++ right ≠ [] →
      ∃! x, p (left ++ x :: right) = target) :
    ∃ group : Group G, letI : Group G := group
      ∀ xs : List G, xs ≠ [] → p xs = xs.prod := by
  obtain ⟨g⟩ := ‹Nonempty G›
  have hsing : ∀ a, p [a] = a := by
    intro a
    have e1 := h1 [g] [a] [] (by simp)
    simp only [List.singleton_append, List.cons_append, List.nil_append, List.append_nil] at e1
    obtain ⟨x, -, huniq⟩ := h2 [g] [] (p [g, a]) (by simp)
    have ha := huniq a (by simp)
    have hpa := huniq (p [a]) (by simpa using e1.symm)
    exact hpa.trans ha.symm
  let mul : G → G → G := fun a b => p [a, b]
  have hA : ∀ a b c, p [p [a, b], c] = p [a, b, c] := by
    intro a b c
    have := h1 [] [a, b] [c] (by simp)
    simpa using this.symm
  have hB : ∀ a b c, p [a, p [b, c]] = p [a, b, c] := by
    intro a b c
    have := h1 [a] [b, c] [] (by simp)
    simpa using this.symm
  have assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c) := by
    intro a b c
    show p [p [a, b], c] = p [a, p [b, c]]
    rw [hA, hB]
  have rdiv : ∀ a t, ∃! x, mul a x = t := fun a t => by
    simpa [mul] using h2 [a] [] t (by simp)
  have ldiv : ∀ c t, ∃! y, mul y c = t := fun c t => by
    simpa [mul] using h2 [] [c] t (by simp)
  obtain ⟨e, he⟩ := (rdiv g g).exists
  have mul_e : ∀ a, mul a e = a := by
    intro a
    obtain ⟨y, hy⟩ := (ldiv g a).exists
    rw [← hy, assoc, he]
  choose inv hinv using fun a => (rdiv a e).exists
  letI iM : Mul G := ⟨mul⟩
  letI iO : One G := ⟨e⟩
  letI iI : Inv G := ⟨inv⟩
  let grp : Group G := Group.ofRightAxioms assoc mul_e hinv
  refine ⟨grp, ?_⟩
  have hcons : ∀ rest : List G, ∀ a, p (a :: rest) = (a :: rest).prod := by
    intro rest
    induction rest with
    | nil =>
      intro a
      rw [hsing, List.prod_cons, List.prod_nil]
      exact (mul_e a).symm
    | cons b rest ih =>
      intro a
      have := h1 [] [a, b] rest (by simp)
      simp only [List.nil_append, List.cons_append, List.singleton_append] at this
      rw [this, ih, List.prod_cons, List.prod_cons, List.prod_cons]
      exact assoc a b _
  intro xs hxs
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hxs
  exact hcons rest a

end O14g

theorem OMA.solution : type_of% @OMA.S_mo_441345.main := by
  intro G _ p
  constructor
  · rintro ⟨h1, h2⟩
    exact O14g.key p h1 h2
  · rintro ⟨grp, hp⟩
    letI := grp
    constructor
    · intro L B R hB
      rw [hp _ (by simp [hB]), hp _ (by simp), hp B hB]
      simp [List.prod_append, mul_assoc]
    · intro L R t _
      refine ⟨(L.prod)⁻¹ * t * (R.prod)⁻¹, ?_, ?_⟩
      · show p _ = t
        rw [hp _ (by simp)]
        simp only [List.prod_append, List.prod_cons]
        group
      · intro y hy
        rw [hp _ (by simp)] at hy
        simp only [List.prod_append, List.prod_cons] at hy
        rw [← hy]
        group
