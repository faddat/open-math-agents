import OMAStatements.S_mo_79644
import Mathlib

namespace OMA.P79644

theorem cl3 (x1 y1 x2 y2 x3 y3 : ℕ) (p : Bool → Bool → Bool → Prop) :
    IsClosed {R : ℕ → ℕ → Bool | p (R x1 y1) (R x2 y2) (R x3 y3)} := by
  have hc : Continuous (fun R : ℕ → ℕ → Bool => (R x1 y1, R x2 y2, R x3 y3)) := by fun_prop
  exact (isClosed_discrete {t : Bool × Bool × Bool | p t.1 t.2.1 t.2.2}).preimage hc

def P (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) (R : ℕ → ℕ → Bool) : Prop :=
  (∀ x, x < n → R x x = false) ∧
  (∀ x y z, x < n → y < n → z < n → R x y = true → R y z = true → R x z = true) ∧
  (∀ x y, x < n → y < n → x ≠ y → R x y = true ∨ R y x = true) ∧
  (∀ g : G, ∀ x y, x < n → y < n → g.val x < n → g.val y < n →
    (R x y = true ↔ R (g.val x) (g.val y) = true))

theorem closedP (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : IsClosed {R | P G n R} := by
  have e : {R | P G n R} =
      (⋂ x, {R : ℕ → ℕ → Bool | x < n → R x x = false}) ∩
      ((⋂ x, ⋂ y, ⋂ z, {R : ℕ → ℕ → Bool |
          x < n → y < n → z < n → R x y = true → R y z = true → R x z = true}) ∩
      ((⋂ x, ⋂ y, {R : ℕ → ℕ → Bool | x < n → y < n → x ≠ y → R x y = true ∨ R y x = true}) ∩
      (⋂ g : G, ⋂ x, ⋂ y, {R : ℕ → ℕ → Bool | x < n → y < n → g.val x < n → g.val y < n →
          (R x y = true ↔ R (g.val x) (g.val y) = true)}))) := by
    ext R
    simp only [P, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
  rw [e]
  refine (isClosed_iInter fun x => cl3 x x x x x x (fun a _ _ => x < n → a = false)).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      cl3 x y y z x z (fun a b c => x < n → y < n → z < n → a = true → b = true → c = true)).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y =>
      cl3 x y y x y x (fun a b _ => x < n → y < n → x ≠ y → a = true ∨ b = true)).inter
    (isClosed_iInter fun g => isClosed_iInter fun x => isClosed_iInter fun y =>
      cl3 x y (g.val x) (g.val y) x y
        (fun a b _ => x < n → y < n → g.val x < n → g.val y < n → (a = true ↔ b = true)))))

end OMA.P79644

open OMA.P79644 in
theorem OMA.solution : type_of% @OMA.S_mo_79644.main := by
  intro G
  constructor
  · rintro ⟨r, ⟨h1, h2, h3⟩, h4⟩ n
    refine ⟨fun a b => r a b, ⟨fun a => h1 a, fun a b c => h2 a b c,
      fun a b hab => h3 a b (fun h => hab (Fin.ext h))⟩, ?_⟩
    intro g a b c d hc hd
    simp only
    rw [h4 g a b, hc, hd]
  · intro hW
    classical
    have hne : ∀ n, ({R | P G n R} : Set (ℕ → ℕ → Bool)).Nonempty := by
      intro n
      obtain ⟨r, ⟨h1, h2, h3⟩, h4⟩ := hW n
      let R : ℕ → ℕ → Bool := fun x y =>
        if h : x < n ∧ y < n then decide (r ⟨x, h.1⟩ ⟨y, h.2⟩) else false
      have key : ∀ x y (hx : x < n) (hy : y < n), R x y = true ↔ r ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy
        simp [R, hx, hy]
      refine ⟨R, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [Bool.eq_false_iff]
        intro h
        exact h1 ⟨x, hx⟩ ((key x x hx hx).1 h)
      · intro x y z hx hy hz hxy hyz
        rw [key x y hx hy] at hxy
        rw [key y z hy hz] at hyz
        rw [key x z hx hz]
        exact h2 _ _ _ hxy hyz
      · intro x y hx hy hxy
        rw [key x y hx hy, key y x hy hx]
        exact h3 _ _ (fun h => hxy (congrArg Fin.val h))
      · intro g x y hx hy hgx hgy
        rw [key x y hx hy, key _ _ hgx hgy]
        exact h4 g ⟨x, hx⟩ ⟨y, hy⟩ ⟨g.val x, hgx⟩ ⟨g.val y, hgy⟩ rfl rfl
    have hsub : ∀ n, {R | P G (n + 1) R} ⊆ {R | P G n R} := by
      rintro n R ⟨h1, h2, h3, h4⟩
      refine ⟨fun x hx => h1 x (by omega), fun x y z hx hy hz => h2 x y z (by omega) (by omega)
        (by omega), fun x y hx hy => h3 x y (by omega) (by omega), fun g x y hx hy hgx hgy =>
        h4 g x y (by omega) (by omega) (by omega) (by omega)⟩
    obtain ⟨R, hR⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => {R | P G n R}) hsub hne (closedP G 0).isCompact (closedP G)
    rw [Set.mem_iInter] at hR
    refine ⟨fun x y => R x y = true, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x h
      have := (hR (x + 1)).1 x (by omega)
      rw [this] at h
      exact Bool.false_ne_true h
    · intro x y z hxy hyz
      exact (hR (max x (max y z) + 1)).2.1 x y z (by omega) (by omega) (by omega) hxy hyz
    · intro x y hxy
      exact (hR (max x y + 1)).2.2.1 x y (by omega) (by omega) hxy
    · intro g x y
      exact (hR (max (max x y) (max (g.val x) (g.val y)) + 1)).2.2.2 g x y (by omega) (by omega)
        (by omega) (by omega)
