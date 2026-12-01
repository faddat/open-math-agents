import OMAStatements.S_mo_507706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507706.main := by
  intro V _ G K _ _
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by linear_combination h3 - h
    exact h1 this
  constructor
  · rintro ⟨x, hadj, hx⟩
    have hval : ∀ v, x v = 0 ∨ x v = 1 ∨ x v = 2 := by
      intro v
      have e : x v * (x v - 1) * (x v - 2) = 0 := by
        linear_combination hx v - (x v ^ 2 - x v) * h3
      rcases mul_eq_zero.mp e with e | e
      · rcases mul_eq_zero.mp e with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (sub_eq_zero.mp e))
      · exact Or.inr (Or.inr (sub_eq_zero.mp e))
    classical
    let C : V → Fin 3 := fun v => if x v = 0 then 0 else if x v = 1 then 1 else 2
    have h21 : (2 : K) ≠ 1 := by
      intro h; exact h1 (by linear_combination h)
    have hCv : ∀ v, (x v = 0 → C v = 0) ∧ (x v = 1 → C v = 1) ∧ (x v = 2 → C v = 2) := by
      intro v
      refine ⟨fun h => by simp [C, h], fun h => by simp [C, h, h1], fun h => by simp [C, h, h2, h21]⟩
    have hC : ∀ u v, C u = C v → x u = x v := by
      intro u v h
      rcases hval u with hu | hu | hu <;> rcases hval v with hv | hv | hv <;>
        rw [hu, hv] <;>
        first
        | rfl
        | (rw [(hCv u).1 hu] at h <;> first | rw [(hCv v).2.1 hv] at h | rw [(hCv v).2.2 hv] at h) <;>
          exact absurd h (by decide)
        | (rw [(hCv u).2.1 hu] at h <;> first | rw [(hCv v).1 hv] at h | rw [(hCv v).2.2 hv] at h) <;>
          exact absurd h (by decide)
        | (rw [(hCv u).2.2 hu] at h <;> first | rw [(hCv v).1 hv] at h | rw [(hCv v).2.1 hv] at h) <;>
          exact absurd h (by decide)
    refine ⟨SimpleGraph.Coloring.mk C fun {u v} huv hc => ?_⟩
    have e := hadj u v huv
    rw [hC u v hc, sub_self, zero_sub, zero_sub] at e
    rcases mul_eq_zero.mp e with e | e
    · exact h1 (by linear_combination -e)
    · exact h1 (by linear_combination h3 + e)
  · rintro ⟨c⟩
    let f := ZMod.castHom (dvd_refl 3) K
    have hz1 : ∀ a b : ZMod 3, a ≠ b → (a - b - 1) * (a - b - 2) = 0 := by decide
    have hz2 : ∀ a : ZMod 3, a ^ 3 - a = 0 := by decide
    have key : ∀ a b : ZMod 3, a ≠ b → (f a - f b - 1) * (f a - f b - 2) = 0 := by
      intro a b hab
      have := congrArg f (hz1 a b hab)
      rw [map_mul, map_sub, map_sub, map_sub, map_sub, map_one, map_ofNat, map_zero] at this
      exact this
    have key2 : ∀ a : ZMod 3, f a ^ 3 - f a = 0 := by
      intro a
      have := congrArg f (hz2 a)
      rw [map_sub, map_pow, map_zero] at this
      exact this
    exact ⟨fun v => f (c v : ZMod 3), fun u v huv => key (c u) (c v) (c.valid huv),
      fun v => key2 (c v)⟩
