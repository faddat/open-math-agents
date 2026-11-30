import OMAStatements.S_mo_194842

-- Credit: @faddat

namespace OMA.P194842

open OMA.S_mo_194842

/-- If the positions can be coloured with `m` colours so that `τ` is never increasing on two
positions of the same colour, then `lis τ ≤ m`. -/
theorem lis_le_of_color {n m : ℕ} (τ : Equiv.Perm (Fin n)) (f : Fin n → Fin m)
    (h : ∀ i j : Fin n, i < j → f i = f j → ¬ τ i < τ j) : lis τ ≤ m := by
  classical
  unfold lis
  refine Finset.sup_le ?_
  intro S hS
  have hmono : StrictMonoOn τ (S : Set (Fin n)) := (Finset.mem_filter.mp hS).2
  have hinj : Set.InjOn f (S : Set (Fin n)) := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h a b hlt hab (hmono ha hb hlt)
    · exact h b a hlt hab.symm (hmono hb ha hlt)
  have hc : S.card ≤ (Finset.univ : Finset (Fin m)).card :=
    Finset.card_le_card_of_injOn f (fun a _ => Finset.mem_univ _) hinj
  simpa using hc

/-- The lexicographic encoding of triples. -/
def E (m : ℕ) : (Fin m × Fin m) × Fin m ≃ Fin (m * m * m) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin m))).trans finProdFinEquiv

theorem E_val (m : ℕ) (x y z : Fin m) :
    ((E m ((x, y), z) : Fin (m * m * m)) : ℕ) = (z : ℕ) + m * ((y : ℕ) + m * (x : ℕ)) := by
  simp [E, finProdFinEquiv]

theorem lex_aux (m a a' z z' : ℕ) (hz : z < m) (hz' : z' < m) :
    z + m * a < z' + m * a' ↔ a < a' ∨ (a = a' ∧ z < z') := by
  constructor
  · intro h
    rcases lt_trichotomy a a' with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1
      right
      exact ⟨rfl, by omega⟩
    · exfalso
      have : m * (a' + 1) ≤ m * a := Nat.mul_le_mul_left m h1
      rw [Nat.mul_add] at this
      omega
  · rintro (h1 | ⟨h1, h2⟩)
    · have : m * (a + 1) ≤ m * a' := Nat.mul_le_mul_left m h1
      rw [Nat.mul_add] at this
      omega
    · subst h1
      omega

theorem lex_eq (m a a' z z' : ℕ) (hz : z < m) (hz' : z' < m) :
    z + m * a = z' + m * a' ↔ a = a' ∧ z = z' := by
  constructor
  · intro h
    have h1 := (lex_aux m a a' z z' hz hz').not
    have h2 := (lex_aux m a' a z' z hz' hz).not
    have h3 : ¬ (a < a' ∨ (a = a' ∧ z < z')) := h1.mp (by omega)
    have h4 : ¬ (a' < a ∨ (a' = a ∧ z' < z)) := h2.mp (by omega)
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem E_lt (m : ℕ) (x y z x' y' z' : Fin m) :
    E m ((x, y), z) < E m ((x', y'), z') ↔
      x < x' ∨ (x = x' ∧ (y < y' ∨ (y = y' ∧ z < z'))) := by
  rw [Fin.lt_def, E_val, E_val, lex_aux m _ _ _ _ z.isLt z'.isLt,
    lex_aux m _ _ _ _ y.isLt y'.isLt, lex_eq m _ _ _ _ y.isLt y'.isLt]
  simp only [Fin.lt_def, Fin.ext_iff]
  tauto

/-- Reverse the first two coordinates. -/
def R2 (m : ℕ) : (Fin m × Fin m) × Fin m ≃ (Fin m × Fin m) × Fin m :=
  Equiv.prodCongr (Equiv.prodCongr Fin.revPerm Fin.revPerm) (Equiv.refl _)

/-- Reverse the first and the third coordinate. -/
def R3 (m : ℕ) : (Fin m × Fin m) × Fin m ≃ (Fin m × Fin m) × Fin m :=
  Equiv.prodCongr (Equiv.prodCongr Fin.revPerm (Equiv.refl _)) Fin.revPerm

/-- The second linear order, as a permutation. -/
def P (m : ℕ) : Equiv.Perm (Fin (m * m * m)) := (E m).symm.trans ((R2 m).trans (E m))

/-- The third linear order, as a permutation. -/
def Q (m : ℕ) : Equiv.Perm (Fin (m * m * m)) := (E m).symm.trans ((R3 m).trans (E m))

theorem P_E (m : ℕ) (x y z : Fin m) :
    P m (E m ((x, y), z)) = E m ((Fin.rev x, Fin.rev y), z) := by
  simp [P, R2]

theorem Q_E (m : ℕ) (x y z : Fin m) :
    Q m (E m ((x, y), z)) = E m ((Fin.rev x, y), Fin.rev z) := by
  simp [Q, R3]

theorem lis_P (m : ℕ) : lis (P m) ≤ m := by
  refine lis_le_of_color (P m) (fun i => ((E m).symm i).2) ?_
  intro i j hij hc hlt
  obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := (E m).surjective i
  obtain ⟨⟨⟨x', y'⟩, z'⟩, rfl⟩ := (E m).surjective j
  simp only [Equiv.symm_apply_apply] at hc
  subst hc
  rw [P_E, P_E, E_lt] at hlt
  rw [E_lt] at hij
  simp only [Fin.rev_lt_rev, Fin.rev_inj, lt_self_iff_false, and_false, or_false] at hlt hij
  rcases hij with h | ⟨h, h'⟩ <;> rcases hlt with k | ⟨k, k'⟩
  · exact lt_asymm h k
  · exact absurd k (ne_of_lt h)
  · exact absurd h (ne_of_gt k)
  · exact lt_asymm h' k'

theorem lis_Q (m : ℕ) : lis (Q m) ≤ m := by
  refine lis_le_of_color (Q m) (fun i => ((E m).symm i).1.2) ?_
  intro i j hij hc hlt
  obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := (E m).surjective i
  obtain ⟨⟨⟨x', y'⟩, z'⟩, rfl⟩ := (E m).surjective j
  simp only [Equiv.symm_apply_apply] at hc
  subst hc
  rw [Q_E, Q_E, E_lt] at hlt
  rw [E_lt] at hij
  simp only [Fin.rev_lt_rev, Fin.rev_inj, lt_self_iff_false, true_and, false_or] at hlt hij
  rcases hij with h | ⟨h, h'⟩ <;> rcases hlt with k | ⟨k, k'⟩
  · exact lt_asymm h k
  · exact absurd k (ne_of_lt h)
  · exact absurd h (ne_of_gt k)
  · exact lt_asymm h' k'

theorem lis_QP (m : ℕ) : lis (Q m * (P m)⁻¹) ≤ m := by
  refine lis_le_of_color (Q m * (P m)⁻¹) (fun i => ((E m).symm ((P m)⁻¹ i)).1.1) ?_
  intro i j hij hc hlt
  obtain ⟨i, rfl⟩ := (P m).surjective i
  obtain ⟨j, rfl⟩ := (P m).surjective j
  obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := (E m).surjective i
  obtain ⟨⟨⟨x', y'⟩, z'⟩, rfl⟩ := (E m).surjective j
  have hinv : ∀ a, (P m)⁻¹ ((P m) a) = a := fun a => by simp
  simp only [hinv, Equiv.symm_apply_apply, Equiv.Perm.mul_apply] at hc hlt
  subst hc
  rw [Q_E, Q_E, E_lt] at hlt
  rw [P_E, P_E, E_lt] at hij
  simp only [Fin.rev_lt_rev, Fin.rev_inj, lt_self_iff_false, true_and, false_or] at hlt hij
  rcases hij with h | ⟨h, h'⟩ <;> rcases hlt with k | ⟨k, k'⟩
  · exact lt_asymm h k
  · exact absurd k (ne_of_gt h)
  · exact absurd h (ne_of_lt k)
  · exact lt_asymm h' k'

end OMA.P194842

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194842.main) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (9 / c ^ 2)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have h1 := h (m * m * m) (OMA.P194842.P m) (OMA.P194842.Q m)
  have hsum : OMA.S_mo_194842.lis (OMA.P194842.P m) + OMA.S_mo_194842.lis (OMA.P194842.Q m)
      + OMA.S_mo_194842.lis (OMA.P194842.Q m * (OMA.P194842.P m)⁻¹) ≤ 3 * m := by
    have a := OMA.P194842.lis_P m
    have b := OMA.P194842.lis_Q m
    have d := OMA.P194842.lis_QP m
    omega
  have hsum' : ((OMA.S_mo_194842.lis (OMA.P194842.P m) + OMA.S_mo_194842.lis (OMA.P194842.Q m)
      + OMA.S_mo_194842.lis (OMA.P194842.Q m * (OMA.P194842.P m)⁻¹) : ℕ) : ℝ) ≤ 3 * m := by
    exact_mod_cast hsum
  have h2 : c * Real.sqrt ((m * m * m : ℕ) : ℝ) ≤ 3 * m := le_trans h1 hsum'
  have hsq : Real.sqrt ((m * m * m : ℕ) : ℝ) = m * Real.sqrt m := by
    push_cast
    rw [Real.sqrt_mul (mul_nonneg hm0.le hm0.le), Real.sqrt_mul_self hm0.le]
  rw [hsq] at h2
  have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hs2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0.le
  have h3 : c * Real.sqrt m ≤ 3 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have h4 : c ^ 2 * m ≤ 9 := by
    have h5 : 0 ≤ c * Real.sqrt m := mul_nonneg hc.le hs0
    nlinarith
  have h6 : (m : ℝ) ≤ 9 / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith
