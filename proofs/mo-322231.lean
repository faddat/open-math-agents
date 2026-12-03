import OMAStatements.S_mo_322231
import Mathlib

theorem mo322231_mod5 (x : ℤ) : ((x : ZMod 5) = 0 ↔ (5 : ℤ) ∣ x) := by
  have := ZMod.intCast_zmod_eq_zero_iff_dvd x 5
  simpa using this

theorem mo322231_sq_dvd (x : ℤ) (h : (5 : ℤ) ∣ x ^ 2) : (5 : ℤ) ∣ x := by
  rw [← mo322231_mod5] at h ⊢
  push_cast at h
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h

theorem mo322231_bd (x : ℤ) : x ≤ x ^ 2 ∧ -x ≤ x ^ 2 := by
  rcases le_or_gt x 0 with h | h
  · constructor <;> nlinarith
  · constructor <;> nlinarith

theorem mo322231_fin (n : ℕ) : {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = n}.Finite := by
  apply (Finset.finite_toSet (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)).subset
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  have h1 := mo322231_bd p.1
  have h2 := mo322231_bd p.2
  have h3 : p.1 ^ 2 ≥ 0 := sq_nonneg _
  have h4 : p.2 ^ 2 ≥ 0 := sq_nonneg _
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

theorem mo322231_fin25 (n : ℕ) : {p : ℤ × ℤ | p.1 ^ 2 + 25 * p.2 ^ 2 = n}.Finite := by
  have hinj : Function.Injective (fun p : ℤ × ℤ => (p.1, 5 * p.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    ext
    · exact h.1
    · linarith [h.2]
  apply ((mo322231_fin n).preimage hinj.injOn).subset
  intro p hp
  simp only [Set.mem_setOf_eq, Set.mem_preimage] at hp ⊢
  linear_combination hp

theorem mo322231_cast (x y : ℤ) (c : ℤ) (n : ℕ) (h : x ^ 2 + c * y ^ 2 = n) :
    (x : ZMod 5) ^ 2 + (c : ZMod 5) * (y : ZMod 5) ^ 2 = (n : ZMod 5) := by
  have := congrArg (fun z : ℤ => (z : ZMod 5)) h
  push_cast at this
  exact this

theorem mo322231_natmod (n : ℕ) : (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) :=
  (ZMod.natCast_mod n 5).symm

open OMA.S_mo_322231 in
theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  have F2 : (R2 n).Finite := mo322231_fin n
  have F25 : (R25 n).Finite := mo322231_fin25 n
  refine ⟨F25, F2, ?_, ?_, ?_, ?_⟩
  · intro hn
    have hn' : (n : ZMod 5) = 1 ∨ (n : ZMod 5) = 4 := by
      rw [mo322231_natmod]; rcases hn with h | h <;> rw [h] <;> simp
    have key : ∀ a b : ZMod 5, (a ^ 2 + b ^ 2 = 1 ∨ a ^ 2 + b ^ 2 = 4) →
        (a = 0 ∨ b = 0) ∧ ¬ (a = 0 ∧ b = 0) := by decide
    let g1 : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 5 * p.2)
    let g2 : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.2, p.1)
    have i1 : Function.Injective g1 := by
      intro a b h
      simp only [g1, Prod.mk.injEq] at h
      ext
      · exact h.1
      · linarith [h.2]
    have i2 : Function.Injective g2 := by
      intro a b h
      simp only [g2, Prod.mk.injEq] at h
      ext
      · exact h.2
      · linarith [h.1]
    have hsplit : R2 n = g1 '' R25 n ∪ g2 '' R25 n := by
      ext ⟨x, y⟩
      simp only [R2, R25, Set.mem_setOf_eq, Set.mem_union, Set.mem_image, g1, g2, Prod.mk.injEq,
        Prod.exists]
      constructor
      · intro h
        have hc := mo322231_cast x y 1 n (by linear_combination h)
        push_cast at hc
        rw [one_mul] at hc
        have hk := (key _ _ (by rw [hc]; exact hn')).1
        rcases hk with hx | hy
        · obtain ⟨k, rfl⟩ := (mo322231_mod5 x).mp hx
          right
          exact ⟨y, k, by linear_combination h, rfl, rfl⟩
        · obtain ⟨k, rfl⟩ := (mo322231_mod5 y).mp hy
          left
          exact ⟨x, k, by linear_combination h, rfl, rfl⟩
      · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
        · linear_combination h
        · linear_combination h
    have hdisj : Disjoint (g1 '' R25 n) (g2 '' R25 n) := by
      rw [Set.disjoint_left]
      rintro p ⟨⟨a, b⟩, hab, rfl⟩ ⟨⟨c, d⟩, hcd, he⟩
      simp only [g1, g2, Prod.mk.injEq] at he
      simp only [R25, Set.mem_setOf_eq] at hab
      have hc := mo322231_cast a (5 * b) 1 n (by linear_combination hab)
      have h1 : (a : ZMod 5) = 0 := by
        rw [mo322231_mod5]; exact ⟨d, by linarith [he.1]⟩
      have h2 : ((5 * b : ℤ) : ZMod 5) = 0 := by
        rw [mo322231_mod5]; exact ⟨b, rfl⟩
      have := (key _ _ (by push_cast at hc ⊢; rw [one_mul] at hc; rw [hc]; exact hn')).2
      exact this ⟨h1, by push_cast at h2; exact h2⟩
    rw [hsplit, Set.ncard_union_eq hdisj (F25.image _) (F25.image _),
      Set.ncard_image_of_injective _ i1, Set.ncard_image_of_injective _ i2]
    ring
  · intro hn
    ext ⟨x, y⟩
    simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hc := mo322231_cast x y 25 n h
    have h25 : ((25 : ℤ) : ZMod 5) = 0 := by decide
    rw [h25, zero_mul, add_zero, mo322231_natmod] at hc
    have key : ∀ a : ZMod 5, a ^ 2 ≠ 2 ∧ a ^ 2 ≠ 3 := by decide
    rcases hn with h' | h' <;> rw [h'] at hc
    · exact (key _).1 (by rw [hc]; rfl)
    · exact (key _).2 (by rw [hc]; rfl)
  · intro h5 h25
    ext ⟨x, y⟩
    simp only [R25, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h5' : (5 : ℤ) ∣ (n : ℤ) := by exact_mod_cast h5
    have hx2 : (5 : ℤ) ∣ x ^ 2 := by
      have : x ^ 2 = (n : ℤ) - 5 * (5 * y ^ 2) := by linear_combination h
      rw [this]; exact dvd_sub h5' (dvd_mul_right _ _)
    obtain ⟨k, rfl⟩ := mo322231_sq_dvd x hx2
    apply h25
    have : (25 : ℤ) ∣ (n : ℤ) := ⟨k ^ 2 + y ^ 2, by linear_combination -h⟩
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left m (by norm_num)]
    let g3 : ℤ × ℤ → ℤ × ℤ := fun p => (5 * p.1, p.2)
    have i3 : Function.Injective g3 := by
      intro a b h
      simp only [g3, Prod.mk.injEq] at h
      ext
      · linarith [h.1]
      · exact h.2
    have he : R25 (25 * m) = g3 '' R2 m := by
      ext ⟨x, y⟩
      simp only [R2, R25, Set.mem_setOf_eq, Set.mem_image, g3, Prod.mk.injEq, Prod.exists]
      constructor
      · intro h
        have hx2 : (5 : ℤ) ∣ x ^ 2 := ⟨5 * (m - y ^ 2), by push_cast at h; linear_combination h⟩
        obtain ⟨k, rfl⟩ := mo322231_sq_dvd x hx2
        refine ⟨k, y, ?_, rfl, rfl⟩
        push_cast at h
        linarith
      · rintro ⟨a, b, h, rfl, rfl⟩
        push_cast
        linear_combination 25 * h
    rw [he, Set.ncard_image_of_injective _ i3]
