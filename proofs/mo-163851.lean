import OMAStatements.S_mo_163851
import Mathlib

open OMA.S_mo_163851

theorem mo163851_lag (m : ℕ) (z : Fin m → ℂ) (hz : Function.Injective z) (j : ℕ)
    (hj : j + 1 < m) : ∑ k, (z k) ^ j / b z k = 0 := by
  have hb : ∀ k, b z k = (-1) ^ (m - 1) * ∏ i ∈ Finset.univ.erase k, (z k - z i) := by
    intro k
    have : ∏ i ∈ Finset.univ.erase k, (z i - z k) =
        ∏ i ∈ Finset.univ.erase k, -(z k - z i) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    rw [b, this, Finset.prod_neg, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := z) (fun a _ b _ h => hz h)
    (P := Polynomial.X ^ j) (by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast (by omega : j < m))
  rw [Finset.card_univ, Fintype.card_fin, Polynomial.coeff_X_pow, if_neg (by omega)] at h
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
  have : ∑ k, z k ^ j / b z k = ((-1) ^ (m - 1))⁻¹ *
      ∑ k, z k ^ j / ∏ i ∈ Finset.univ.erase k, (z k - z i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hb]; ring
  rw [this, ← h, mul_zero]

theorem mo163851_zero (m : ℕ) (z : Fin m → ℂ) (p q : Fin m) (hpq : p ≠ q) (h : z p = z q) :
    b z p = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ _⟩) (by rw [h, sub_self])

theorem mo163851_p1 (m : ℕ) (hm : 2 ≤ m) (z : Fin m → ℂ) (hz : Function.Injective z) :
    (∀ k, b z k ≠ 0) ∧ ∑ k, (b z k)⁻¹ = 0 := by
  refine ⟨fun k => Finset.prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hi) (hz h), ?_⟩
  have := mo163851_lag m z hz 0 (by omega)
  simpa [one_div] using this

theorem mo163851_b30 (z : Fin 3 → ℂ) : b z 0 = (z 1 - z 0) * (z 2 - z 0) := by
  rw [b, show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    Finset.prod_pair (by decide)]

theorem mo163851_b31 (z : Fin 3 → ℂ) : b z 1 = (z 0 - z 1) * (z 2 - z 1) := by
  rw [b, show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    Finset.prod_pair (by decide)]

theorem mo163851_b32 (z : Fin 3 → ℂ) : b z 2 = (z 0 - z 2) * (z 1 - z 2) := by
  rw [b, show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
    Finset.prod_pair (by decide)]

theorem mo163851_p4 : ¬ ∃ (z : Fin 4 → ℂ) (c : ℂ), Function.Injective z ∧
      ∀ k, (![1, -1, 1, -1] : Fin 4 → ℂ) k = c * (b z k)⁻¹ := by
  rintro ⟨z, c, hz, hc⟩
  have hc0 : c ≠ 0 := by
    intro h; have := hc 0; rw [h, zero_mul] at this; norm_num at this
  have hinv : ∀ k, (b z k)⁻¹ = (![1, -1, 1, -1] : Fin 4 → ℂ) k / c := by
    intro k; rw [hc k]; field_simp
  have L1 := mo163851_lag 4 z hz 1 (by norm_num)
  have L2 := mo163851_lag 4 z hz 2 (by norm_num)
  simp only [div_eq_mul_inv _ (b z _), hinv, Fin.sum_univ_four] at L1 L2
  simp at L1 L2
  field_simp at L1 L2
  have E : 2 * ((z 0 - z 1) * (z 0 - z 3)) = 0 := by
    linear_combination L2 - (z 2 + z 1 + z 3 - z 0) * L1
  rcases mul_eq_zero.mp E with h | h
  · norm_num at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (hz (sub_eq_zero.mp h)) (by decide)
  · exact absurd (hz (sub_eq_zero.mp h)) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_163851.main := by
  have p2 : ∀ m, 2 ≤ m → Set.range (b (m := m)) ⊆ Allowed m := by
    rintro m hm _ ⟨z, rfl⟩
    by_cases hz : Function.Injective z
    · exact Or.inl (mo163851_p1 m hm z hz)
    · obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hz
      exact Or.inr ⟨p, q, hne, mo163851_zero m z p q hne hpq,
        mo163851_zero m z q p (Ne.symm hne) hpq.symm⟩
  refine ⟨mo163851_p1, p2, Set.Subset.antisymm (p2 3 (by norm_num)) ?_, mo163851_p4, ?_⟩
  · rintro β (⟨hne, hsum⟩ | ⟨p, q, hpq, hp, hq⟩)
    · rw [Fin.sum_univ_three] at hsum
      have h0 := hne 0
      have h1 := hne 1
      have h2 := hne 2
      have hrel : β 1 * β 2 + β 0 * β 2 + β 0 * β 1 = 0 := by
        field_simp at hsum
        linear_combination hsum
      have hs : β 0 + β 1 ≠ 0 := by
        intro hs
        have : β 0 * β 1 = 0 := by linear_combination hrel - β 2 * hs
        rcases mul_eq_zero.mp this with h | h
        · exact h0 h
        · exact h1 h
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (β 0 + β 1) two_pos
      have hu0 : u ≠ 0 := by
        rintro rfl; apply hs; rw [← hu]; ring
      refine ⟨![0, u, β 0 / u], ?_⟩
      funext k
      fin_cases k
      · show b _ 0 = β 0
        rw [mo163851_b30]; simp; field_simp
      · show b _ 1 = β 1
        rw [mo163851_b31]; simp; field_simp; linear_combination hu
      · show b _ 2 = β 2
        rw [mo163851_b32]; simp
        field_simp
        linear_combination (-(β 0 + β 2)) * hu - hrel
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (β 0 + β 1 + β 2) two_pos
      refine ⟨fun i => if i = p ∨ i = q then a else 0, ?_⟩
      funext k
      fin_cases p <;> fin_cases q <;> simp at hpq <;> fin_cases k <;>
        simp [mo163851_b30, mo163851_b31, mo163851_b32, hp, hq] <;> simp at hp hq <;> simp only [hp, hq, zero_add, add_zero] at ha <;>
        first | simp [hp, hq] | linear_combination ha | linear_combination -ha
  · rintro ⟨z, hzb⟩
    by_cases hz : Function.Injective z
    · apply mo163851_p4
      refine ⟨z, 1, hz, fun k => ?_⟩
      rw [hzb]
      fin_cases k <;> norm_num
    · obtain ⟨p, q, hpq, hne⟩ := Function.not_injective_iff.mp hz
      have := mo163851_zero 4 z p q hne hpq
      rw [hzb] at this
      fin_cases p <;> norm_num at this
