import OMAStatements.S_mo_294898
import Mathlib

open Configuration OMA.S_mo_294898

theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  set N := ProjectivePlane.order P L with hN
  have hs : (Real.sqrt ((N : ℝ) + 1)) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsq : ∀ l : L, ∀ p : P, vec P L l p ^ 2 =
      if p ∈ l then 1 / ((N : ℝ) + 1) else 0 := by
    intro l p
    unfold vec
    split_ifs
    · rw [div_pow, one_pow, hs]
    · ring
  have hcard : ∀ l : L, (Finset.univ.filter (fun p : P => p ∈ l)).card = N + 1 := by
    intro l
    rw [← ProjectivePlane.pointCount_eq (P := P) l, pointCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hnorm : ∀ l : L, ∑ p, vec P L l p ^ 2 = 1 := by
    intro l
    simp_rw [hsq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    push_cast
    field_simp
  have hinner : ∀ l l' : L, l ≠ l' →
      ∑ p, vec P L l p * vec P L l' p = 1 / ((N : ℝ) + 1) := by
    intro l l' hll
    have hprod : ∀ p : P, vec P L l p * vec P L l' p =
        if p ∈ l ∧ p ∈ l' then 1 / ((N : ℝ) + 1) else 0 := by
      intro p
      unfold vec
      split_ifs with h1 h2 h3 <;> try tauto
      · rw [← sq, div_pow, one_pow, hs]
      all_goals simp
    simp_rw [hprod]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨q, hq, huniq⟩ := HasPoints.existsUnique_point P L l l' hll
    have hone : (Finset.univ.filter (fun p : P => p ∈ l ∧ p ∈ l')).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨q, ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => huniq p h, fun h => h ▸ hq⟩
    rw [hone]
    simp
  refine ⟨ProjectivePlane.card_points P L, ProjectivePlane.card_lines P L, ?_, hnorm, hinner⟩
  intro l l' heq
  by_contra hll
  have h1 := hinner l l' hll
  rw [← heq] at h1
  simp_rw [← sq] at h1
  rw [hnorm] at h1
  have h2 : (1 : ℝ) < (N : ℝ) + 1 := by
    have := ProjectivePlane.one_lt_order P L
    have : (1 : ℝ) < N := by exact_mod_cast this
    linarith
  rw [eq_div_iff hNpos.ne'] at h1
  linarith
