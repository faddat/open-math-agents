import OMAStatements.S_mo_144528
import Mathlib

open OMA.S_mo_144528 Finset Polynomial

lemma card_super {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    #((univ : Finset (Finset α)).filter (fun A => S ⊆ A)) = 2 ^ (Fintype.card α - #S) := by
  rw [← card_univ, ← card_sdiff_of_subset (subset_univ S), ← card_powerset]
  refine card_nbij' (fun A => A \ S) (fun B => B ∪ S) ?_ ?_ ?_ ?_
  · intro A _; simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact sdiff_subset_sdiff (subset_univ _) le_rfl
  · intro B _; simp
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hA
    exact sdiff_union_of_subset hA
  · intro B hB
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hB
    simp only
    rw [union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint]
    exact disjoint_of_subset_left hB disjoint_sdiff_self_left

lemma key (n : ℕ) : enumerator n = ∑ A : Finset (Edge n), (X : ℤ[X]) ^ (count A) := by
  classical
  symm
  calc ∑ A : Finset (Edge n), (X : ℤ[X]) ^ (count A)
      = ∑ A : Finset (Edge n), ∏ T ∈ trees n, (1 + (if T ⊆ A then (X - 1 : ℤ[X]) else 0)) := by
        refine sum_congr rfl fun A _ => ?_
        rw [count, ← prod_const, prod_filter]
        refine prod_congr rfl fun T _ => ?_
        split_ifs <;> ring
    _ = ∑ A : Finset (Edge n), ∑ F ∈ (trees n).powerset,
          ∏ T ∈ F, (if T ⊆ A then (X - 1 : ℤ[X]) else 0) := by
        simp_rw [prod_one_add]
    _ = ∑ F ∈ (trees n).powerset, ∑ A : Finset (Edge n),
          (if F.biUnion id ⊆ A then (X - 1 : ℤ[X]) ^ F.card else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun F _ => sum_congr rfl fun A _ => ?_
        rw [prod_ite_zero, prod_const]
        simp only [biUnion_subset, id]
        by_cases h : ∀ i ∈ F, i ⊆ A <;> simp [h]
    _ = enumerator n := by
        unfold enumerator
        refine sum_congr rfl fun F _ => ?_
        rw [← sum_filter, sum_const, card_super, nsmul_eq_mul, Fintype.card]
        simp

theorem OMA.solution : type_of% @OMA.S_mo_144528.main := by
  classical
  intro n k
  rw [key, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨A, hA⟩
    have : 0 < #((univ : Finset (Finset (Edge n))).filter (fun A => k = count A)) :=
      card_pos.mpr ⟨A, by simp [hA]⟩
    exact_mod_cast this
  · intro h
    have h' : 0 < #((univ : Finset (Finset (Edge n))).filter (fun A => k = count A)) := by
      exact_mod_cast h
    obtain ⟨A, hA⟩ := card_pos.mp h'
    exact ⟨A, (by simpa using hA : k = count A).symm⟩
