import OMAStatements.S_mo_409037
import Mathlib

open Cardinal

theorem mo409037_card {a b d : Cardinal} (hab : a ≤ b) (hb : b ≤ a + d) :
    ∃ e ≤ d, a + e = b := by
  rcases lt_or_ge b ℵ₀ with hbf | hbi
  · obtain ⟨n, rfl⟩ := lt_aleph0.1 hbf
    obtain ⟨m, rfl⟩ := lt_aleph0.1 (lt_of_le_of_lt hab hbf)
    have hmn : m ≤ n := by exact_mod_cast hab
    refine ⟨((n - m : ℕ) : Cardinal), ?_, ?_⟩
    · rcases lt_or_ge d ℵ₀ with hdf | hdi
      · obtain ⟨k, rfl⟩ := lt_aleph0.1 hdf
        have : n ≤ m + k := by exact_mod_cast hb
        exact_mod_cast (by omega : n - m ≤ k)
      · exact (natCast_lt_aleph0).le.trans hdi
    · rw [← Nat.cast_add]; congr 1; omega
  · rcases eq_or_lt_of_le hab with h | h
    · exact ⟨0, bot_le, by rw [add_zero, h]⟩
    · refine ⟨b, ?_, add_eq_right hbi hab⟩
      by_contra hd
      rw [not_le] at hd
      exact absurd hb (not_le.2 (add_lt_of_lt hbi h hd))

theorem OMA.solution : type_of% @OMA.S_mo_409037.main := by
  intro α β A B C A' C' hAB hBC hAC' f g
  have h1 := mk_congr_lift f
  have h2 := mk_congr_lift g
  have hBC' := (lift_le.2 (mk_le_mk_of_subset hBC)).trans_eq h2
  obtain ⟨b, hb⟩ := mem_range_lift_of_le hBC'
  have hab : #A' ≤ b := by
    rw [← lift_le, hb, ← h1]; exact lift_le.2 (mk_le_mk_of_subset hAB)
  have hbc : b ≤ #C' := by
    rw [← lift_le, hb]; exact hBC'
  have hsplit : #(C' \ A' : Set β) + #A' = #C' := mk_diff_add_mk hAC'
  obtain ⟨e, he, hae⟩ := mo409037_card hab (by rw [add_comm, hsplit]; exact hbc)
  obtain ⟨X, hX, hXe⟩ := le_mk_iff_exists_subset.1 he
  refine ⟨A' ∪ X, Set.subset_union_left, Set.union_subset hAC' (hX.trans Set.diff_subset), ?_⟩
  have hdisj : Disjoint A' X := by
    rw [Set.disjoint_left]
    intro x hxA hxX
    exact (hX hxX).2 hxA
  have hcard : #(A' ∪ X : Set β) = b := by
    rw [mk_union_of_disjoint hdisj, hXe, hae]
  exact lift_mk_eq'.1 (by rw [hcard, hb])
