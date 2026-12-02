import OMAStatements.S_mo_260431
import Mathlib

lemma OMA.V260431.helper (a b c : ℝ) (s Q : Set ℝ) (hQ : Q ⊆ {a, b, c})
    (ha : a ∈ s ↔ a ∈ Q) (hb : b ∈ s ↔ b ∈ Q) (hc : c ∈ s ↔ c ∈ Q) :
    s ∩ {a, b, c} = Q := by
  ext x
  constructor
  · rintro ⟨hs, hx⟩
    rcases hx with rfl | rfl | rfl
    · exact ha.mp hs
    · exact hb.mp hs
    · exact hc.mp hs
  · intro hq
    rcases hQ hq with rfl | rfl | rfl
    · exact ⟨ha.mpr hq, by simp⟩
    · exact ⟨hb.mpr hq, by simp⟩
    · exact ⟨hc.mpr hq, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  refine ⟨⟨{1/4, 1/2, 3/4}, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_singleton]
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro Q hQ
    simp only [Finset.coe_insert, Finset.coe_singleton] at hQ ⊢
    have hI : ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → Set.Icc u v ⊆ Set.Icc 0 1 :=
      fun u v hu hv => Set.Icc_subset_Icc hu hv
    by_cases ha : (1/4 : ℝ) ∈ Q <;> by_cases hb : (1/2 : ℝ) ∈ Q <;> by_cases hc : (3/4 : ℝ) ∈ Q
    · refine ⟨Set.Icc (1/4) (3/4), ⟨hI _ _ (by norm_num) (by norm_num),
        Or.inl Set.ordConnected_Icc⟩, OMA.V260431.helper _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        simp only [ha, hb, hc, iff_true, iff_false, Set.mem_Icc] <;> norm_num
    · refine ⟨Set.Icc (1/4) (1/2), ⟨hI _ _ (by norm_num) (by norm_num),
        Or.inl Set.ordConnected_Icc⟩, OMA.V260431.helper _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        simp only [ha, hb, hc, iff_true, iff_false, Set.mem_Icc] <;> norm_num
    · refine ⟨Set.Icc 0 1 \ {1/2}, ⟨Set.diff_subset, Or.inr ?_⟩,
        OMA.V260431.helper _ _ _ _ _ hQ ?_ ?_ ?_⟩
      · rw [Set.diff_diff_cancel_left (Set.singleton_subset_iff.mpr (by norm_num))]
        exact Set.ordConnected_singleton
      all_goals simp only [ha, hb, hc, iff_true, iff_false, Set.mem_Icc, Set.mem_diff,
        Set.mem_singleton_iff]
      all_goals norm_num
    · refine ⟨{1/4}, ⟨Set.singleton_subset_iff.mpr (by norm_num),
        Or.inl Set.ordConnected_singleton⟩, OMA.V260431.helper _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        simp only [ha, hb, hc, iff_true, iff_false, Set.mem_singleton_iff] <;> norm_num
    · refine ⟨Set.Icc (1/2) (3/4), ⟨hI _ _ (by norm_num) (by norm_num),
        Or.inl Set.ordConnected_Icc⟩, OMA.V260431.helper _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        simp only [ha, hb, hc, iff_true, iff_false, Set.mem_Icc] <;> norm_num
    · refine ⟨{1/2}, ⟨Set.singleton_subset_iff.mpr (by norm_num),
        Or.inl Set.ordConnected_singleton⟩, OMA.V260431.helper _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        simp only [ha, hb, hc, iff_true, iff_false, Set.mem_singleton_iff] <;> norm_num
    · refine ⟨{3/4}, ⟨Set.singleton_subset_iff.mpr (by norm_num),
        Or.inl Set.ordConnected_singleton⟩, OMA.V260431.helper _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        simp only [ha, hb, hc, iff_true, iff_false, Set.mem_singleton_iff] <;> norm_num
    · refine ⟨∅, ⟨Set.empty_subset _, Or.inl Set.ordConnected_empty⟩,
        OMA.V260431.helper _ _ _ _ _ hQ ?_ ?_ ?_⟩ <;>
        simp only [Set.mem_empty_iff_false, false_iff] <;> assumption
  · intro P hP hsub hsh
    obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq hP
    set f := Q.orderEmbOfFin hQ with hf
    have hmem : ∀ i, f i ∈ P := fun i => hQP (Q.orderEmbOfFin_mem hQ i)
    have hlt : ∀ i j : Fin 4, i < j → f i < f j := fun i j h => f.strictMono h
    obtain ⟨s, hsD, hs⟩ := hsh {f 0, f 2} (by
      intro x hx
      rcases hx with rfl | rfl
      · exact Finset.mem_coe.mpr (hmem 0)
      · exact Finset.mem_coe.mpr (hmem 2))
    have in_s : ∀ i, f i ∈ s ↔ f i ∈ ({f 0, f 2} : Set ℝ) := fun i => by
      rw [← hs]
      simp [hmem i]
    have h0 : f 0 ∈ s := (in_s 0).mpr (by simp)
    have h2 : f 2 ∈ s := (in_s 2).mpr (by simp)
    have h1 : f 1 ∉ s := fun h => by
      have := (in_s 1).mp h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, f.injective.eq_iff] at this
      revert this
      decide
    have h3 : f 3 ∉ s := fun h => by
      have := (in_s 3).mp h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, f.injective.eq_iff] at this
      revert this
      decide
    rcases hsD.2 with hoc | hoc
    · exact h1 (hoc.out h0 h2 ⟨(hlt 0 1 (by decide)).le, (hlt 1 2 (by decide)).le⟩)
    · have hT1 : f 1 ∈ Set.Icc 0 1 \ s := ⟨hsub (Finset.mem_coe.mpr (hmem 1)), h1⟩
      have hT3 : f 3 ∈ Set.Icc 0 1 \ s := ⟨hsub (Finset.mem_coe.mpr (hmem 3)), h3⟩
      exact (hoc.out hT1 hT3 ⟨(hlt 1 2 (by decide)).le, (hlt 2 3 (by decide)).le⟩).2 h2
