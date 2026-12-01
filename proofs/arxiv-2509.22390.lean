import OMAStatements.S_arxiv_2509_22390

namespace OMA.P_arxiv_2509_22390

lemma core (N mm R c δs : ℤ) (hN : 2 ≤ N) (hR1 : 0 < R) (hRN : R < N)
    (hδs : δs = 1 ∨ δs = -1) (hc : R * mm - δs = 2 * N * c) :
    IsLeast {r : ℤ | 0 < r ∧ (r * mm ≡ 1 [ZMOD 2 * N] ∨ r * mm ≡ -1 [ZMOD 2 * N])} R := by
  constructor
  · refine ⟨hR1, ?_⟩
    rcases hδs with rfl | rfl
    · left
      exact Int.modEq_iff_dvd.mpr ⟨-c, by linarith⟩
    · right
      exact Int.modEq_iff_dvd.mpr ⟨-c, by linarith⟩
  · rintro r ⟨hr0, hr⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, d, hd⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ ∃ d, δ - r * mm = 2 * N * d := by
      rcases hr with h | h
      · obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp h
        exact ⟨1, Or.inl rfl, d, hd⟩
      · obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp h
        exact ⟨-1, Or.inr rfl, d, hd⟩
    have hK : R * δ - r * δs = 2 * N * (R * d + r * c) := by
      linear_combination R * hd + r * hc
    set e := R * d + r * c
    rcases lt_trichotomy e 0 with he | he | he
    · have : e ≤ -1 := by omega
      rcases hδ with rfl | rfl <;> rcases hδs with rfl | rfl <;> nlinarith
    · rw [he] at hK
      rcases hδ with rfl | rfl <;> rcases hδs with rfl | rfl <;> linarith
    · have : 1 ≤ e := by omega
      rcases hδ with rfl | rfl <;> rcases hδs with rfl | rfl <;> nlinarith

end OMA.P_arxiv_2509_22390

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_22390.main := by
  intro N hN
  rcases Nat.even_or_odd' N with ⟨j, rfl | rfl⟩
  · -- N = 2j
    have hm : OMA.S_arxiv_2509_22390.m (2 * j) = 2 * (j : ℤ) + 1 := by
      unfold OMA.S_arxiv_2509_22390.m
      rw [if_pos (even_two_mul j)]
      push_cast; ring
    rw [hm, show 2 * j / 2 = j by omega]
    push_cast
    refine OMA.P_arxiv_2509_22390.core (2 * (j : ℤ)) _ _ (j : ℤ) (-1) (by omega) (by omega)
      (by omega) (Or.inr rfl) (by ring)
  · rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
    · -- N = 4t+1
      have ht : 1 ≤ t := by omega
      have hm : OMA.S_arxiv_2509_22390.m (2 * (2 * t) + 1) = 6 * (t : ℤ) + 1 := by
        unfold OMA.S_arxiv_2509_22390.m
        rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨2 * t, rfl⟩)]
        rw [show (2 * (2 * t) + 1 + 1) / 2 = 2 * t + 1 by omega, pow_succ, pow_mul]
        push_cast
        simp only [one_pow, one_mul]
        omega
      rw [hm, show (2 * (2 * t) + 1) / 2 = 2 * t by omega]
      push_cast
      refine OMA.P_arxiv_2509_22390.core (2 * (2 * (t : ℤ)) + 1) _ _ (3 * (t : ℤ) - 1) 1
        (by omega) (by omega) (by omega) (Or.inl rfl) (by ring)
    · -- N = 4t+3
      have hm : OMA.S_arxiv_2509_22390.m (2 * (2 * t + 1) + 1) = 6 * (t : ℤ) + 5 := by
        unfold OMA.S_arxiv_2509_22390.m
        rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨2 * t + 1, rfl⟩)]
        rw [show (2 * (2 * t + 1) + 1 + 1) / 2 = 2 * (t + 1) by omega, pow_mul]
        push_cast
        simp only [one_pow]
        omega
      rw [hm, show (2 * (2 * t + 1) + 1) / 2 = 2 * t + 1 by omega]
      push_cast
      refine OMA.P_arxiv_2509_22390.core (2 * (2 * (t : ℤ) + 1) + 1) _ _ (3 * (t : ℤ) + 1) (-1)
        (by omega) (by omega) (by omega) (Or.inr rfl) (by ring)
