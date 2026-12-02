import OMAStatements.S_arxiv_2308_02649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  set a := σ i with ha
  have hra : Fin.rev a ≠ a := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_rev] at this
    omega
  let μ : Fin (2 * n) → ℤ := fun k => if k = a then 1 else if k = Fin.rev a then -1 else 0
  have hμ : μ ∈ OMA.S_arxiv_2308_02649.X0 n := by
    refine ⟨0, fun k _ => ?_⟩
    simp only [μ, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> omega
  obtain ⟨w', hw'⟩ := hσ μ hμ
  simp only [OMA.S_arxiv_2308_02649.act] at hw'
  have hμle : ∀ k, μ k ≤ 1 := by
    intro k; simp only [μ]; split_ifs <;> norm_num
  have hμa : μ a = 1 := by simp [μ]
  have hμra : μ (Fin.rev a) = -1 := by simp [μ, hra]
  by_contra hne
  have hba : σ (Fin.rev i) ≠ a := by
    intro h
    have := congrArg Fin.val (σ.injective (h.trans ha))
    simp only [Fin.val_rev] at this
    omega
  have hbra : σ (Fin.rev i) ≠ Fin.rev a := by
    intro h
    apply hne
    rw [h, Fin.val_rev]
    have := a.isLt
    omega
  have hμb : μ (σ (Fin.rev i)) = 0 := by
    simp only [μ]; rw [if_neg hba, if_neg hbra]
  have hw1 : w' = 1 := by
    have := hw' i hi
    rw [← ha, hμa, hμb] at this
    linarith
  set c := σ.symm (Fin.rev a) with hcdef
  have hc : σ c = Fin.rev a := σ.apply_symm_apply _
  by_cases hcn : (c : ℕ) < n
  · have := hw' c hcn
    rw [hc, hμra] at this
    have := hμle (σ (Fin.rev c))
    linarith
  · have hrc : ((Fin.rev c : Fin (2 * n)) : ℕ) < n := by
      rw [Fin.val_rev]
      have := c.isLt
      omega
    have := hw' (Fin.rev c) hrc
    rw [Fin.rev_rev, hc, hμra] at this
    have := hμle (σ (Fin.rev c))
    linarith
