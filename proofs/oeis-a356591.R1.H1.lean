import OMAReductions.R_oeis_a356591_R1
import Mathlib

open OMA.S_oeis_a356591 in
theorem OMA.solution : OMA.R_oeis_a356591_R1.H1 := by
  intro h
  have hφ : Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := by
    have h2 := Real.goldenRatio_sq
    have hp := Real.goldenRatio_pos
    have hx : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 := inv_mul_cancel₀ hp.ne'
    have hy : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
      have : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by nlinarith
      exact (eq_inv_of_mul_eq_one_right this).symm
    rw [hy]
    nlinarith
  rw [hφ]
  have hpos : (0:ℝ) < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hev := h.eventually (lt_mem_nhds hpos)
  refine (h.const_sub 1).congr' ?_
  filter_upwards [hev] with N hN
  have hfin : {k | k ∈ S ∧ k ≤ N}.Finite := (Set.finite_Iic N).subset (fun k hk => hk.2)
  have hU : {k | k ∈ S ∧ k ≤ N ∧ Even k} ∪ {k | k ∈ S ∧ k ≤ N ∧ Odd k}
      = {k | k ∈ S ∧ k ≤ N} := by
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases Nat.even_or_odd k with hk | hk <;> tauto
  have hD : Disjoint {k | k ∈ S ∧ k ≤ N ∧ Even k} {k | k ∈ S ∧ k ≤ N ∧ Odd k} :=
    Set.disjoint_left.mpr fun k h1 h2 => (Nat.not_even_iff_odd.mpr h2.2.2) h1.2.2
  have hc := Set.ncard_union_eq hD (hfin.subset fun k hk => ⟨hk.1, hk.2.1⟩)
    (hfin.subset fun k hk => ⟨hk.1, hk.2.1⟩)
  rw [hU] at hc
  have hT : ({k | k ∈ S ∧ k ≤ N}.ncard : ℝ) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hN
    exact lt_irrefl _ hN
  rw [hc] at hT ⊢
  push_cast at hT ⊢
  field_simp
  ring
