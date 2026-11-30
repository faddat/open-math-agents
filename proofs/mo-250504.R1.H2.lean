import OMAReductions.R_mo_250504_R1
import Mathlib

private theorem incl_excl (A S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ J ∈ S.powerset, (-1 : ℝ) ^ J.card * ((A.filter fun a => ∀ p ∈ J, p ∣ f a).card : ℝ)) =
      ((A.filter fun a => ∀ p ∈ S, ¬p ∣ f a).card : ℝ) := by
  simp only [Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ J ∈ S.powerset, (-1 : ℝ) ^ J.card * (if ∀ p ∈ J, p ∣ f a then 1 else 0) =
      if J ∈ (S.filter fun p => p ∣ f a).powerset then (-1 : ℝ) ^ J.card else 0 := by
    intro J hJ
    rw [Finset.mem_powerset] at hJ
    have : (∀ p ∈ J, p ∣ f a) ↔ J ∈ (S.filter fun p => p ∣ f a).powerset := by
      rw [Finset.mem_powerset]
      constructor
      · intro h p hp; exact Finset.mem_filter.mpr ⟨hJ hp, h p hp⟩
      · intro h p hp; exact (Finset.mem_filter.mp (h hp)).2
    by_cases hc : ∀ p ∈ J, p ∣ f a
    · rw [if_pos hc, if_pos (this.mp hc), mul_one]
    · rw [if_neg hc, if_neg (fun h => hc (this.mpr h)), mul_zero]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have hsub : S.powerset.filter (fun J => J ∈ (S.filter fun p => p ∣ f a).powerset) =
      (S.filter fun p => p ∣ f a).powerset := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    intro h
    exact h.trans (Finset.filter_subset _ _)
  rw [hsub]
  have key := Finset.sum_powerset_neg_one_pow_card (x := S.filter fun p => p ∣ f a)
  have key' : (∑ J ∈ (S.filter fun p => p ∣ f a).powerset, (-1 : ℝ) ^ J.card) =
      if S.filter (fun p => p ∣ f a) = ∅ then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) key
    push_cast at this
    rw [this]
    try (split_ifs <;> simp)
  rw [key']
  have hiff : S.filter (fun p => p ∣ f a) = ∅ ↔ ∀ p ∈ S, ¬p ∣ f a := by
    rw [Finset.filter_eq_empty_iff]
  by_cases h : ∀ p ∈ S, ¬p ∣ f a
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun e => h (hiff.mp e)), if_neg h]

theorem OMA.solution : OMA.R_mo_250504_R1.H2 := by
  intro A S f w
  have h2 : (∑ J ∈ S.powerset, (-1 : ℝ) ^ J.card * ∏ p ∈ J, w p) = ∏ p ∈ S, (1 - w p) := by
    have := Finset.prod_add (fun p => -w p) (fun _ => (1 : ℝ)) S
    simp only [Finset.prod_const_one, mul_one, Finset.prod_neg] at this
    rw [show (∏ p ∈ S, (1 - w p)) = ∏ p ∈ S, (-w p + 1) by
      refine Finset.prod_congr rfl fun p _ => by ring, this]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [incl_excl]
  congr 1
  rw [← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => by ring
