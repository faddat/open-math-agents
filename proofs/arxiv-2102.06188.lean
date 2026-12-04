import OMAStatements.S_arxiv_2102_06188
import Mathlib

open OMA.S_arxiv_2102_06188

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06188.main := by
  intro n block hmono X hlevi hclosed hweyl
  intro i j k hij hjk hXij hXjk
  have hbij : block i ≤ block j := hmono hij.le
  have hbjk : block j ≤ block k := hmono hjk.le
  by_cases h1 : block i = block j
  · by_cases h2 : block j = block k
    · exact hlevi (hij.trans hjk) (h1.trans h2)
    · have hw : ∀ t, block (Equiv.swap i j t) = block t := by
        intro t
        rcases eq_or_ne t i with rfl | hti
        · rw [Equiv.swap_apply_left]; exact h1.symm
        rcases eq_or_ne t j with rfl | htj
        · rw [Equiv.swap_apply_right]; exact h1
        rw [Equiv.swap_apply_of_ne_of_ne hti htj]
      have := hweyl (Equiv.swap i j) hw hjk hXjk h2
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (hij.trans hjk))
        (ne_of_gt hjk)] at this
  · by_cases h2 : block j = block k
    · have hw : ∀ t, block (Equiv.swap j k t) = block t := by
        intro t
        rcases eq_or_ne t j with rfl | htj
        · rw [Equiv.swap_apply_left]; exact h2.symm
        rcases eq_or_ne t k with rfl | htk
        · rw [Equiv.swap_apply_right]; exact h2
        rw [Equiv.swap_apply_of_ne_of_ne htj htk]
      have := hweyl (Equiv.swap j k) hw hij hXij h1
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hij)
        (ne_of_lt (hij.trans hjk))] at this
    · exact (hclosed hij hjk ⟨hXij, h1⟩ ⟨hXjk, h2⟩).1
