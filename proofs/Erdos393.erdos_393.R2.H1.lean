import OMAReductions.R_Erdos393_erdos_393_R2
import Mathlib

/-! Bridge: for `n ≥ 2` the factorisation `n! = 1 · 2 ⋯ n` shows the defining set of `f n` is
nonempty, so `f n` is attained; the core then rules out every width `m ≤ M`, so `f n > M`.
The nonemptiness argument follows `Erdos393.one_le_f` in the statement file. -/

open Filter
open scoped Nat

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R2.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [h M, Filter.eventually_ge_atTop 2] with n hn h2
  have hne : {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧ a + m ∈ s ∧
      ∏ i ∈ s, i = n !}.Nonempty := by
    have hprod : ∏ i ∈ Finset.Ico 1 (n + 1), i = n ! := Finset.prod_Ico_id_eq_factorial n
    refine ⟨n - 1, by omega, 1, Finset.Ico 1 (n + 1), ?_, ?_, ?_, hprod⟩
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
      exact Finset.mem_Icc.2 ⟨h1, by omega⟩
    · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  have hmem : Erdos393.f n ∈ {m : ℕ | 1 ≤ m ∧ ∃ a : ℕ, ∃ s ⊆ Finset.Icc a (a + m), a ∈ s ∧
      a + m ∈ s ∧ ∏ i ∈ s, i = n !} := Nat.sInf_mem hne
  obtain ⟨h1, a, s, hs, ha, ham, hp⟩ := hmem
  by_contra hlt
  push_neg at hlt
  exact hn (Erdos393.f n) h1 hlt.le a s hs ha ham hp
