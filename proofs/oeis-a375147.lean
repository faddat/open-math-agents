import OMAStatements.S_oeis_a375147
import Mathlib

open OMA.S_oeis_a375147

theorem OMA.solution : type_of% @OMA.S_oeis_a375147.main := by
  intro hfin hchain x _
  exfalso
  obtain ⟨a, ha0, ha⟩ := hchain
  have hmem : ∀ i, a i ∈ divisionStarts := by
    intro i
    induction i with
    | zero => exact ⟨by rw [ha0]; norm_num, 0, by simp [ha0]⟩
    | succ i ih =>
      obtain ⟨hlt, heq⟩ := (ha i).1
      have hpos : 0 < a (i + 1) := lt_of_le_of_lt (Nat.zero_le _) hlt
      have hdpos : 0 < divisorCount (a (i + 1)) :=
        Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hpos.ne'⟩
      have hdiv : divisorCount (a (i + 1)) ∣ a (i + 1) := ⟨a i, by rw [mul_comm]; exact heq⟩
      have hstep : divideOnly (a (i + 1)) = a i := by
        unfold divideOnly
        rw [if_pos hdiv]
        exact Nat.div_eq_of_eq_mul_left hdpos heq
      obtain ⟨_, t, ht⟩ := ih
      exact ⟨hpos, t + 1, by rw [Function.iterate_succ_apply, hstep]; exact ht⟩
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun i => (ha i).1.1
  exact Set.infinite_of_injective_forall_mem hmono.injective hmem hfin
