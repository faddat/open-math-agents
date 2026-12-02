import OMAStatements.S_mo_78215
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_78215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [OMA.S_mo_78215.stepMinus, OMA.S_mo_78215.stepPlus] <;>
    norm_num
  all_goals (try simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat])
  case refine_6 =>
    intro h
    have : (11787336329 : ℕ) ∈ ({2, 3, 5, 7, 11, 47, 67, 79, 151, 719, 1249, 1783} : Finset ℕ) := by
      rw [← h]; simp
    simp at this
  all_goals (ext x; simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons, Finset.mem_singleton,
    List.not_mem_nil, or_false] <;> omega)
