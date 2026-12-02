import OMAStatements.S_mo_297397
import Mathlib

open OMA.S_mo_297397 in
theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  intro N hN
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (R := ℤ)
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
    ArithmeticFunction.moebius N
  rw [mul_comm, ArithmeticFunction.moebius_mul_coe_zeta] at h
  have lhs : ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    simp only [ArithmeticFunction.one_apply]
    rw [Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_Ioc.2 ⟨Nat.one_pos, hN⟩)]
  rw [lhs] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.mem_Ioc] at hn
  simp [M, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hn.1.ne']
